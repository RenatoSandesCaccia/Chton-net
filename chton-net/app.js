/* =====================================================================
   CHTHÓN-NET — V11
   «No hay otro micelio: cicatrizar la Tierra es tarea de todes»
   ---------------------------------------------------------------------
   0. Configuración / estado
   1. Matemática base (geoide, sinusoides, PRNG, marcos)
   2. Corteza terrestre (shader: suelo, nutrición, cicatrices, musgo)
   3. Buffers de raíces (1 draw call para miles de segmentos)
   4. Raíces: crecimiento por presión, uniones, nodos, atravesar corteza
   5. Raicillas (dendritas automáticas)
   6. Plantas tecnológicas (árbol / flor / helecho / musgo)
   7. Colonias, cobertura y fases (≈5 min en grupo, ≈8 min solo)
   8. Motor sonoro (drones tipo Radigue, modo PC / CELULAR)
   9. Red P2P
   10. UI + loop
   Tip de ensayo: agregá ?rapido=6 a la URL para ver la obra acelerada.
   ===================================================================== */

const PEER_CONFIG = {
  config: { iceServers: [{ urls: 'stun:stun.l.google.com:19302' }, { urls: 'stun:stun1.l.google.com:19302' }, { urls: 'stun:global.stun.twilio.com:3478' }] }
};
const esMovil = /iPhone|iPad|iPod|Android/i.test(navigator.userAgent);
const PARAMS = new URLSearchParams(location.search);
const RAPIDO = Math.max(0.1, parseFloat(PARAMS.get('rapido')) || 1);

/* ---------------------------------------------------------------------
   0. CONFIGURACIÓN
   --------------------------------------------------------------------- */
const AVATARES = [
  { emoji: '🪱', color: '#a8643c' }, // Lombriz · marrón terracota
  { emoji: '🍄', color: '#c9a25e' }, // Hongo · ocre / arcilla
  { emoji: '🌱', color: '#7a9a3c' }, // Brote · verde oliva
  { emoji: '🌿', color: '#4f9c78' }  // Musgo · verde profundo
];
const PALETA = { abismo: 0x050a06, fondo: 0x1b2e1e, tierra: 0x355238, musgo: 0x5e8c61, musgoClaro: 0x739b6f, cicatriz: 0xc9d6a3 };

const CORTEZA = { r1: 35, r2: 45, segW: esMovil ? 72 : 120, segH: esMovil ? 48 : 84 };
const MAX_IMPACTOS = esMovil ? 24 : 48;
const MAX_COLONIAS = esMovil ? 16 : 24;
const N_CELDAS = esMovil ? 110 : 180;

const PASO = 0.55;                       // largo de cada segmento de raíz
const TIEMPO_NUCLEO_CORTEZA = { 1: 30, 2: 24, 3: 15 };   // segundos según cantidad de autores
const UMBRAL_ATRAVESAR = 1.35;           // fuerza mínima para atravesar la corteza
const RESISTENCIA_CORTEZA = 0.55;        // la corteza frena el avance
const RADIO_BASE = 0.13;                 // raíz individual: fina
const DIST_ENTRE_UNIONES = 4;

let miAvatarIdx = 0;
const miAutor = 'a' + Math.random().toString(36).slice(2, 9);   // identidad estable (no cambia al volverse host)
const autorColores = {};

const estado = {
  usuario: { alias: 'Tejedor', color: AVATARES[0].color, emoji: AVATARES[0].emoji },
  idSala: 'chthon-geo-1',
  presionando: false,
  raizActiva: null,
  raices: new Map(),        // id → raíz (propias y remotas)
  raicillas: [],
  nodos: [],
  plantas: [],
  colonias: [],
  celdas: [],
  emergencias: 0,
  cobertura: 0,
  fase: 0,
  impactosTotales: 0,
  conexiones: {},
  remotos: [],
  sonidoActivo: true,
  contadorRaices: 0,
  primerCrecimiento: false
};

let escena, camara, renderizador, miniEscena, miniCamara, miniRenderizador;
let cortezaExterna, cortezaInterna, fibrasCorteza, nucleo, esporas, polen, texHalo;
let bufFinas, bufTroncos;
let audioCtx = null;
let redPeer = null, esHost = false, miIdPeer = '';
let targetCameraPos, raycaster, raton;
let arrastrandoCamara = false, prevCamRaton = { x: 0, y: 0 }, prevTouchDist = -1;
let radioCamara = 150, thetaCamara = Math.PI / 4, phiCamara = Math.PI / 3;
let punteroCanvas = { x: 0, y: 0 };

const U_TIEMPO = { value: 0 };   // tiempo real (animaciones)
const U_TSIM = { value: 0 };     // tiempo de simulación (crecimiento)
let tSim = 0, ultimoFrame = performance.now();

/* ---------------------------------------------------------------------
   1. MATEMÁTICA BASE
   --------------------------------------------------------------------- */
function deformacionGeoide(n) {
  return Math.sin(n.x * 3) * Math.cos(n.y * 3) * Math.sin(n.z * 3) * 2.8
       + Math.sin(n.x * 7 + n.z * 5) * 0.6
       + Math.sin(n.y * 11 - n.x * 4) * 0.25;
}
const GEOIDE_GLSL = `
  float deformacionGeoide(vec3 n){
    return sin(n.x*3.0)*cos(n.y*3.0)*sin(n.z*3.0)*2.8 + sin(n.x*7.0+n.z*5.0)*0.6 + sin(n.y*11.0-n.x*4.0)*0.25;
  }`;
const radioInterno = (n) => CORTEZA.r1 + deformacionGeoide(n);
const radioExterno = (n) => CORTEZA.r2 + deformacionGeoide(n);

function mulberry32(semilla) {
  let a = semilla >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const V3 = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);
const ARRIBA = V3(0, 1, 0);
function vectorAleatorio(rng) {
  const u = rng() * 2 - 1, th = rng() * Math.PI * 2, s = Math.sqrt(1 - u * u);
  return V3(s * Math.cos(th), u, s * Math.sin(th));
}
function basePerpendicular(dir) {
  const ref = Math.abs(dir.y) < 0.9 ? ARRIBA : V3(1, 0, 0);
  const a = V3().crossVectors(dir, ref).normalize();
  const b = V3().crossVectors(dir, a).normalize();
  return [a, b];
}
// Marco por transporte paralelo: evita que los tubos se retuerzan
function transportarMarco(marco, t) {
  let n = marco ? marco.n.clone() : basePerpendicular(t)[0];
  n.addScaledVector(t, -n.dot(t));
  if (n.lengthSq() < 1e-6) n = basePerpendicular(t)[0];
  n.normalize();
  return { n, b: V3().crossVectors(t, n) };
}
// Fuerza de una raíz: autores distintos pesan 1; uniones propias suman poco (tope 0.7)
const fuerzaDe = (autoresN, autoUniones) => autoresN + Math.min(autoUniones * 0.35, 0.7);
// Grosor: crece mucho con la cantidad de personas (troncos colectivos)
const grosorDe = (f) => RADIO_BASE * Math.pow(1 + (f - 1) * 1.6, 1.15);
function colorMezcla(autores) {
  const c = new THREE.Color(0, 0, 0); let n = 0;
  autores.forEach(a => { c.add(new THREE.Color(autorColores[a] || '#5e8c61')); n++; });
  c.multiplyScalar(1 / Math.max(1, n));
  return c;   // individual = color exacto del personaje · colectiva = mezcla de sus colores
}
function crearTexturaHalo() {
  const cv = document.createElement('canvas'); cv.width = cv.height = 64;
  const g = cv.getContext('2d'); const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32);
  gr.addColorStop(0, 'rgba(255,255,255,1)'); gr.addColorStop(0.25, 'rgba(255,255,255,0.45)'); gr.addColorStop(1, 'rgba(255,255,255,0)');
  g.fillStyle = gr; g.fillRect(0, 0, 64, 64);
  return new THREE.CanvasTexture(cv);
}

/* ---------------------------------------------------------------------
   ARRANQUE
   --------------------------------------------------------------------- */
window.addEventListener('load', () => {
  targetCameraPos = V3(); raycaster = new THREE.Raycaster(); raton = new THREE.Vector2();
  actualizarPosicionCamaraEsferica();

  const avatarDisplay = document.getElementById('current-avatar');
  function actualizarAvatarVisual() {
    avatarDisplay.innerText = AVATARES[miAvatarIdx].emoji;
    avatarDisplay.style.setProperty('--color-avatar', AVATARES[miAvatarIdx].color);
    avatarDisplay.style.animation = 'none'; avatarDisplay.offsetHeight; avatarDisplay.style.animation = 'popAvatar 0.3s ease';
  }
  document.getElementById('prev-avatar').addEventListener('click', () => { miAvatarIdx = (miAvatarIdx + 3) % 4; actualizarAvatarVisual(); });
  document.getElementById('next-avatar').addEventListener('click', () => { miAvatarIdx = (miAvatarIdx + 1) % 4; actualizarAvatarVisual(); });
  document.getElementById('username').addEventListener('input', (e) => {
    document.getElementById('live-name').innerText = e.target.value || 'Célula Anónima';
  });
  avatarDisplay.innerText = AVATARES[0].emoji; avatarDisplay.style.setProperty('--color-avatar', AVATARES[0].color);
  document.getElementById('btn-enter').addEventListener('click', ingresarAlLienzo);
  document.getElementById('btn-sound').addEventListener('click', alternarSonido);
  document.getElementById('btn-modo-sonido').addEventListener('click', alternarModoSonido);
  document.getElementById('btn-clear').addEventListener('click', limpiarLienzo);
  actualizarBotonModo();
});

function actualizarPosicionCamaraEsferica() {
  targetCameraPos.set(
    radioCamara * Math.sin(phiCamara) * Math.cos(thetaCamara),
    radioCamara * Math.cos(phiCamara),
    radioCamara * Math.sin(phiCamara) * Math.sin(thetaCamara));
}

function ingresarAlLienzo() {
  const elNombre = document.getElementById('username').value.trim();
  const elSala = document.getElementById('room-id').value.trim().toLowerCase().replace(/[^a-z0-9]/g, '');
  if (elNombre) estado.usuario.alias = elNombre;
  if (elSala) estado.idSala = elSala;
  estado.usuario.color = AVATARES[miAvatarIdx].color;
  estado.usuario.emoji = AVATARES[miAvatarIdx].emoji;
  autorColores[miAutor] = estado.usuario.color;

  document.getElementById('setup-modal').style.display = 'none';
  document.getElementById('room-display').innerText = `COORD: ${estado.idSala.toUpperCase()}`;
  document.getElementById('color-hex').innerText = estado.usuario.emoji;
  document.getElementById('color-hex').style.color = estado.usuario.color;

  iniciarThreeJS3D(); iniciarMiniCanvasXYZ(); iniciarPeerJS();
  desbloquearAudio();
  actualizarListaJugadoresUI();
}

function iniciarThreeJS3D() {
  const contenedor = document.getElementById('three-canvas');
  escena = new THREE.Scene();
  escena.background = new THREE.Color(0x010302);
  escena.fog = new THREE.FogExp2(0x010302, 0.0022);
  const ancho = contenedor.clientWidth, alto = contenedor.clientHeight;
  camara = new THREE.PerspectiveCamera(45, ancho / alto, 0.1, 1200);
  camara.position.copy(targetCameraPos); camara.lookAt(0, 0, 0);

  renderizador = new THREE.WebGLRenderer({ antialias: !esMovil, powerPreference: 'high-performance' });
  renderizador.setSize(ancho, alto);
  renderizador.setPixelRatio(Math.min(window.devicePixelRatio, esMovil ? 1.25 : 1.75));
  contenedor.appendChild(renderizador.domElement);

  escena.add(new THREE.AmbientLight(0x2a3a2c, 1.1));
  const luz = new THREE.DirectionalLight(0xdfe8cf, 0.8); luz.position.set(30, 60, 40); escena.add(luz);

  texHalo = crearTexturaHalo();
  crearCorteza(); crearNucleo(); crearEsporas(); crearCeldas();
  bufFinas = new BufferTubos(esMovil ? 8000 : 18000, esMovil ? 4 : 5);
  bufTroncos = new BufferTubos(esMovil ? 6000 : 14000, esMovil ? 6 : 9);
  escena.add(bufFinas.mesh, bufTroncos.mesh);

  const cv = renderizador.domElement;
  cv.addEventListener('pointerdown', alPulsar3D);
  cv.addEventListener('pointermove', (e) => { punteroCanvas = { x: e.clientX, y: e.clientY }; });
  cv.addEventListener('contextmenu', (e) => e.preventDefault());
  window.addEventListener('pointerup', alSoltar3D);
  window.addEventListener('pointercancel', alSoltar3D);
  window.addEventListener('resize', alRedimensionar);

  contenedor.addEventListener('wheel', (e) => {
    e.preventDefault();
    radioCamara = THREE.MathUtils.clamp(radioCamara + e.deltaY * 0.07, 8, 300); actualizarPosicionCamaraEsferica();
  }, { passive: false });
  contenedor.addEventListener('touchmove', (e) => {
    if (e.touches && e.touches.length === 2) {
      e.preventDefault();
      const d = Math.hypot(e.touches[0].clientX - e.touches[1].clientX, e.touches[0].clientY - e.touches[1].clientY);
      if (prevTouchDist > 0) { radioCamara = THREE.MathUtils.clamp(radioCamara + (prevTouchDist - d) * 0.45, 8, 300); actualizarPosicionCamaraEsferica(); }
      prevTouchDist = d;
    }
  }, { passive: false });
  contenedor.addEventListener('touchend', () => { prevTouchDist = -1; });

  animar();
}

/* ---------------------------------------------------------------------
   2. CORTEZA TERRESTRE
   --------------------------------------------------------------------- */
const uCorteza = {
  uImpactos:   { value: Array.from({ length: MAX_IMPACTOS }, () => new THREE.Vector4(0, 0, 0, -1)) },
  uImpactoCol: { value: Array.from({ length: MAX_IMPACTOS }, () => new THREE.Color(PALETA.musgo)) },
  uColonias:   { value: Array.from({ length: MAX_COLONIAS }, () => new THREE.Vector4(0, 0, 0, -1)) },
  uColRad:     { value: new Array(MAX_COLONIAS).fill(0) },
  uNutricion:  { value: 0 },
  uCobertura:  { value: 0 }
};
let slotImpacto = 0;

// Ruido simplex 3D (Ashima Arts / Stefan Gustavson, licencia MIT)
const SNOISE_GLSL = `
  vec3 mod289(vec3 x){return x-floor(x*(1.0/289.0))*289.0;}
  vec4 mod289(vec4 x){return x-floor(x*(1.0/289.0))*289.0;}
  vec4 permute(vec4 x){return mod289(((x*34.0)+1.0)*x);}
  vec4 taylorInvSqrt(vec4 r){return 1.79284291400159-0.85373472095314*r;}
  float snoise(vec3 v){
    const vec2 C=vec2(1.0/6.0,1.0/3.0); const vec4 D=vec4(0.0,0.5,1.0,2.0);
    vec3 i=floor(v+dot(v,C.yyy)); vec3 x0=v-i+dot(i,C.xxx);
    vec3 g=step(x0.yzx,x0.xyz); vec3 l=1.0-g; vec3 i1=min(g.xyz,l.zxy); vec3 i2=max(g.xyz,l.zxy);
    vec3 x1=x0-i1+C.xxx; vec3 x2=x0-i2+C.yyy; vec3 x3=x0-D.yyy;
    i=mod289(i);
    vec4 p=permute(permute(permute(i.z+vec4(0.0,i1.z,i2.z,1.0))+i.y+vec4(0.0,i1.y,i2.y,1.0))+i.x+vec4(0.0,i1.x,i2.x,1.0));
    float n_=0.142857142857; vec3 ns=n_*D.wyz-D.xzx;
    vec4 j=p-49.0*floor(p*ns.z*ns.z); vec4 x_=floor(j*ns.z); vec4 y_=floor(j-7.0*x_);
    vec4 x=x_*ns.x+ns.yyyy; vec4 y=y_*ns.x+ns.yyyy; vec4 h=1.0-abs(x)-abs(y);
    vec4 b0=vec4(x.xy,y.xy); vec4 b1=vec4(x.zw,y.zw);
    vec4 s0=floor(b0)*2.0+1.0; vec4 s1=floor(b1)*2.0+1.0; vec4 sh=-step(h,vec4(0.0));
    vec4 a0=b0.xzyw+s0.xzyw*sh.xxyy; vec4 a1=b1.xzyw+s1.xzyw*sh.zzww;
    vec3 p0=vec3(a0.xy,h.x); vec3 p1=vec3(a0.zw,h.y); vec3 p2=vec3(a1.xy,h.z); vec3 p3=vec3(a1.zw,h.w);
    vec4 norm=taylorInvSqrt(vec4(dot(p0,p0),dot(p1,p1),dot(p2,p2),dot(p3,p3)));
    p0*=norm.x; p1*=norm.y; p2*=norm.z; p3*=norm.w;
    vec4 m=max(0.6-vec4(dot(x0,x0),dot(x1,x1),dot(x2,x2),dot(x3,x3)),0.0); m=m*m;
    return 42.0*dot(m*m,vec4(dot(p0,x0),dot(p1,x1),dot(p2,x2),dot(p3,x3)));
  }`;

const CORTEZA_VERT = `
  ${GEOIDE_GLSL}
  uniform float uTiempo; uniform float uRadio;
  varying vec3 vDir; varying vec3 vNormalV; varying vec3 vVista;
  void main(){
    vec3 n = normalize(position);
    float r = uRadio + deformacionGeoide(n) + sin(uTiempo*0.5 + n.y*2.0)*0.08;
    vec4 mv = modelViewMatrix * vec4(n*r, 1.0);
    vDir = n; vNormalV = normalize(normalMatrix*n); vVista = -mv.xyz;
    gl_Position = projectionMatrix * mv;
  }`;

const CORTEZA_FRAG = `
  #define MAX_IMP ${MAX_IMPACTOS}
  #define MAX_COL ${MAX_COLONIAS}
  #define OCTAVAS ${esMovil ? 2 : 3}
  uniform float uTiempo, uEsInterna, uRetardo, uAlphaMin, uAlphaMax, uNutricion, uCobertura;
  uniform vec4 uImpactos[MAX_IMP]; uniform vec3 uImpactoCol[MAX_IMP];
  uniform vec4 uColonias[MAX_COL]; uniform float uColRad[MAX_COL];
  varying vec3 vDir; varying vec3 vNormalV; varying vec3 vVista;
  const vec3 ABISMO=vec3(0.020,0.039,0.024), FONDO=vec3(0.106,0.180,0.118), TIERRA=vec3(0.208,0.322,0.220);
  const vec3 MUSGO=vec3(0.369,0.549,0.380), MUSGO2=vec3(0.451,0.608,0.435), CICATRIZ=vec3(0.79,0.84,0.64);
  ${SNOISE_GLSL}
  float fbm(vec3 p){ float a=0.5, s=0.0; for(int i=0;i<OCTAVAS;i++){ s+=a*snoise(p); p*=2.03; a*=0.5; } return s; }
  void main(){
    vec3 N = normalize(vNormalV); if(!gl_FrontFacing) N=-N;
    vec3 V = normalize(vVista);
    float fres = pow(1.0-abs(dot(N,V)), 2.3);
    float n1 = fbm(vDir*5.0);
    float n2 = snoise(vDir*24.0);

    // Suelo: tierra parda + mineral verde + estratos (suma de sinusoides deformada por ruido)
    vec3 suelo = mix(vec3(0.085,0.07,0.05), vec3(0.18,0.15,0.10), 0.5+0.5*n1);
    vec3 mineral = mix(FONDO, TIERRA, 0.5+0.5*n2);
    float estratos = sin(vDir.y*36.0 + n1*5.0) * 0.5 + sin(vDir.y*91.0 + n2*2.0) * 0.2;
    vec3 base = mix(suelo, mineral, clamp(0.45+0.3*estratos, 0.0, 1.0));
    base = mix(base, mix(ABISMO, base*0.55, 0.55+0.45*n1), uEsInterna);   // humus interior

    // Colonias: musgo que se expande + cicatriz luminosa donde emergió un tronco
    float musgo = 0.0, cicatriz = 0.0;
    for(int i=0;i<MAX_COL;i++){
      vec4 c = uColonias[i]; if(c.w < 0.0) continue;
      float ang = acos(clamp(dot(vDir, c.xyz), -1.0, 1.0));
      musgo = max(musgo, 1.0 - smoothstep(uColRad[i]-0.16, uColRad[i], ang));
      float dr = (ang - 0.07) / 0.028;
      cicatriz = max(cicatriz, exp(-dr*dr) * (0.55 + 0.45*sin(n2*6.0 + uTiempo*0.5)));
    }
    musgo = max(musgo, smoothstep(0.82, 1.0, uCobertura));
    musgo *= (1.0 - uEsInterna) * (0.7 + 0.3*smoothstep(-0.3, 0.4, n1 + n2*0.3));
    cicatriz *= (1.0 - uEsInterna);
    vec3 musgoCol = mix(TIERRA, MUSGO, 0.5+0.5*n2) * (0.75 + 0.35*n1);
    base = mix(base, musgoCol, musgo);

    float lam = max(dot(N, normalize(vec3(0.4,0.7,0.55))), 0.0)*0.6 + 0.4;
    vec3 col = base * lam * (0.85 + 0.3*n1);

    // Nutrición: impactos de raíces finas sobre la cara interna
    float brillo = 0.0; vec3 colB = vec3(0.0);
    for(int i=0;i<MAX_IMP;i++){
      vec4 imp = uImpactos[i]; if(imp.w < 0.0) continue;
      float edad = uTiempo - imp.w - uRetardo; if(edad < 0.0) continue;
      float d = distance(vDir, imp.xyz);
      float rad = 0.045 + min(edad*0.03, 0.17);
      float k = exp(-(d*d)/(rad*rad)) * (0.28 + 0.14*sin(uTiempo*1.7 + float(i)*1.7) + 0.06*sin(uTiempo*4.3 + float(i)) + exp(-edad*1.3)*0.8);
      brillo += k; colB += k * mix(MUSGO, uImpactoCol[i], 0.25);
    }
    col += colB * 0.45;
    col += CICATRIZ * cicatriz * 0.55;
    col += MUSGO2 * uNutricion * 0.05;
    col = min(col, MUSGO2 * 1.4);

    float alpha = mix(uAlphaMin, uAlphaMax, fres) + min(brillo,1.5)*0.28 + musgo*0.55 + cicatriz*0.35 + uNutricion*0.05;
    gl_FragColor = vec4(col, clamp(alpha, 0.0, 0.97));
  }`;

function materialCorteza(radio, esInterna, retardo, aMin, aMax) {
  return new THREE.ShaderMaterial({
    uniforms: Object.assign({
      uTiempo: U_TIEMPO, uRadio: { value: radio }, uEsInterna: { value: esInterna ? 1 : 0 },
      uRetardo: { value: retardo }, uAlphaMin: { value: aMin }, uAlphaMax: { value: aMax }
    }, uCorteza),
    vertexShader: CORTEZA_VERT, fragmentShader: CORTEZA_FRAG,
    transparent: true, depthWrite: false, side: THREE.DoubleSide
  });
}

function crearCorteza() {
  const geo = new THREE.SphereGeometry(1, CORTEZA.segW, CORTEZA.segH);
  cortezaInterna = new THREE.Mesh(geo, materialCorteza(CORTEZA.r1, true, 0, 0.04, 0.5));
  cortezaExterna = new THREE.Mesh(geo, materialCorteza(CORTEZA.r2, false, 0.9, 0.09, 0.95));
  cortezaInterna.renderOrder = 2; cortezaExterna.renderOrder = 3;
  escena.add(cortezaInterna, cortezaExterna);

  const N = esMovil ? 500 : 1100, pos = new Float32Array(N * 6), rng = mulberry32(7);
  for (let i = 0; i < N; i++) {
    const n = vectorAleatorio(rng), d = deformacionGeoide(n);
    const a = n.clone().multiplyScalar(CORTEZA.r1 + d + 0.3), b = n.clone().multiplyScalar(CORTEZA.r2 + d - 0.3 - rng() * 4);
    pos.set([a.x, a.y, a.z, b.x, b.y, b.z], i * 6);
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(pos, 3));
  fibrasCorteza = new THREE.LineSegments(g, new THREE.LineBasicMaterial({ color: PALETA.tierra, transparent: true, opacity: 0.2, depthWrite: false }));
  fibrasCorteza.renderOrder = 1; escena.add(fibrasCorteza);
}

function registrarImpacto(dir, colorHex, edad = 0) {
  const s = slotImpacto++ % MAX_IMPACTOS;
  uCorteza.uImpactos.value[s].set(dir.x, dir.y, dir.z, U_TIEMPO.value - edad);
  uCorteza.uImpactoCol.value[s].set(colorHex);
  estado.impactosTotales++;
  uCorteza.uNutricion.value = Math.min(1, estado.impactosTotales / 90);
}

function crearNucleo() {
  nucleo = new THREE.Mesh(new THREE.IcosahedronGeometry(2.4, 2),
    new THREE.MeshBasicMaterial({ color: PALETA.musgoClaro, wireframe: true, transparent: true, opacity: 0.55 }));
  const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: texHalo, color: PALETA.musgo, transparent: true, opacity: 0.7, blending: THREE.AdditiveBlending, depthWrite: false }));
  halo.scale.setScalar(11); nucleo.add(halo); escena.add(nucleo);
}

function puntosLuminosos(N, rMin, rMax, semilla, tam, opacidad) {
  const pos = new Float32Array(N * 3), rng = mulberry32(semilla);
  for (let i = 0; i < N; i++) { const n = vectorAleatorio(rng), r = rMin + rng() * (rMax - rMin); pos.set([n.x * r, n.y * r, n.z * r], i * 3); }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(pos, 3));
  return new THREE.Points(g, new THREE.PointsMaterial({ map: texHalo, color: PALETA.musgoClaro, size: tam, transparent: true, opacity: opacidad, depthWrite: false, blending: THREE.AdditiveBlending }));
}
function crearEsporas() {
  esporas = puntosLuminosos(esMovil ? 350 : 800, 5, CORTEZA.r1 - 2, 99, 0.8, 0.5);
  polen = puntosLuminosos(esMovil ? 300 : 700, CORTEZA.r2 + 3, CORTEZA.r2 + 26, 31, 0.7, 0);
  escena.add(esporas, polen);
}

/* ---------------------------------------------------------------------
   3. BUFFERS DE RAÍCES
   ---------------------------------------------------------------------
   Todas las raíces viven en 2 mallas pre-asignadas (finas / troncos):
   un único draw call cada una. Las finas son un ring-buffer: al llenarse
   se reescriben las más viejas (optimización que pediste); los troncos
   colectivos tienen mucho más margen. Los NODOS nunca se borran.
   --------------------------------------------------------------------- */
const RAIZ_VERT = `
  attribute vec3 aColor; attribute vec4 aDatos; attribute vec3 aEje;
  uniform float uTiempo, uTSim;
  varying vec3 vColor; varying float vDist; varying vec3 vNormalV; varying vec3 vVista;
  void main(){
    float r = aDatos.z;
    vec3 centro = position - normal*r;
    float crecer = smoothstep(aDatos.y, aDatos.y + 0.7, uTSim);
    vec3 p = centro + normal*r*crecer;
    // Onda viajera: suma de 3 sinusoides a lo largo de la raíz (señal neuronal)
    float d = aDatos.x, t = uTiempo;
    p += aEje * aDatos.w * (sin(d*0.9 - t*1.3) + 0.5*sin(d*1.9 - t*2.6 + 1.1) + 0.33*sin(d*3.1 - t*3.9 + 2.3));
    vColor = aColor; vDist = d;
    vec4 mv = modelViewMatrix * vec4(p, 1.0);
    vNormalV = normalize(normalMatrix*normal); vVista = -mv.xyz;
    gl_Position = projectionMatrix * mv;
  }`;
const RAIZ_FRAG = `
  uniform float uTiempo;
  varying vec3 vColor; varying float vDist; varying vec3 vNormalV; varying vec3 vVista;
  void main(){
    vec3 N = normalize(vNormalV), V = normalize(vVista);
    float lam = max(dot(N, normalize(vec3(0.4,0.7,0.55))), 0.0);
    float fres = pow(1.0 - abs(dot(N,V)), 2.0);
    float savia = pow(0.5 + 0.5*sin(vDist*0.55 - uTiempo*2.2), 12.0);   // pulsos que viajan hacia afuera
    vec3 col = vColor*(0.55 + 0.55*lam) + mix(vColor, vec3(1.0), 0.25)*fres*0.55 + mix(vColor, vec3(1.0), 0.45)*savia*0.7;
    gl_FragColor = vec4(col, 1.0);
  }`;

class BufferTubos {
  constructor(maxSeg, R) {
    this.max = maxSeg; this.R = R; this.cursor = 0; this.usados = 0;
    this.gen = new Uint32Array(maxSeg);
    const nV = maxSeg * 2 * R;
    this.atr = {
      position: new THREE.BufferAttribute(new Float32Array(nV * 3), 3),
      normal: new THREE.BufferAttribute(new Float32Array(nV * 3), 3),
      aColor: new THREE.BufferAttribute(new Float32Array(nV * 3), 3),
      aDatos: new THREE.BufferAttribute(new Float32Array(nV * 4), 4),
      aEje: new THREE.BufferAttribute(new Float32Array(nV * 3), 3)
    };
    const idx = new Uint32Array(maxSeg * R * 6);
    let k = 0;
    for (let s = 0; s < maxSeg; s++) {
      const b = s * 2 * R;
      for (let j = 0; j < R; j++) {
        const a0 = b + j, a1 = b + (j + 1) % R, c0 = b + R + j, c1 = b + R + (j + 1) % R;
        idx[k++] = a0; idx[k++] = c0; idx[k++] = a1; idx[k++] = a1; idx[k++] = c0; idx[k++] = c1;
      }
    }
    const g = new THREE.BufferGeometry();
    for (const n in this.atr) { this.atr[n].setUsage(THREE.DynamicDrawUsage); g.setAttribute(n, this.atr[n]); }
    g.setIndex(new THREE.BufferAttribute(idx, 1));
    g.setDrawRange(0, 0);
    this.geo = g;
    this.mesh = new THREE.Mesh(g, new THREE.ShaderMaterial({ uniforms: { uTiempo: U_TIEMPO, uTSim: U_TSIM }, vertexShader: RAIZ_VERT, fragmentShader: RAIZ_FRAG }));
    this.mesh.frustumCulled = false;
    this.minS = Infinity; this.maxS = -1;
  }
  escribir(A, B, rA, rB, marco, color, dA, dB, nace, amp) {
    const s = this.cursor; this.cursor = (this.cursor + 1) % this.max;
    this.usados = Math.min(this.usados + 1, this.max); this.gen[s]++;
    const R = this.R, P = this.atr.position.array, N = this.atr.normal.array, C = this.atr.aColor.array, D = this.atr.aDatos.array, E = this.atr.aEje.array;
    for (let k = 0; k < 2; k++) {
      const c = k ? B : A, r = k ? rB : rA, d = k ? dB : dA;
      for (let j = 0; j < R; j++) {
        const ang = j / R * Math.PI * 2, co = Math.cos(ang), si = Math.sin(ang);
        const nx = marco.n.x * co + marco.b.x * si, ny = marco.n.y * co + marco.b.y * si, nz = marco.n.z * co + marco.b.z * si;
        const v = s * 2 * R + k * R + j;
        P[v * 3] = c.x + nx * r; P[v * 3 + 1] = c.y + ny * r; P[v * 3 + 2] = c.z + nz * r;
        N[v * 3] = nx; N[v * 3 + 1] = ny; N[v * 3 + 2] = nz;
        C[v * 3] = color.r; C[v * 3 + 1] = color.g; C[v * 3 + 2] = color.b;
        D[v * 4] = d; D[v * 4 + 1] = nace; D[v * 4 + 2] = r; D[v * 4 + 3] = amp;
        E[v * 3] = marco.n.x; E[v * 3 + 1] = marco.n.y; E[v * 3 + 2] = marco.n.z;
      }
    }
    this.minS = Math.min(this.minS, s); this.maxS = Math.max(this.maxS, s);
    return s;
  }
  subir() {
    if (this.maxS < 0) return;
    const v0 = this.minS * 2 * this.R, v1 = (this.maxS + 1) * 2 * this.R;
    for (const n in this.atr) {
      const a = this.atr[n]; a.updateRange.offset = v0 * a.itemSize; a.updateRange.count = (v1 - v0) * a.itemSize; a.needsUpdate = true;
    }
    this.geo.setDrawRange(0, this.usados * this.R * 6);
    this.minS = Infinity; this.maxS = -1;
  }
  // Colapsa un segmento (se usa al migrarlo al buffer permanente)
  ocultar(s, gen) {
    if (this.gen[s] !== gen) return;
    const R = this.R, P = this.atr.position.array, N = this.atr.normal.array, D = this.atr.aDatos.array;
    for (let v = s * 2 * R; v < (s + 1) * 2 * R; v++) {
      const r = D[v * 4 + 2];
      for (let k = 0; k < 3; k++) P[v * 3 + k] -= N[v * 3 + k] * r;
      D[v * 4 + 2] = 0;
    }
    this.minS = Math.min(this.minS, s); this.maxS = Math.max(this.maxS, s);
  }
  reiniciar() { this.cursor = 0; this.usados = 0; this.gen.fill(0); this.geo.setDrawRange(0, 0); }
}

// Hash espacial de segmentos principales → detección de encuentros
const CELDA_HASH = 2.5, hash = new Map();
const claveHash = (p) => `${Math.floor(p.x / CELDA_HASH)},${Math.floor(p.y / CELDA_HASH)},${Math.floor(p.z / CELDA_HASH)}`;
function insertarHash(p, rid, autores, r, buf, slot) {
  const k = claveHash(p); if (!hash.has(k)) hash.set(k, []);
  hash.get(k).push({ p: p.clone(), rid, autores: new Set(autores), r, buf, slot, gen: buf.gen[slot] });
}
function vecinosHash(p) {
  const res = [], ix = Math.floor(p.x / CELDA_HASH), iy = Math.floor(p.y / CELDA_HASH), iz = Math.floor(p.z / CELDA_HASH);
  for (let x = -1; x <= 1; x++) for (let y = -1; y <= 1; y++) for (let z = -1; z <= 1; z++) {
    const k = `${ix + x},${iy + y},${iz + z}`, l = hash.get(k); if (!l) continue;
    for (let i = l.length - 1; i >= 0; i--) {
      if (l[i].buf.gen[l[i].slot] !== l[i].gen) { l.splice(i, 1); continue; }   // segmento ya purgado
      res.push(l[i]);
    }
  }
  return res;
}

// Registro de segmentos por raíz: permite proteger (hacer permanente) una red entera
const registros = new Map();   // rid → { protegida, segs: [{ buf, slot, gen, args }] }
function registro(rid) { if (!registros.has(rid)) registros.set(rid, { protegida: false, segs: [] }); return registros.get(rid); }
function anotarSegmento(rid, buf, slot, args) { registro(rid).segs.push({ buf, slot, gen: buf.gen[slot], args }); }
// Raíces que participan de un nudo: se copian al buffer permanente y nunca se borran
function protegerRaiz(rid) {
  const reg = registro(rid); if (reg.protegida) return; reg.protegida = true;
  for (const sg of reg.segs) {
    if (sg.buf !== bufFinas) continue;
    if (bufFinas.gen[sg.slot] !== sg.gen) continue;          // ya se había borrado
    bufFinas.ocultar(sg.slot, sg.gen);
    const slot = bufTroncos.escribir(...sg.args);
    sg.buf = bufTroncos; sg.slot = slot; sg.gen = bufTroncos.gen[slot];
    const a = sg.args; insertarHash(a[1], rid, a[10] || [], a[3], bufTroncos, slot);
  }
}

// Alias de cada persona (solo para la lista de Células Conectadas)
const autorAlias = {};

// Halos en las puntas que están creciendo (neuronas activas)
const puntas = new Map();
function marcarPunta(rid, pos, color, radio) {
  let p = puntas.get(rid);
  if (!p) {
    const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: texHalo, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false }));
    escena.add(s); p = { s }; puntas.set(rid, p);
  }
  p.s.position.copy(pos); p.s.material.color.copy(color).lerp(new THREE.Color(PALETA.cicatriz), 0.5);
  p.s.scale.setScalar(1.6 + radio * 5); p.ultimo = U_TIEMPO.value; p.s.visible = true;
}

/* ---------------------------------------------------------------------
   4. RAÍCES
   ---------------------------------------------------------------------
   · Crecen SOLO mientras se mantiene presionado: el largo = tiempo.
   · Velocidad núcleo→corteza: 1 autor 30 s · 2 autores 24 s · 3+ 15 s.
   · Unión propia: nudo chico, la raíz engrosa un poco (+0.35 de fuerza).
   · Unión con otra persona: nudo grande con color mezclado; la raíz pasa
     a ser tronco colectivo: mucho más gruesa, más recta, más rápida.
   · Fuerza < 1.35 → se ancla en la cara interna (nutre).
     Fuerza ≥ 1.35 → atraviesa la corteza y emerge como planta.
   · Al presionar se continúa desde: punta propia detenida, o nodo donde
     participaste, o el núcleo (lo que esté más afuera en esa dirección).
   --------------------------------------------------------------------- */
function nuevaRaiz({ id, autores, autoUniones = 0, origen, dir, propia }) {
  const f = fuerzaDe(autores.size, autoUniones);
  const r = {
    id, autores: new Set(autores), autoUniones, fuerza: f, radio: grosorDe(f), radioObj: grosorDe(f),
    P: origen.clone(), origen: origen.clone(), dir: dir.clone().normalize(), marco: null,
    dist: 0, acum: 0, estado: 'creciendo', enCorteza: false, ultimaUnion: -99, proxRaicilla: 1.5,
    fases: [Math.random() * 6, Math.random() * 6, Math.random() * 6], offsetOnda: Math.random() * 100,
    color: colorMezcla(autores), propia
  };
  estado.raices.set(id, r);
  return r;
}

function direccionDesdePuntero(cx, cy) {
  const rect = renderizador.domElement.getBoundingClientRect();
  raton.x = ((cx - rect.left) / rect.width) * 2 - 1; raton.y = -((cy - rect.top) / rect.height) * 2 + 1;
  raycaster.setFromCamera(raton, camara);
  const hit = V3();
  if (!raycaster.ray.intersectSphere(new THREE.Sphere(V3(), CORTEZA.r2), hit)) raycaster.ray.closestPointToPoint(V3(), hit);
  if (hit.lengthSq() < 1e-4) hit.copy(camara.position);
  return hit.normalize();
}

function elegirInicio(d) {
  let mejor = null, mejorR = -1, tipo = null;
  const LIM = 0.95; // ~55°
  estado.raices.forEach(r => {
    if (r.propia && r.estado === 'detenida' && r.P.length() > 0.1 && r.P.clone().normalize().angleTo(d) < LIM && r.P.length() > mejorR) { mejor = r; mejorR = r.P.length(); tipo = 'raiz'; }
  });
  estado.nodos.forEach(n => {
    if (n.autores.has(miAutor) && n.pos.clone().normalize().angleTo(d) < LIM && n.pos.length() > mejorR) { mejor = n; mejorR = n.pos.length(); tipo = 'nodo'; }
  });
  if (tipo === 'raiz') { mejor.estado = 'creciendo'; return mejor; }
  const id = `${miAutor}-${estado.contadorRaices++}`;
  if (tipo === 'nodo') {
    registro(id).protegida = true;
    return nuevaRaiz({ id, autores: mejor.autores, autoUniones: mejor.autoUniones, origen: mejor.pos, dir: mejor.pos.clone().normalize().lerp(d, 0.5), propia: true });
  }
  const o = vectorAleatorio(Math.random).multiplyScalar(Math.random() * 1.8);
  return nuevaRaiz({ id, autores: new Set([miAutor]), origen: o, dir: d, propia: true });
}

function alPulsar3D(e) {
  desbloquearAudio();
  if (e.isPrimary === false) return;
  estado.presionando = true;
  punteroCanvas = { x: e.clientX, y: e.clientY };
  estado.raizActiva = elegirInicio(direccionDesdePuntero(e.clientX, e.clientY));
}
function alSoltar3D() {
  estado.presionando = false;
  const r = estado.raizActiva;
  if (r && r.estado === 'creciendo') r.estado = 'detenida';
  estado.raizActiva = null;
}

function avanzarRaiz(r, objetivo, dt) {
  const T = TIEMPO_NUCLEO_CORTEZA[Math.min(3, r.autores.size)];
  r.acum += (CORTEZA.r1 / T) * (r.enCorteza ? RESISTENCIA_CORTEZA : 1) * dt;
  while (r.acum >= PASO && r.estado === 'creciendo') { r.acum -= PASO; pasoRaiz(r, objetivo); }
}

function pasoRaiz(r, objetivo) {
  const P = r.P, radial = P.lengthSq() > 0.01 ? P.clone().normalize() : r.dir.clone();
  const directo = THREE.MathUtils.clamp((r.fuerza - 1) / 3, 0, 1);
  const deseo = objetivo.clone().multiplyScalar(CORTEZA.r1).sub(P).normalize();
  // Unión ANTES de anclarse: si hay otra raíz al alcance, se anuda y sigue desde el nudo
  if (!r.enCorteza && r.dist - r.ultimaUnion > DIST_ENTRE_UNIONES && verificarUnion(r)) return;
  // Anastomosis: las hifas se atraen entre sí (atracción hacia la raíz ajena más cercana)
  let atraccion = null;
  if (!r.enCorteza && r.dist - r.ultimaUnion > DIST_ENTRE_UNIONES) {
    let mejor = 7;
    for (const e of vecinosHash(P)) {
      if (e.rid === r.id || e.p.distanceTo(r.origen) < 3) continue;
      if (![...e.autores].some(x => !r.autores.has(x)) && r.autoUniones >= 2) continue;
      const d = e.p.distanceTo(P); if (d < mejor) { mejor = d; atraccion = V3().subVectors(e.p, P).normalize(); }
    }
  }
  const [a, b] = basePerpendicular(r.dir);
  // Meandro orgánico = SUMA DE SINUSOIDES sobre la distancia recorrida (menos meandro cuanto más colectivo)
  const m = 0.2 * (1 - directo * 0.8), s = r.dist, f = r.fases;
  const mA = m * (Math.sin(s * 0.45 + f[0]) + 0.5 * Math.sin(s * 1.1 + f[1]) + 0.25 * Math.sin(s * 2.3 + f[2]));
  const mB = m * (Math.sin(s * 0.38 + f[2]) + 0.5 * Math.sin(s * 1.3 + f[0]) + 0.25 * Math.sin(s * 2.7 + f[1]));
  const nd = r.dir.clone().multiplyScalar(0.82)
    .addScaledVector(deseo, 0.12 + 0.1 * directo)
    .addScaledVector(radial, 0.05 + 0.12 * directo + (r.enCorteza ? 0.9 : 0))
    .addScaledVector(a, mA).addScaledVector(b, mB);
  if (atraccion) nd.addScaledVector(atraccion, 0.35);
  nd.normalize();
  if (nd.dot(radial) < 0.15) nd.addScaledVector(radial, 0.5).normalize();
  r.dir.copy(nd);

  let B = P.clone().addScaledVector(nd, PASO);
  const n = B.clone().normalize(), largo = B.length();

  if (!r.enCorteza && largo >= radioInterno(n)) {
    if (r.fuerza < UMBRAL_ATRAVESAR) {           // raíz fina: se ancla y nutre
      B = n.clone().multiplyScalar(radioInterno(n));
      escribirSegmento(r, P, B); r.estado = 'anclada';
      eventoAncla(n, r.color.getHex(), true);
      return;
    }
    r.enCorteza = true;                          // tronco: entra al manto
    registrarImpacto(n, r.color.getHex()); transmitirRed({ type: 'ancla', n: n.toArray(), col: r.color.getHex(), suave: true });
  }
  if (r.enCorteza && largo >= radioExterno(n)) {
    B = n.clone().multiplyScalar(radioExterno(n));
    escribirSegmento(r, P, B); r.estado = 'emergida';
    eventoEmergencia({ n, fuerza: r.fuerza, autores: [...r.autores], col: r.color.getHex(), semilla: Math.floor(Math.random() * 2 ** 31) }, true);
    return;
  }
  r.radio += (r.radioObj - r.radio) * 0.3;
  escribirSegmento(r, P, B);

  if (!r.enCorteza && r.dist >= r.proxRaicilla) {
    r.proxRaicilla = r.dist + 1.6 + Math.random() * 2;
    if (Math.random() < 0.75) {
      const datos = { semilla: Math.floor(Math.random() * 2 ** 31), p: r.P.toArray(), dir: r.dir.toArray(), largo: 2 + Math.random() * 3 + r.fuerza * 1.2, radio: Math.max(0.035, r.radio * 0.32), col: r.color.getHex(), dist: r.dist };
      crearRaicilla(datos); transmitirRed({ type: 'rcl', ...datos });
    }
  }
}

function escribirSegmento(r, A, B) {
  const t = V3().subVectors(B, A); const L = t.length(); if (L < 1e-4) return;
  t.normalize(); r.marco = transportarMarco(r.marco, t);
  const reg = registro(r.id);
  const colectiva = r.fuerza >= UMBRAL_ATRAVESAR || reg.protegida;
  const buf = colectiva ? bufTroncos : bufFinas;
  const amp = 0.22 / (1 + (r.fuerza - 1) * 1.5);     // los troncos vibran menos
  const rA = r.radioPrevio !== undefined ? r.radioPrevio : r.radio;
  const args = [A.clone(), B.clone(), rA, r.radio, { n: r.marco.n.clone(), b: r.marco.b.clone() }, r.color.clone(), r.dist + r.offsetOnda, r.dist + L + r.offsetOnda, tSim, amp, [...r.autores]];
  const slot = buf.escribir(...args);
  anotarSegmento(r.id, buf, slot, args);
  insertarHash(B, r.id, r.autores, r.radio, buf, slot);
  marcarPunta(r.id, B, r.color, r.radio);
  r.dist += L; r.P.copy(B); r.radioPrevio = r.radio; r.ultimoSeg = U_TIEMPO.value;
  if (r.propia) {
    transmitirRed({ type: 'seg', rid: r.id, a: A.toArray(), b: B.toArray(), ra: rA, rb: r.radio, d0: r.dist - L + r.offsetOnda, d1: r.dist + r.offsetOnda, col: r.color.getHex(), tr: colectiva, aut: [...r.autores], amp, au: miAutor, ac: estado.usuario.color, an: estado.usuario.alias });
    if (!estado.primerCrecimiento) { estado.primerCrecimiento = true; setTimeout(() => document.getElementById('hint')?.classList.add('oculto'), 12000); }
  }
}

// Segmento recibido por red
const marcosRemotos = new Map();
function recibirSegmento(m, historial = false) {
  if (m.au) { autorColores[m.au] = m.ac; if (m.an) autorAlias[m.au] = m.an; }
  const A = V3().fromArray(m.a), B = V3().fromArray(m.b), t = V3().subVectors(B, A).normalize();
  const marco = transportarMarco(marcosRemotos.get(m.rid), t); marcosRemotos.set(m.rid, marco);
  const reg = registro(m.rid);
  const col = new THREE.Color(m.col), buf = (m.tr || reg.protegida) ? bufTroncos : bufFinas;
  const args = [A, B, m.ra, m.rb, marco, col, m.d0, m.d1, historial ? tSim - 5 : tSim, m.amp, m.aut];
  const slot = buf.escribir(...args);
  anotarSegmento(m.rid, buf, slot, args);
  insertarHash(B, m.rid, m.aut, m.rb, buf, slot);
  marcarPunta(m.rid, B, col, m.rb);
  if (historial) { puntas.get(m.rid).ultimo = -99; return; }   // quien entra tarde también ve los nombres
  estado.ultimoSegRemoto = U_TIEMPO.value; estado.nivelRemoto = B.length() / CORTEZA.r2;
}

function verificarUnion(r) {
  for (const e of vecinosHash(r.P)) {
    if (e.rid === r.id || e.p.distanceTo(r.origen) < 3) continue;
    if (e.p.distanceTo(r.P) > 1.9 + r.radio + e.r) continue;
    const nuevos = [...e.autores].filter(a => !r.autores.has(a));
    const colectiva = nuevos.length > 0;
    if (!colectiva && r.autoUniones >= 2) continue;     // evita nudos repetidos sobre raíces paralelas
    nuevos.forEach(a => r.autores.add(a));
    if (!colectiva) r.autoUniones++;
    r.fuerza = fuerzaDe(r.autores.size, r.autoUniones);
    r.radioObj = grosorDe(r.fuerza) * (colectiva ? 1 : 1.0);
    r.color = colorMezcla(r.autores);
    const pos = V3().lerpVectors(r.P, e.p, 0.5);
    escribirSegmento(r, r.P.clone(), pos);           // la raíz se ata al nudo y sigue desde ahí
    r.ultimaUnion = r.dist;
    protegerRaiz(r.id); protegerRaiz(e.rid);
    const datos = { pos: pos.toArray(), autores: [...r.autores], autoUniones: r.autoUniones, colectiva, col: r.color.getHex(), rids: [r.id, e.rid] };
    crearNodo(datos); transmitirRed({ type: 'nodo', ...datos });
    return true;
  }
  return false;
}

// Nudos permanentes: base para seguir creciendo
function crearNodo({ pos, autores, autoUniones, colectiva, col, rids }, silencio = false) {
  if (rids) rids.forEach(protegerRaiz);
  const p = V3().fromArray(pos), set = new Set(autores);
  const radio = colectiva ? 0.55 + 0.28 * set.size : 0.32;
  const geo = new THREE.SphereGeometry(radio, 28, 20), arr = geo.attributes.position, ph = Math.random() * 10;
  for (let i = 0; i < arr.count; i++) {
    const v = V3(arr.getX(i), arr.getY(i), arr.getZ(i)), n = v.clone().normalize();
    v.multiplyScalar(1 + 0.22 * Math.sin(n.x * 5 + ph) * Math.cos(n.y * 4 + ph) + 0.1 * Math.sin(n.z * 9 + ph));
    arr.setXYZ(i, v.x, v.y, v.z);
  }
  geo.computeVertexNormals();
  const c = new THREE.Color(col);
  const mesh = new THREE.Mesh(geo, new THREE.MeshPhongMaterial({ color: c, emissive: c, emissiveIntensity: 0.35, shininess: 60, specular: 0x334433, transparent: true, opacity: 0.92 }));
  mesh.position.copy(p);
  const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: texHalo, color: c.clone().lerp(new THREE.Color(PALETA.cicatriz), 0.4), transparent: true, opacity: colectiva ? 0.85 : 0.5, blending: THREE.AdditiveBlending, depthWrite: false }));
  halo.scale.setScalar(radio * (colectiva ? 9 : 6)); mesh.add(halo);
  escena.add(mesh);
  estado.nodos.push({ pos: p, autores: set, autoUniones: autoUniones || 0, colectiva, mesh, fase: ph });
  if (!silencio) Sonido.union(colectiva);
}

function eventoAncla(n, col, propia) {
  registrarImpacto(n, col);
  Sonido.ancla();
  if (propia) transmitirRed({ type: 'ancla', n: n.toArray(), col });
}

/* ---------------------------------------------------------------------
   5. RAICILLAS (dendritas): crecen solas, deterministas por semilla
   --------------------------------------------------------------------- */
function crearRaicilla(d) {
  const rng = mulberry32(d.semilla);
  estado.raicillas.push({
    rng, P: V3().fromArray(d.p), dir: V3().fromArray(d.dir), restante: d.largo, radio: d.radio,
    color: new THREE.Color(d.col), marco: null, dist: d.dist || 0,
    acum: 0, ramificada: false, largoTotal: d.largo, fases: [rng() * 6, rng() * 6]
  });
  // primera dirección: lateral a la madre
  const rc = estado.raicillas[estado.raicillas.length - 1];
  const [a, b] = basePerpendicular(rc.dir); const az = rng() * Math.PI * 2;
  rc.dir.multiplyScalar(0.45).addScaledVector(a, Math.cos(az)).addScaledVector(b, Math.sin(az)).normalize();
}
function avanzarRaicillas(dt) {
  for (let i = estado.raicillas.length - 1; i >= 0; i--) {
    const rc = estado.raicillas[i];
    rc.acum += 0.9 * dt;
    while (rc.acum >= 0.4 && rc.restante > 0) {
      rc.acum -= 0.4;
      const radial = rc.P.clone().normalize(), [a, b] = basePerpendicular(rc.dir), s = rc.dist;
      const nd = rc.dir.clone().addScaledVector(radial, 0.08)
        .addScaledVector(a, 0.35 * Math.sin(s * 1.7 + rc.fases[0])).addScaledVector(b, 0.35 * Math.sin(s * 2.3 + rc.fases[1]))
        .addScaledVector(vectorAleatorio(rc.rng), 0.15).normalize();
      rc.dir.copy(nd);
      const B = rc.P.clone().addScaledVector(nd, 0.4);
      if (B.length() > radioInterno(B.clone().normalize()) - 0.5) { rc.restante = 0; break; }
      rc.marco = transportarMarco(rc.marco, nd);
      const r1 = Math.max(0.018, rc.radio * 0.93);
      bufFinas.escribir(rc.P, B, rc.radio, r1, rc.marco, rc.color, rc.dist, rc.dist + 0.4, tSim, 0.12);
      rc.P.copy(B); rc.radio = r1; rc.dist += 0.4; rc.restante -= 0.4;
      if (!rc.ramificada && rc.restante < rc.largoTotal * 0.55) {
        rc.ramificada = true;
        if (rc.rng() < 0.5) crearRaicilla({ semilla: Math.floor(rc.rng() * 2 ** 31), p: rc.P.toArray(), dir: rc.dir.toArray(), largo: rc.restante * 0.8, radio: rc.radio * 0.8, col: rc.color.getHex(), dist: rc.dist });
      }
    }
    if (rc.restante <= 0) estado.raicillas.splice(i, 1);
  }
}

/* ---------------------------------------------------------------------
   6. PLANTAS TECNOLÓGICAS
   ---------------------------------------------------------------------
   Geometría procedural en espacio local (Y = arriba), con atributos:
     aOrden 0..1 → orden de aparición (tallo → ramas → hojas)
     aTipo  0 = leño/tallo · 1 = vidrio (hojas/pétalos) · 2 = bio-luz
   El shader revela por aOrden (uCrecer) y la escala crece:
   tallo pequeño → arbolito → árbol, con tope según la fuerza colectiva.
   --------------------------------------------------------------------- */
class Constructor {
  constructor() { this.p = []; this.n = []; this.o = []; this.t = []; this.uv = []; this.iM = []; this.iV = []; }
  vert(p, n, o, t, u, v) { this.p.push(p.x, p.y, p.z); this.n.push(n.x, n.y, n.z); this.o.push(o); this.t.push(t); this.uv.push(u, v); return this.p.length / 3 - 1; }
  tubo(pts, radios, ordenes, R, tipo = 0) {
    let marco = null; const anillos = [];
    for (let i = 0; i < pts.length; i++) {
      const t = (i < pts.length - 1 ? V3().subVectors(pts[i + 1], pts[i]) : V3().subVectors(pts[i], pts[i - 1])).normalize();
      marco = transportarMarco(marco, t);
      const ring = [];
      for (let j = 0; j < R; j++) {
        const a = j / R * Math.PI * 2, d = marco.n.clone().multiplyScalar(Math.cos(a)).addScaledVector(marco.b, Math.sin(a));
        ring.push(this.vert(pts[i].clone().addScaledVector(d, radios[i]), d, ordenes[i], tipo, j / R, i / (pts.length - 1)));
      }
      anillos.push(ring);
    }
    for (let i = 0; i < anillos.length - 1; i++) for (let j = 0; j < R; j++) {
      const a = anillos[i][j], b = anillos[i][(j + 1) % R], c = anillos[i + 1][j], d = anillos[i + 1][(j + 1) % R];
      this.iM.push(a, c, b, b, c, d);
    }
  }
  hoja(base, dir, nrm, largo, ancho, o0, o1, curva, tipo = 1) {
    const S = 6, lado = V3().crossVectors(dir, nrm).normalize(), filas = [];
    for (let i = 0; i <= S; i++) {
      const s = i / S, w = Math.sin(Math.PI * Math.min(1, s * 1.08)) * ancho * (1 - 0.25 * s);
      const c = base.clone().addScaledVector(dir, largo * s).addScaledVector(nrm, curva * largo * s * s);
      const fila = [];
      for (let j = 0; j <= 2; j++) {
        const u = j - 1;
        fila.push(this.vert(c.clone().addScaledVector(lado, w * u).addScaledVector(nrm, -Math.abs(u) * w * 0.3), nrm, o0 + (o1 - o0) * s, tipo, s, u));
      }
      filas.push(fila);
    }
    const dst = tipo === 1 ? this.iV : this.iM;
    for (let i = 0; i < S; i++) for (let j = 0; j < 2; j++) {
      const a = filas[i][j], b = filas[i][j + 1], c = filas[i + 1][j], d = filas[i + 1][j + 1];
      dst.push(a, c, b, b, c, d);
    }
  }
  geometria() {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3));
    g.setAttribute('normal', new THREE.Float32BufferAttribute(this.n, 3));
    g.setAttribute('aOrden', new THREE.Float32BufferAttribute(this.o, 1));
    g.setAttribute('aTipo', new THREE.Float32BufferAttribute(this.t, 1));
    g.setAttribute('aUV', new THREE.Float32BufferAttribute(this.uv, 2));
    g.setIndex(this.iM.concat(this.iV));
    g.addGroup(0, this.iM.length, 0); g.addGroup(this.iM.length, this.iV.length, 1);
    g.computeBoundingSphere();
    return g;
  }
}

function curvaOrganica(rng, base, dir, largo, n, curvatura = 0.08, foto = 0.05) {
  const pts = [base.clone()], d = dir.clone(), p = base.clone(), ph = rng() * 6, [a, b] = basePerpendicular(dir);
  for (let i = 1; i < n; i++) {
    d.addScaledVector(a, Math.sin(i * 1.3 + ph) * curvatura).addScaledVector(b, Math.cos(i * 0.9 + ph) * curvatura).addScaledVector(ARRIBA, foto).normalize();
    p.addScaledVector(d, largo / (n - 1)); pts.push(p.clone());
  }
  return { pts, fin: d };
}

function hojasEn(c, rng, punto, dir, cant, largo, ancho, o) {
  const [a, b] = basePerpendicular(dir);
  for (let h = 0; h < cant; h++) {
    const az = h / cant * Math.PI * 2 + rng();
    const ld = dir.clone().multiplyScalar(0.5).addScaledVector(a, Math.cos(az)).addScaledVector(b, Math.sin(az)).addScaledVector(ARRIBA, 0.3).normalize();
    let nrm = ARRIBA.clone().addScaledVector(ld, -ARRIBA.dot(ld)); if (nrm.lengthSq() < 1e-3) nrm = a.clone(); nrm.normalize();
    c.hoja(punto, ld, nrm, largo * (0.8 + rng() * 0.5), ancho, o, Math.min(1, o + 0.07), 0.25);
  }
}

function ramaArbol(c, rng, prof, maxProf, base, dir, largo, radio, o0, paso) {
  const { pts, fin } = curvaOrganica(rng, base, dir, largo, 6, 0.07, 0.06);
  const radios = pts.map((_, i) => THREE.MathUtils.lerp(radio, radio * 0.62, i / (pts.length - 1)));
  const ords = pts.map((_, i) => o0 + paso * i / (pts.length - 1));
  c.tubo(pts, radios, ords, prof < 2 ? 7 : 5);
  const extremo = pts[pts.length - 1], o1 = o0 + paso;
  if (prof < maxProf) {
    const k = 2 + (rng() < 0.45 ? 1 : 0), [a, b] = basePerpendicular(fin);
    for (let h = 0; h < k; h++) {
      const az = h / k * Math.PI * 2 + rng() * 0.8, incl = 0.35 + rng() * 0.45;
      const nd = fin.clone().multiplyScalar(Math.cos(incl)).addScaledVector(a, Math.cos(az) * Math.sin(incl)).addScaledVector(b, Math.sin(az) * Math.sin(incl)).addScaledVector(ARRIBA, 0.15).normalize();
      ramaArbol(c, rng, prof + 1, maxProf, extremo, nd, largo * (0.68 + rng() * 0.12), radio * 0.62, o1, paso);
    }
  }
  if (prof >= maxProf - 1) {
    hojasEn(c, rng, extremo, fin, 3 + Math.floor(rng() * 3), 0.9, 0.3, o1);
    if (rng() < 0.35) c.tubo([extremo, extremo.clone().addScaledVector(fin, 0.25)], [0.12, 0.02], [o1, o1 + 0.05], 5, 2);
  }
}

function generarPlanta(tipo, rng, maxProf = 3) {
  const c = new Constructor();
  if (tipo === 'arbol' || tipo === 'arbolito') {
    const largo = tipo === 'arbol' ? 4 : 2.2, radio = tipo === 'arbol' ? 0.34 : 0.13;
    const paso = 1 / (maxProf + 1.6);
    ramaArbol(c, rng, 0, maxProf, V3(0, -0.4, 0), V3(0, 1, 0), largo, radio, 0, paso);
    for (let k = 0; k < 5; k++) {   // raíces superficiales que abrazan el suelo
      const az = k / 5 * Math.PI * 2 + rng(), d = V3(Math.cos(az), -0.15, Math.sin(az)).normalize();
      const { pts } = curvaOrganica(rng, V3(0, 0.2, 0), d, largo * 0.45, 4, 0.1, -0.02);
      c.tubo(pts, pts.map((_, i) => radio * 0.6 * (1 - i / 4)), pts.map((_, i) => i * 0.03), 5);
    }
  } else if (tipo === 'flor') {
    const { pts, fin } = curvaOrganica(rng, V3(0, -0.2, 0), V3(rng() * 0.3 - 0.15, 1, rng() * 0.3 - 0.15).normalize(), 3, 6, 0.06, 0.04);
    c.tubo(pts, pts.map((_, i) => 0.08 - i * 0.006), pts.map((_, i) => i / 5 * 0.45), 5);
    hojasEn(c, rng, pts[2], fin, 2, 1.0, 0.3, 0.25);
    const top = pts[pts.length - 1], nP = 5 + Math.floor(rng() * 3);
    for (let k = 0; k < nP; k++) {
      const az = k / nP * Math.PI * 2 + rng() * 0.3, out = V3(Math.cos(az), 0, Math.sin(az));
      const pd = out.clone().multiplyScalar(0.55).addScaledVector(fin, 0.85).normalize();
      const nrm = out.clone().multiplyScalar(-1).addScaledVector(pd, out.dot(pd)).normalize();
      c.hoja(top, pd, nrm, 1.5, 0.7, 0.5, 0.85, 0.35);
    }
    for (let k = 0; k < 7; k++) {
      const d = fin.clone().addScaledVector(vectorAleatorio(rng), 0.35).normalize();
      c.tubo([top, top.clone().addScaledVector(d, 0.7)], [0.03, 0.05], [0.6, 0.8], 4, 2);
    }
  } else if (tipo === 'helecho') {
    const nF = 3 + Math.floor(rng() * 2);
    for (let f = 0; f < nF; f++) {
      const az = f / nF * Math.PI * 2 + rng(), out = V3(Math.cos(az), 0, Math.sin(az));
      const pts = [], dirs = []; const p = V3(0, -0.1, 0), d = out.clone().multiplyScalar(0.25).add(ARRIBA).normalize();
      for (let i = 0; i < 9; i++) { pts.push(p.clone()); dirs.push(d.clone()); p.addScaledVector(d, 0.45); d.addScaledVector(out, 0.12).addScaledVector(ARRIBA, -0.06 * i / 9).normalize(); }
      const ords = pts.map((_, i) => i / 8 * 0.6);
      c.tubo(pts, pts.map((_, i) => 0.05 - i * 0.004), ords, 4);
      for (let i = 2; i < 9; i++) {
        const lado = V3().crossVectors(dirs[i], ARRIBA).normalize();
        for (const sg of [-1, 1]) {
          const ld = lado.clone().multiplyScalar(sg).addScaledVector(dirs[i], 0.5).normalize();
          c.hoja(pts[i], ld, ARRIBA.clone(), 0.55 * (1 - i / 12), 0.13, ords[i], ords[i] + 0.12, 0.1);
        }
      }
    }
  } else { // musgo / coral bio-luminiscente
    const n = 8 + Math.floor(rng() * 7);
    for (let k = 0; k < n; k++) {
      const d = vectorAleatorio(rng); d.y = Math.abs(d.y) + 0.4; d.normalize();
      const { pts, fin } = curvaOrganica(rng, V3(0, -0.1, 0), d, 0.4 + rng() * 0.9, 4, 0.15, 0.03);
      const o = rng() * 0.3;
      c.tubo(pts, pts.map((_, i) => 0.07 - i * 0.012), pts.map((_, i) => o + i * 0.12), 4);
      const e = pts[pts.length - 1];
      c.tubo([e, e.clone().addScaledVector(fin, 0.14)], [0.08, 0.02], [o + 0.4, o + 0.45], 5, 2);
      if (rng() < 0.4) c.hoja(e, fin, basePerpendicular(fin)[0], 0.35, 0.2, o + 0.4, o + 0.55, -0.3);
    }
  }
  return c.geometria();
}

const PLANTA_VERT = `
  attribute float aOrden; attribute float aTipo; attribute vec2 aUV;
  uniform float uTiempo, uFase;
  varying float vOrden, vTipo; varying vec2 vUV; varying vec3 vNormalV, vVista, vLocal;
  void main(){
    vec3 p = position;
    float h = max(p.y, 0.0);
    float viento = (sin(uTiempo*0.7 + uFase) + 0.5*sin(uTiempo*1.7 + uFase*1.3) + 0.25*sin(uTiempo*3.1 + uFase*0.7)) * 0.006 * pow(h, 1.6);
    p.x += viento; p.z += viento * 0.6;
    vOrden = aOrden; vTipo = aTipo; vUV = aUV; vLocal = position;
    vec4 mv = modelViewMatrix * vec4(p, 1.0);
    vNormalV = normalize(normalMatrix*normal); vVista = -mv.xyz;
    gl_Position = projectionMatrix * mv;
  }`;
const PLANTA_FRAG = `
  uniform float uTiempo, uCrecer, uFase;
  varying float vOrden, vTipo; varying vec2 vUV; varying vec3 vNormalV, vVista, vLocal;
  const vec3 TIERRA=vec3(0.208,0.322,0.220), MUSGO=vec3(0.369,0.549,0.380), MUSGO2=vec3(0.451,0.608,0.435);
  const vec3 VIDRIO=vec3(0.45,0.72,0.62), LUZ=vec3(0.86,0.9,0.68);
  void main(){
    if(vOrden > uCrecer) discard;
    vec3 N = normalize(vNormalV); if(!gl_FrontFacing) N = -N;
    vec3 V = normalize(vVista);
    float fres = pow(1.0 - abs(dot(N,V)), 2.0);
    float lam = max(dot(N, normalize(vec3(0.4,0.7,0.55))), 0.0)*0.6 + 0.4;
    float df = (vOrden - uCrecer) * 25.0; float frente = exp(-df*df);
    vec3 col; float a = 1.0;
    if(vTipo < 0.5){
      // Tallo: corteza fibrosa (sinusoides) + fibras de luz internas
      float fibra = 0.5 + 0.5*sin(vUV.x*6.2832*4.0 + vLocal.y*3.0);
      col = mix(vec3(0.12,0.10,0.07), TIERRA, 0.35 + 0.4*fibra) * lam;
      col += MUSGO2 * fres * 0.45;
      float pulso = 0.5 + 0.5*sin(vLocal.y*2.0 - uTiempo*1.8 + uFase); col += MUSGO * pow(pulso, 8.0) * 0.35;
      col += LUZ * frente * 0.6;
    } else if(vTipo < 1.5){
      // Hoja de vidrio: translúcida, nervadura y puntos bio-luminiscentes
      float dv = vUV.y * 9.0; float vena = exp(-dv*dv);
      float puntos = step(0.93, sin(vUV.x*47.0) * sin(vUV.y*19.0 + vUV.x*7.0));
      float ds = (vUV.x - fract(uTiempo*0.22 + uFase)) * 7.0; float savia = exp(-ds*ds);
      col = mix(VIDRIO, MUSGO2, vUV.x) * (0.22 + 0.5*fres) + MUSGO2*vena*0.4 + LUZ*puntos*0.7 + VIDRIO*savia*vena*0.6;
      a = clamp(0.16 + fres*0.65 + vena*0.25 + puntos*0.5, 0.0, 0.92);
    } else {
      col = LUZ * (0.75 + 0.25*sin(uTiempo*2.0 + uFase));
    }
    gl_FragColor = vec4(col, a);
  }`;

function crearPlanta({ n, tipo, tam, dur, semilla, maxProf, demora = 0 }) {
  const rng = mulberry32(semilla);
  const geo = generarPlanta(tipo, rng, maxProf);
  const uniforms = { uTiempo: U_TIEMPO, uCrecer: { value: 0 }, uFase: { value: rng() * 10 } };
  const mMadera = new THREE.ShaderMaterial({ uniforms, vertexShader: PLANTA_VERT, fragmentShader: PLANTA_FRAG });
  const mVidrio = new THREE.ShaderMaterial({ uniforms, vertexShader: PLANTA_VERT, fragmentShader: PLANTA_FRAG, transparent: true, depthWrite: false, side: THREE.DoubleSide });
  const mesh = new THREE.Mesh(geo, [mMadera, mVidrio]);
  mesh.position.copy(n).multiplyScalar(radioExterno(n) - 0.25);
  mesh.quaternion.setFromUnitVectors(ARRIBA, n).multiply(new THREE.Quaternion().setFromAxisAngle(ARRIBA, rng() * Math.PI * 2));
  mesh.scale.setScalar(0.001); mesh.renderOrder = 4;
  escena.add(mesh);
  estado.plantas.push({ mesh, uniforms, t0: tSim + demora, dur, tam, listo: false, tipo });
}

function actualizarPlantas() {
  for (const p of estado.plantas) {
    if (p.listo) continue;
    const g = THREE.MathUtils.clamp((tSim - p.t0) / p.dur, 0, 1);
    p.uniforms.uCrecer.value = g * 1.05;
    const e = g * g * (3 - 2 * g);
    p.mesh.scale.setScalar(Math.max(0.001, p.tam * (0.22 + 0.78 * e)));
    if (g >= 1) { p.listo = true; if (p.tipo === 'arbol') Sonido.florecer(); }
  }
}

/* ---------------------------------------------------------------------
   7. EMERGENCIA, COLONIAS, COBERTURA Y FASES
   --------------------------------------------------------------------- */
function crearCeldas() {
  const off = 2 / N_CELDAS, inc = Math.PI * (3 - Math.sqrt(5));
  for (let i = 0; i < N_CELDAS; i++) {
    const y = i * off - 1 + off / 2, r = Math.sqrt(1 - y * y), phi = i * inc;
    estado.celdas.push({ n: V3(Math.cos(phi) * r, y, Math.sin(phi) * r), ocupada: false });
  }
}

function eventoEmergencia(d, propia, edad = 0) {
  const n = Array.isArray(d.n) ? V3().fromArray(d.n) : d.n.clone();
  const rng = mulberry32(d.semilla);
  // Árbol principal: tamaño y complejidad según la fuerza colectiva (4 personas → nogal)
  const tam = THREE.MathUtils.clamp(0.9 + (d.fuerza - UMBRAL_ATRAVESAR) * 0.55, 0.85, 2.6);
  const maxProf = (tam > 1.2 ? 4 : 3) - (esMovil ? 1 : 0);
  crearPlanta({ n, tipo: 'arbol', tam, dur: 70, semilla: d.semilla, maxProf, demora: -edad });
  estado.celdas.forEach(c => { if (c.n.angleTo(n) < 0.14) c.ocupada = true; });

  if (estado.colonias.length < MAX_COLONIAS) {
    const i = estado.colonias.length;
    estado.colonias.push({ n, t0: tSim - edad, omega: 0.0045 * (0.7 + 0.2 * d.fuerza), rho: 0, rhoMax: 1.9, rng, idx: i });
    uCorteza.uColonias.value[i].set(n.x, n.y, n.z, 1);
  }
  estado.emergencias++;
  registrarImpacto(n, d.col);
  if (edad > 0) { Sonido.pendientes++; } else Sonido.emergencia();
  if (propia) transmitirRed({ type: 'emerge', ...d, n: n.toArray() });
}

const TIPOS_COLONIA = ['flor', 'flor', 'helecho', 'helecho', 'musgo', 'musgo', 'arbolito'];
let ultimoTick = 0, ultimoRelleno = 0;
function tickColonias() {
  if (tSim - ultimoTick < 0.5) return; ultimoTick = tSim;
  const libres = [];
  estado.colonias.forEach(col => {
    col.rho = THREE.MathUtils.clamp(col.omega * (tSim - col.t0 - 25), 0, col.rhoMax);
    uCorteza.uColRad.value[col.idx] = col.rho + 0.08;
  });
  estado.celdas.forEach(c => {
    if (c.ocupada) return;
    for (const col of estado.colonias) if (c.n.angleTo(col.n) < col.rho) { libres.push({ c, col }); break; }
  });
  const porTick = libres.length > 20 ? 6 : 2;   // al entrar tarde, el bosque se revela más rápido
  for (let k = 0; k < Math.min(porTick, libres.length); k++) {
    const { c, col } = libres.splice(Math.floor(Math.random() * libres.length), 1)[0];
    poblarCelda(c, col.rng);
  }
  // Al final la Tierra se completa sola: polinización de las celdas restantes
  if (estado.cobertura >= 0.85 && tSim - ultimoRelleno > 1.5) {
    ultimoRelleno = tSim;
    const resto = estado.celdas.filter(c => !c.ocupada);
    if (resto.length) poblarCelda(resto[Math.floor(Math.random() * resto.length)], Math.random);
  }
  const ocupadas = estado.celdas.filter(c => c.ocupada).length;
  estado.cobertura = ocupadas / estado.celdas.length;
  uCorteza.uCobertura.value = estado.cobertura;
  actualizarFase();
}

function poblarCelda(c, rng) {
  c.ocupada = true;
  const n = c.n.clone().addScaledVector(vectorAleatorio(rng), 0.05).normalize();
  const tipo = TIPOS_COLONIA[Math.floor(rng() * TIPOS_COLONIA.length)];
  const tam = tipo === 'arbolito' ? 1.3 + rng() * 0.9 : tipo === 'musgo' ? 1.4 + rng() * 1.0 : 1.0 + rng() * 0.8;
  crearPlanta({ n, tipo, tam, dur: 25 + rng() * 20, semilla: Math.floor(rng() * 2 ** 31), maxProf: esMovil ? 2 : 3, demora: rng() * 5 });
}

const FASES = ['SUBSUELO', 'CICATRIZ', 'BROTE', 'BOSQUE', 'MICELIO TOTAL', 'TIERRA CICATRIZADA'];
function actualizarFase() {
  const c = estado.cobertura;
  let f = 0;
  if (estado.emergencias > 0) f = 1;
  if (c >= 0.15) f = 2; if (c >= 0.4) f = 3; if (c >= 0.75) f = 4; if (c >= 0.999) f = 5;
  if (f !== estado.fase) { estado.fase = f; Sonido.aplicarFase(f); }
  Sonido.actualizarCorte(c, estado.emergencias);
  const el = document.getElementById('fase-nombre');
  if (el) {
    el.innerText = FASES[f];
    document.getElementById('fase-barra').style.width = `${Math.round(c * 100)}%`;
    const colectivos = estado.nodos.filter(n => n.colectiva).length;
    document.getElementById('fase-detalle').innerText = `${Math.round(c * 100)}% · ${estado.nodos.length} nudos (${colectivos} colectivos) · ${estado.emergencias} cicatrices`;
  }
}

/* ---------------------------------------------------------------------
   8. MOTOR SONORO
   ---------------------------------------------------------------------
   · Drones de sinusoides de la serie armónica (estética Radigue): cada
     capa = 2 senos levemente desafinados (batido lento) + LFO de
     amplitud muy lento + paneo que deriva.
   · Empieza con UNA capa. Cada unión colectiva y cada emergencia suma
     una capa: la obra se espesa a medida que crecen los troncos.
   · Unión = dos senos que se acercan hasta coincidir (el batido se
     resuelve) → en las colectivas esa voz queda sonando.
   · Bajo tierra todo pasa por un pasabajos cerrado ("subsuelo"); cada
     vez que un tronco atraviesa la corteza el filtro se abre (barrido)
     y con la cobertura el sonido queda cada vez más limpio.
   · Trance: desde la fase BROTE entra un pulso suave (≈120 bpm) en
     amplitud; en BOSQUE, viento/hojas (ruido filtrado).
   · PC: fundamental 55 Hz (graves reales). CELULAR: fundamental
     implícita 110 Hz desde armónicos ≥ 220 Hz (los parlantes de
     celular no reproducen graves), niveles y filtros ajustados.
   --------------------------------------------------------------------- */
const Sonido = {
  modo: esMovil ? 'cel' : 'pc',
  ctx: null, g: null, capas: [], fuentes: [], capasObjetivo: 1, fase: 0, bloqueoCorte: 0,
  pendientes: 0, ultCapa: -99, ultUnionChica: -99, brillo: 0, luz: null, proxCampana: 0,
  // Intensidad global: arranca al 45% y llega al 100% a medida que el micelio crece
  baseMaster() { return this.modo === 'pc' ? 0.85 : 1.0; },
  intensidad() { return 0.45 + 0.55 * Math.min(1, (this.capasObjetivo - 1) / 7 + estado.cobertura * 0.6 + this.brillo * 0.05); },
  // Árbol completo → la obra se ilumina: acorde mayor agudo + campanas suaves, sobre los drones de raíces
  florecer() {
    this.brillo = Math.min(5, this.brillo + 1);
    if (this.g) { this._luz(); this.ajustarIntensidad(); }
  },
  _luz() {
    const ctx = this.ctx, t = ctx.currentTime;
    if (!this.luz) {
      const g = ctx.createGain(); g.gain.value = 0;
      const hp = ctx.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 160;
      g.connect(hp); hp.connect(this.g.sup);   // por fuera del filtro de tierra: suena "a cielo abierto"
      // 220 · 275 · 330 · 440 · 495 · 660 Hz = 4:5:6:8:9:12 → tríada mayor con novena (afinación justa)
      [220, 275, 330, 440, 495, 660].forEach((f, i) => this.voz(f, 0.035 / (1 + i * 0.25), { destino: g, ataque: 14 + i * 3 }));
      this.luz = { g };
      this.proxCampana = t + 6;
    }
    this.luz.g.gain.setTargetAtTime(0.35 + 0.13 * this.brillo, t, 12);
  },
  campana() {
    const ctx = this.ctx, t = ctx.currentTime;
    const notas = [440, 495, 550, 660, 742.5, 880];            // pentatónica mayor en afinación justa
    const f = notas[Math.floor(Math.random() * notas.length)];
    const g = ctx.createGain(); g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(0.022 * (0.7 + 0.1 * this.brillo), t + 0.06);
    g.gain.exponentialRampToValueAtTime(0.0001, t + 6);
    const o1 = ctx.createOscillator(), o2 = ctx.createOscillator(), g2 = ctx.createGain();
    o1.frequency.value = f; o2.frequency.value = f * 2.001; g2.gain.value = 0.25;   // armónico suave = timbre de campana de vidrio
    o1.connect(g); o2.connect(g2); g2.connect(g); g.connect(this.g.sup);
    o1.start(t); o2.start(t); o1.stop(t + 6.2); o2.stop(t + 6.2);
  },
  cfg() {
    return this.modo === 'pc'
      ? { f0: 55, parciales: [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16], gCapa: 0.05, corteBajo: 420, corteAlto: 9000, tierraTipo: 'lowpass', tierraF: 170, tierraG: 0.07, pulso: [4, 6, 8], max: 12, crecer: [3, 4, 5, 6, 8] }
      : { f0: 110, parciales: [2, 3, 4, 5, 6, 8, 9, 10, 12], gCapa: 0.045, corteBajo: 1000, corteAlto: 9000, tierraTipo: 'bandpass', tierraF: 480, tierraG: 0.05, pulso: [4, 6, 8], max: 9, crecer: [3, 4, 5, 6, 8] };
  },
  construir(ctx) {
    this.ctx = ctx; const c = this.cfg(), t = ctx.currentTime;
    const master = ctx.createGain(); master.gain.setValueAtTime(0.0001, t); master.gain.linearRampToValueAtTime(this.baseMaster() * this.intensidad(), t + 20);  // 20 s de entrada
    const comp = ctx.createDynamicsCompressor();
    comp.threshold.value = -20; comp.knee.value = 14; comp.ratio.value = 3; comp.attack.value = 0.05; comp.release.value = 0.6;
    comp.connect(master); master.connect(ctx.destination);
    const conv = ctx.createConvolver(); conv.buffer = this.impulso(4.5);
    const wet = ctx.createGain(); wet.gain.value = 0.45; conv.connect(wet); wet.connect(comp);
    const filtro = ctx.createBiquadFilter(); filtro.type = 'lowpass'; filtro.Q.value = 0.6; filtro.frequency.value = c.corteBajo;
    const bus = ctx.createGain(); bus.connect(filtro);
    const dry = ctx.createGain(); dry.gain.value = 0.8; filtro.connect(dry); dry.connect(comp); filtro.connect(conv);
    const sup = ctx.createGain(); sup.connect(comp); sup.connect(conv);    // superficie: sin filtro de tierra
    this.g = { master, comp, conv, filtro, bus, sup };
    this.fuentes = []; this.capas = [];

    // Lecho de tierra: ruido marrón filtrado que respira
    const ruido = ctx.createBufferSource(); ruido.buffer = this.ruidoMarron(6); ruido.loop = true;
    const fr = ctx.createBiquadFilter(); fr.type = c.tierraTipo; fr.frequency.value = c.tierraF; fr.Q.value = 0.7;
    const gr = ctx.createGain(); gr.gain.setValueAtTime(0.0001, t); gr.gain.linearRampToValueAtTime(c.tierraG, t + 12);
    this.lfo(0.05, c.tierraG * 0.5, gr.gain);
    ruido.connect(fr); fr.connect(gr); gr.connect(bus); ruido.start(); this.fuentes.push(ruido);

    // Voz de crecimiento: un hilo que sube por los armónicos mientras la raíz crece
    const gc = ctx.createGain(); gc.gain.value = 0; gc.connect(bus);
    const oc1 = ctx.createOscillator(), oc2 = ctx.createOscillator();
    oc1.frequency.value = c.f0 * 3; oc2.frequency.value = c.f0 * 3 * 1.003; oc2.type = 'triangle';
    const gc2 = ctx.createGain(); gc2.gain.value = 0.35;
    oc1.connect(gc); oc2.connect(gc2); gc2.connect(gc); oc1.start(); oc2.start(); this.fuentes.push(oc1, oc2);
    this.crec = { g: gc, o1: oc1, o2: oc2, activo: false, nivel: -1 };

    // La primera capa entra muy lento; al reconstruir (cambio de modo) las demás entran escalonadas
    const n = this.capasObjetivo; this.capasObjetivo = 0;
    this.capa(0, false, 30); this.capasObjetivo = 1;
    this.pendientes += n - 1; this.ultCapa = t;
    this.pulsoVoz = null; this.vientoVoz = null; this.luz = null;
    if (this.brillo > 0) this._luz();
    this.aplicarFase(this.fase, true);
  },
  destruir() {
    if (!this.g) return;
    const t = this.ctx.currentTime, g = this.g, fs = this.fuentes;
    g.master.gain.cancelScheduledValues(t); g.master.gain.setTargetAtTime(0, t, 0.15);
    setTimeout(() => { fs.forEach(f => { try { f.stop(); } catch (e) {} }); try { g.master.disconnect(); } catch (e) {} }, 700);
    this.g = null;
  },
  lfo(frec, prof, destino, tipo = 'sine') {
    const o = this.ctx.createOscillator(), g = this.ctx.createGain();
    o.type = tipo; o.frequency.value = frec; g.gain.value = prof; o.connect(g); g.connect(destino); o.start(); this.fuentes.push(o);
    return { o, g };
  },
  // Una voz drone: dos senos con batido lento; opcionalmente nace como "unión" (glissando que converge)
  voz(f, ganancia, { union = false, permanente = true, destino = null, ataque = 8, glis = 7 } = {}) {
    const ctx = this.ctx, t = ctx.currentTime, beat = 0.06 + Math.random() * 0.2;
    const g = ctx.createGain(); g.gain.setValueAtTime(0.0001, t); g.gain.linearRampToValueAtTime(ganancia, t + ataque);
    const pan = ctx.createStereoPanner ? ctx.createStereoPanner() : null;
    const o1 = ctx.createOscillator(), o2 = ctx.createOscillator();
    if (union) {
      o1.frequency.setValueAtTime(f * 1.035, t); o2.frequency.setValueAtTime(f * 0.965, t);
      o1.frequency.exponentialRampToValueAtTime(f + beat / 2, t + glis); o2.frequency.exponentialRampToValueAtTime(f - beat / 2, t + glis);
    } else { o1.frequency.value = f + beat / 2; o2.frequency.value = f - beat / 2; }
    o1.connect(g); o2.connect(g);
    if (pan) { g.connect(pan); pan.connect(destino || this.g.bus); this.lfo(1 / (40 + Math.random() * 40), 0.6, pan.pan); }
    else g.connect(destino || this.g.bus);
    o1.start(); o2.start(); this.fuentes.push(o1, o2);
    if (permanente) this.lfo(1 / (18 + Math.random() * 30), ganancia * 0.4, g.gain);
    else {
      g.gain.setTargetAtTime(0.0001, t + ataque + 6, 3);
      o1.stop(t + ataque + 22); o2.stop(t + ataque + 22);
    }
    return { g, o1, o2 };
  },
  capa(i, union, ataque) {
    const c = this.cfg(); const p = c.parciales[Math.min(i, c.parciales.length - 1)];
    // las capas agudas entran más bajas: el espectro se abre de grave a agudo
    const v = this.voz(c.f0 * p, c.gCapa / (1 + i * 0.22), { union, ataque: ataque || (union ? 9 : 14), glis: 12 });
    this.capas.push(v);
  },
  agregarCapa(union) {
    if (!this.g) return;
    const c = this.cfg();
    if (this.capasObjetivo < c.max) { this.capa(this.capasObjetivo, union); this.capasObjetivo++; }
    else this.voz(c.f0 * c.parciales[Math.floor(Math.random() * c.max)], c.gCapa * 0.4, { union: true, permanente: false, ataque: 6, glis: 10 });
    this.ultCapa = this.ctx.currentTime;
    this.ajustarIntensidad();
  },
  // Cola: nunca entra más de una capa cada 9 s → construcción lenta y armónica
  tick() {
    if (this.g && this.brillo > 0 && estado.sonidoActivo && this.ctx.currentTime > this.proxCampana) {
      this.campana();
      this.proxCampana = this.ctx.currentTime + Math.max(2.2, 8 - this.brillo * 1.1) + Math.random() * 3;
    }
    if (!this.g || this.pendientes <= 0) return;
    if (this.ctx.currentTime - this.ultCapa < 9) return;
    this.pendientes--; this.agregarCapa(true);
  },
  ajustarIntensidad() {
    if (!this.g) return;
    this.g.master.gain.setTargetAtTime(this.baseMaster() * this.intensidad() * (this.fase === 5 ? 1.15 : 1), this.ctx.currentTime, 12);
  },
  union(colectiva) {
    if (!this.g) return;
    const c = this.cfg();
    if (colectiva) { this.pendientes++; this.tick(); return; }
    const t = this.ctx.currentTime; if (t - this.ultUnionChica < 5) return; this.ultUnionChica = t;
    this.voz(c.f0 * c.parciales[1 + Math.floor(Math.random() * Math.min(4, this.capasObjetivo + 1))] * 2, c.gCapa * 0.35, { union: true, permanente: false, ataque: 4, glis: 8 });
  },
  ancla() {
    if (!this.g || !estado.sonidoActivo) return;
    const ctx = this.ctx, t = ctx.currentTime, c = this.cfg();
    if (t - (this.ultAncla || 0) < 0.4) return; this.ultAncla = t;
    const o = ctx.createOscillator(), g = ctx.createGain();
    o.frequency.value = c.f0 * c.parciales[2 + Math.floor(Math.random() * 4)] * 2;
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.03, t + 0.25); g.gain.exponentialRampToValueAtTime(0.0001, t + 4.5);
    o.connect(g); g.connect(this.g.bus); o.start(t); o.stop(t + 4.6);
  },
  emergencia() {
    if (!this.g) return;
    const ctx = this.ctx, t = ctx.currentTime, c = this.cfg(), f = this.g.filtro.frequency;
    // Barrido: la tierra se abre y el sonido se limpia
    this.bloqueoCorte = t + 9;
    f.cancelScheduledValues(t); f.setTargetAtTime(c.corteAlto * 0.8, t, 1.4); f.setTargetAtTime(this.corteBase || c.corteBajo, t + 8, 3);
    // Respiración de aire: ruido rosado con banda que sube
    const n = ctx.createBufferSource(); n.buffer = this.ruidoMarron(5);
    const bp = ctx.createBiquadFilter(); bp.type = 'bandpass'; bp.Q.value = 1.2; bp.frequency.setValueAtTime(300, t); bp.frequency.exponentialRampToValueAtTime(3200, t + 4.5);
    const g = ctx.createGain(); g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.05, t + 1.5); g.gain.exponentialRampToValueAtTime(0.0001, t + 5);
    n.connect(bp); bp.connect(g); g.connect(this.g.sup); n.start(t); n.stop(t + 5.1);
    this.pendientes++; this.tick();
  },
  actualizarCorte(cobertura, emergencias) {
    if (!this.g) return;
    const c = this.cfg(), t = this.ctx.currentTime;
    const k = Math.min(1, emergencias * 0.1 + cobertura * 0.9);
    this.corteBase = c.corteBajo + (c.corteAlto - c.corteBajo) * Math.pow(k, 1.6);
    if (t > this.bloqueoCorte) this.g.filtro.frequency.setTargetAtTime(this.corteBase, t, 4);
  },
  crecimiento(activo, nivel) {
    if (!this.crec) return;
    const t = this.ctx.currentTime, c = this.cfg();
    if (activo !== this.crec.activo) { this.crec.activo = activo; this.crec.g.gain.setTargetAtTime(activo && estado.sonidoActivo ? (this.modo === 'pc' ? 0.022 : 0.028) : 0, t, activo ? 3 : 2.5); }
    const idx = Math.min(c.crecer.length - 1, Math.floor(nivel * c.crecer.length));
    if (idx !== this.crec.nivel) {
      this.crec.nivel = idx; const f = c.f0 * c.crecer[idx];
      this.crec.o1.frequency.setTargetAtTime(f, t, 1.5); this.crec.o2.frequency.setTargetAtTime(f * 1.004, t, 1.5);
    }
  },
  aplicarFase(f, reconstruyendo = false) {
    this.fase = f; if (!this.g) return;
    const ctx = this.ctx, c = this.cfg(), t = ctx.currentTime;
    if (f >= 2 && !this.pulsoVoz) {
      // Pulso trance: pad de 3 armónicos con amplitud a 2 Hz (≈120 bpm), muy suave
      const g = ctx.createGain(); g.gain.value = 0;
      const lp = ctx.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 1400;
      c.pulso.forEach((p, i) => { const o = ctx.createOscillator(); o.type = i ? 'sine' : 'triangle'; o.frequency.value = c.f0 * p * (1 + i * 0.0015); o.connect(lp); o.start(); this.fuentes.push(o); });
      lp.connect(g); g.connect(this.g.bus);
      const amp = this.modo === 'pc' ? 0.016 : 0.02;
      g.gain.setTargetAtTime(amp, t, reconstruyendo ? 1 : 10);
      const l = this.lfo(2, 0, g.gain);
      this.pulsoVoz = { g, l, amp };
    }
    if (this.pulsoVoz) this.pulsoVoz.l.g.gain.setTargetAtTime(this.pulsoVoz.amp * (f >= 4 ? 0.9 : f >= 3 ? 0.7 : 0.45), t, 8);
    if (f >= 3 && !this.vientoVoz) {
      const n = ctx.createBufferSource(); n.buffer = this.ruidoBlanco(4); n.loop = true;
      const bp = ctx.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 2300; bp.Q.value = 0.8;
      const g = ctx.createGain(); g.gain.value = 0; g.gain.setTargetAtTime(0.008, t, reconstruyendo ? 1 : 12);
      this.lfo(0.07, 0.005, g.gain); this.lfo(0.11, 600, bp.frequency);
      n.connect(bp); bp.connect(g); g.connect(this.g.sup); n.start(); this.fuentes.push(n);
      this.vientoVoz = { g };
    }
    this.ajustarIntensidad();
  },
  impulso(seg) {
    const ctx = this.ctx, len = Math.floor(ctx.sampleRate * seg), b = ctx.createBuffer(2, len, ctx.sampleRate);
    for (let ch = 0; ch < 2; ch++) { const d = b.getChannelData(ch); for (let i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / len, 3.2); }
    return b;
  },
  ruidoMarron(seg) {
    const ctx = this.ctx, len = Math.floor(ctx.sampleRate * seg), b = ctx.createBuffer(1, len, ctx.sampleRate), d = b.getChannelData(0);
    let ult = 0; for (let i = 0; i < len; i++) { ult = (ult + 0.02 * (Math.random() * 2 - 1)) / 1.02; d[i] = ult * 3.5; }
    return b;
  },
  ruidoBlanco(seg) {
    const ctx = this.ctx, len = Math.floor(ctx.sampleRate * seg), b = ctx.createBuffer(1, len, ctx.sampleRate), d = b.getChannelData(0);
    for (let i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
    return b;
  },
  reiniciar() { this.capasObjetivo = 1; this.fase = 0; this.pendientes = 0; this.brillo = 0; if (this.g) { this.destruir(); this.construir(this.ctx); } }
};

let audioDesbloqueado = false;
function desbloquearAudio() {
  if (audioDesbloqueado) return;
  try {
    const C = window.AudioContext || window.webkitAudioContext; if (!C) return;
    audioCtx = audioCtx || new C();
    if (audioCtx.state === 'suspended') audioCtx.resume();
    const o = audioCtx.createOscillator(), g = audioCtx.createGain(); g.gain.value = 0; o.connect(g); g.connect(audioCtx.destination); o.start(0); o.stop(audioCtx.currentTime + 0.1);
    audioDesbloqueado = true;
    Sonido.construir(audioCtx);
  } catch (e) { console.warn(e); }
}

function alternarSonido() {
  estado.sonidoActivo = !estado.sonidoActivo;
  document.getElementById('btn-sound').innerText = estado.sonidoActivo ? 'RESONANCIA: ON' : 'RESONANCIA: OFF';
  if (audioCtx) estado.sonidoActivo ? audioCtx.resume() : audioCtx.suspend();
}
function actualizarBotonModo() {
  const b = document.getElementById('btn-modo-sonido'); if (b) b.innerText = `SONIDO: ${Sonido.modo === 'pc' ? 'PC' : 'CELULAR'}`;
}
function alternarModoSonido() {
  Sonido.modo = Sonido.modo === 'pc' ? 'cel' : 'pc';
  actualizarBotonModo();
  if (Sonido.g) { Sonido.destruir(); Sonido.construir(audioCtx); }
}

/* ---------------------------------------------------------------------
   9. RED P2P
   --------------------------------------------------------------------- */
function iniciarPeerJS() {
  if (typeof Peer === 'undefined') return;
  const hostId = `chthon-geo-${estado.idSala}`;
  miIdPeer = `chthon-peer-${Math.floor(Math.random() * 899999 + 100000)}`;
  const clientPeer = new Peer(miIdPeer, PEER_CONFIG);
  clientPeer.on('open', () => {
    redPeer = clientPeer;
    const connHost = clientPeer.connect(hostId, { reliable: true });
    let conectado = false;
    connHost.on('open', () => { conectado = true; esHost = false; configurarConexionRemota(connHost); connHost.send({ type: 'saludo', avatarIdx: miAvatarIdx, alias: estado.usuario.alias, autor: miAutor }); });
    setTimeout(() => { if (!conectado && !esHost) convertirEnHost(hostId, clientPeer); }, 5000);
  });
  clientPeer.on('error', (err) => { if (err.type === 'peer-unavailable' && !esHost) convertirEnHost(hostId, clientPeer); });
}
function convertirEnHost(hostId, oldPeer) {
  if (esHost) return; esHost = true; if (oldPeer) oldPeer.destroy();
  const hostPeer = new Peer(hostId, PEER_CONFIG);
  hostPeer.on('open', (id) => { redPeer = hostPeer; miIdPeer = id; actualizarListaJugadoresUI(); });
  hostPeer.on('connection', (conn) => configurarConexionRemota(conn));
}
// Historial del mundo: cada peer guarda todos los eventos; el host se lo manda a quien entra
const TIPOS_LOG = new Set(['seg', 'rcl', 'nodo', 'ancla', 'emerge']);
const historialMundo = [];
const MAX_HISTORIAL = 40000;
function anotarHistorial(m) {
  if (!TIPOS_LOG.has(m.type)) return;
  const e = Object.assign({}, m, { ts: tSim }); delete e.senderId;
  historialMundo.push(e);
  if (historialMundo.length > MAX_HISTORIAL) {   // se descartan primero los segmentos sueltos más viejos
    const i = historialMundo.findIndex(x => x.type === 'rcl' || (x.type === 'seg' && !registro(x.rid).protegida));
    historialMundo.splice(i >= 0 ? i : 0, 1);
  }
}
function enviarHistorial(conn) {
  const LOTE = 400;
  conn.send({ type: 'hist-inicio', total: historialMundo.length, ahora: tSim, colores: autorColores, alias: Object.assign({}, autorAlias, { [miAutor]: estado.usuario.alias }) });
  for (let i = 0; i < historialMundo.length; i += LOTE) conn.send({ type: 'hist', lote: historialMundo.slice(i, i + LOTE) });
  conn.send({ type: 'hist-fin' });
}
let ahoraHost = 0;
function aplicarHistorial(lote) {
  for (const m of lote) {
    const edad = Math.max(0, ahoraHost - m.ts);
    if (m.type === 'seg') recibirSegmento(m, true);
    else if (m.type === 'rcl') crearRaicilla(m);
    else if (m.type === 'nodo') crearNodo(m, true);
    else if (m.type === 'ancla') registrarImpacto(V3().fromArray(m.n), m.col, edad);
    else if (m.type === 'emerge') eventoEmergencia(m, false, edad);
    anotarHistorial(m);
  }
}
function finHistorial() {
  for (let k = 0; k < 4; k++) avanzarRaicillas(60);                    // raicillas ya crecidas
  const colectivos = estado.nodos.filter(n => n.colectiva).length;
  Sonido.pendientes += Math.min(10, colectivos);                       // el drone se arma de a poco con lo que ya existe
  document.getElementById('hint')?.classList.add('oculto');
}

function transmitirRed(datos) {
  anotarHistorial(datos);
  datos.senderId = miIdPeer;
  for (const id in estado.conexiones) if (estado.conexiones[id].conn.open) estado.conexiones[id].conn.send(datos);
}
function sincronizarJugadores() {
  if (!esHost) return;
  const players = [];
  for (const id in estado.conexiones) { const c = estado.conexiones[id]; players.push({ id, emoji: c.emoji, color: c.color, alias: c.alias, autor: c.autor }); }
  players.push({ id: miIdPeer, emoji: AVATARES[miAvatarIdx].emoji, color: AVATARES[miAvatarIdx].color, alias: estado.usuario.alias, autor: miAutor, host: true });
  for (const id in estado.conexiones) if (estado.conexiones[id].conn.open) estado.conexiones[id].conn.send({ type: 'sync-players', players });
  actualizarListaJugadoresUI();
}
const TIPOS_RELAY = new Set(['seg', 'rcl', 'nodo', 'ancla', 'emerge']);
function configurarConexionRemota(conn) {
  const key = conn.peer;
  estado.conexiones[key] = { conn, avatarIdx: -1, color: AVATARES[0].color, emoji: AVATARES[0].emoji };
  conn.on('data', (m) => {
    if (m.type === 'saludo' && esHost) {
      let asig = m.avatarIdx;
      const usados = Object.entries(estado.conexiones).filter(([id]) => id !== key).map(([, c]) => c.avatarIdx); usados.push(miAvatarIdx);
      if (usados.includes(asig)) asig = [0, 1, 2, 3].find(i => !usados.includes(i)) ?? 0;
      Object.assign(estado.conexiones[key], { avatarIdx: asig, color: AVATARES[asig].color, emoji: AVATARES[asig].emoji, alias: m.alias || 'Célula', autor: m.autor });
      if (m.autor) { autorAlias[m.autor] = m.alias; autorColores[m.autor] = AVATARES[asig].color; }
      conn.send({ type: 'asignacion', assignedIdx: asig }); sincronizarJugadores();
      enviarHistorial(conn);
    }
    if (m.type === 'asignacion' && !esHost) {
      miAvatarIdx = m.assignedIdx;
      estado.usuario.color = AVATARES[miAvatarIdx].color; estado.usuario.emoji = AVATARES[miAvatarIdx].emoji;
      autorColores[miAutor] = estado.usuario.color;
      estado.raices.forEach(r => { if (r.propia) r.color = colorMezcla(r.autores); });
      document.getElementById('color-hex').innerText = estado.usuario.emoji; document.getElementById('color-hex').style.color = estado.usuario.color;
      actualizarListaJugadoresUI();
    }
    if (m.type === 'sync-players' && !esHost) {
      estado.remotos = m.players.filter(p => p.autor !== miAutor);
      estado.remotos.forEach(p => { if (p.autor) { autorAlias[p.autor] = p.alias; autorColores[p.autor] = p.color; } });
      actualizarListaJugadoresUI();
    }
    if (m.type === 'hist-inicio') { ahoraHost = m.ahora; Object.assign(autorColores, m.colores); Object.assign(autorAlias, m.alias); }
    if (m.type === 'hist') aplicarHistorial(m.lote);
    if (m.type === 'hist-fin') finHistorial();
    if (TIPOS_LOG.has(m.type)) anotarHistorial(m);

    if (m.type === 'seg') recibirSegmento(m);
    if (m.type === 'rcl') crearRaicilla(m);
    if (m.type === 'nodo') crearNodo(m);
    if (m.type === 'ancla') { const n = V3().fromArray(m.n); if (m.suave) registrarImpacto(n, m.col); else eventoAncla(n, m.col, false); }
    if (m.type === 'emerge') eventoEmergencia(m, false);

    if (esHost && TIPOS_RELAY.has(m.type)) {
      for (const id in estado.conexiones) if (id !== key && estado.conexiones[id].conn.open) estado.conexiones[id].conn.send(m);
    }
  });
  conn.on('close', () => { delete estado.conexiones[key]; sincronizarJugadores(); });
}

function actualizarListaJugadoresUI() {
  const lista = document.getElementById('player-list'); if (!lista) return;
  const fila = (color, nombre, emoji, extra = '') =>
    `<li><span class="player-tag-color" style="background:${color}"></span><strong>${escaparHTML(nombre)} ${emoji}</strong>${extra ? `<em class="player-extra">${extra}</em>` : ''}</li>`;
  let html = fila(estado.usuario.color, estado.usuario.alias, estado.usuario.emoji, esHost ? 'vos · host' : 'vos');
  let count = 1;
  if (esHost) {
    for (const c in estado.conexiones) { const x = estado.conexiones[c]; html += fila(x.color, x.alias || 'Célula', x.emoji); count++; }
  } else {
    estado.remotos.forEach(r => { html += fila(r.color, r.alias || 'Célula', r.emoji, r.host ? 'host' : ''); count++; });
  }
  document.getElementById('player-count').innerText = count; lista.innerHTML = html;
}
function escaparHTML(t) { return String(t).replace(/[&<>"']/g, ch => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch])); }

/* ---------------------------------------------------------------------
   10. UI + LOOP
   --------------------------------------------------------------------- */
function limpiarLienzo() {
  bufFinas.reiniciar(); bufTroncos.reiniciar(); hash.clear(); marcosRemotos.clear();
  puntas.forEach(p => escena.remove(p.s)); puntas.clear(); registros.clear();
  estado.nodos.forEach(n => { escena.remove(n.mesh); n.mesh.geometry.dispose(); });
  estado.plantas.forEach(p => { escena.remove(p.mesh); p.mesh.geometry.dispose(); p.mesh.material.forEach(m => m.dispose()); });
  Object.assign(estado, { raices: new Map(), raicillas: [], nodos: [], plantas: [], colonias: [], emergencias: 0, cobertura: 0, fase: 0, impactosTotales: 0, raizActiva: null });
  estado.celdas.forEach(c => c.ocupada = false);
  uCorteza.uImpactos.value.forEach(v => v.set(0, 0, 0, -1)); uCorteza.uColonias.value.forEach(v => v.set(0, 0, 0, -1));
  uCorteza.uNutricion.value = 0; uCorteza.uCobertura.value = 0; slotImpacto = 0;
  historialMundo.length = 0;
  Sonido.reiniciar(); actualizarFase();
}

function alRedimensionar() {
  const cont = document.getElementById('three-canvas'); if (!cont || !camara) return;
  camara.aspect = cont.clientWidth / cont.clientHeight; camara.updateProjectionMatrix(); renderizador.setSize(cont.clientWidth, cont.clientHeight);
}

function iniciarMiniCanvasXYZ() {
  const cont = document.getElementById('mini-canvas');
  miniEscena = new THREE.Scene(); miniCamara = new THREE.PerspectiveCamera(50, 1, 0.1, 100); miniCamara.position.set(0, 0, 4);
  miniRenderizador = new THREE.WebGLRenderer({ alpha: true, antialias: true });
  miniRenderizador.setSize(cont.clientWidth, cont.clientHeight); cont.appendChild(miniRenderizador.domElement);
  miniEscena.add(new THREE.Mesh(new THREE.SphereGeometry(1.3, 16, 16), new THREE.MeshBasicMaterial({ color: 0x8fbc8f, wireframe: true, transparent: true, opacity: 0.35 })));
  miniEscena.add(new THREE.Mesh(new THREE.SphereGeometry(0.25, 8, 8), new THREE.MeshBasicMaterial({ color: PALETA.musgoClaro })));
  miniEscena.add(new THREE.AxesHelper(1.8));
  cont.addEventListener('pointerdown', (e) => { arrastrandoCamara = true; prevCamRaton = { x: e.clientX, y: e.clientY }; });
  window.addEventListener('pointermove', (e) => {
    if (!arrastrandoCamara) return;
    thetaCamara -= (e.clientX - prevCamRaton.x) * 0.015; phiCamara -= (e.clientY - prevCamRaton.y) * 0.015;
    phiCamara = Math.max(0.1, Math.min(Math.PI - 0.1, phiCamara)); actualizarPosicionCamaraEsferica();
    prevCamRaton = { x: e.clientX, y: e.clientY };
  });
  window.addEventListener('pointerup', () => { arrastrandoCamara = false; });
}

function animar() {
  requestAnimationFrame(animar);
  const ahora = performance.now(), dt = Math.min(0.1, (ahora - ultimoFrame) / 1000); ultimoFrame = ahora;
  const dtSim = dt * RAPIDO; tSim += dtSim;
  U_TIEMPO.value += dt; U_TSIM.value = tSim;

  camara.position.lerp(targetCameraPos, 0.08); camara.lookAt(0, 0, 0);
  if (miniRenderizador) { miniCamara.position.copy(camara.position).normalize().multiplyScalar(4); miniCamara.lookAt(0, 0, 0); miniRenderizador.render(miniEscena, miniCamara); }

  // Crecimiento por presión sostenida
  const r = estado.raizActiva;
  if (estado.presionando && r && r.estado === 'creciendo') avanzarRaiz(r, direccionDesdePuntero(punteroCanvas.x, punteroCanvas.y), dtSim);
  avanzarRaicillas(dtSim);
  bufFinas.subir(); bufTroncos.subir();

  // Sonido de crecimiento (local o remoto)
  const creceLocal = r && r.estado === 'creciendo' && estado.presionando;
  const creceRemoto = U_TIEMPO.value - (estado.ultimoSegRemoto || -9) < 0.8;
  Sonido.crecimiento(creceLocal || creceRemoto, creceLocal ? r.P.length() / CORTEZA.r2 : (estado.nivelRemoto || 0));

  // Halos de puntas: se apagan cuando la raíz deja de crecer
  puntas.forEach(p => {
    const k = U_TIEMPO.value - p.ultimo;
    p.s.material.opacity = Math.max(0, 1 - k / 1.5); p.s.visible = k < 1.5;

  });

  actualizarPlantas();
  tickColonias();
  Sonido.tick();

  const t = U_TIEMPO.value, nutri = uCorteza.uNutricion.value, cob = estado.cobertura;
  nucleo.scale.setScalar(1 + Math.sin(t * 2.1) * 0.08 + Math.sin(t * 4.7) * 0.04 + nutri * 0.25);
  nucleo.rotation.y += 0.004; nucleo.rotation.x += 0.002;
  esporas.rotation.y += 0.0006; esporas.material.opacity = 0.38 + Math.sin(t * 0.9) * 0.1;
  polen.rotation.y -= 0.0004; polen.material.opacity = Math.min(0.55, cob * 0.8) * (0.8 + 0.2 * Math.sin(t * 0.6));
  fibrasCorteza.material.opacity = 0.16 + nutri * 0.22;
  estado.nodos.forEach(n => n.mesh.scale.setScalar(1 + (Math.sin(t * 1.6 + n.fase) * 0.12 + Math.sin(t * 3.7 + n.fase) * 0.05) * (n.colectiva ? 1.4 : 1)));
  escena.background.setRGB(0.004 + cob * 0.006, 0.012 + cob * 0.014, 0.008 + cob * 0.008); escena.fog.color.copy(escena.background);

  renderizador.render(escena, camara);
}