/*
 * SIMULADOR DE CARGAS ELÉCTRICAS
 * Código organizado por bloques: estado, ecuaciones, formularios, Canvas,
 * cálculos, interacción del ratón, dinámica de la carga objetivo y animaciones.
 *
 * Nota del modelo dinámico: al iniciar el movimiento solo se desplaza la carga
 * elegida como objetivo. Las demás se mantienen fijas como fuentes del campo.
 * Se usa la segunda ley de Newton con la masa configurable. Las cargas pueden
 * acercarse sin una distancia mínima; solo se evita la coincidencia exacta de posiciones.
 */
(() => {
  'use strict';

  // ---------------------------------------------------------------------------
  // 1. Constantes, estado inicial y referencias a los elementos de la interfaz
  // ---------------------------------------------------------------------------
  const K_COULOMB = 8.99e9;
  const U_CARGA = { C: 1, mC: 1e-3, uC: 1e-6, nC: 1e-9, pC: 1e-12 };
  const U_DIST = { m: 1, cm: 1e-2, mm: 1e-3 };
  // No existe una distancia mínima entre cargas: solo se valida la coincidencia exacta.
  // El pequeño desplazamiento numérico se usa exclusivamente si dos coordenadas son idénticas.
  // Límites numéricos para mantener estable la integración de movimiento en pantalla.
  const ACEL_MAX = 8;       // m/s², límite de seguridad de la simulación visual.
  const VELOC_MAX = 2.5;    // m/s, evita saltos grandes entre fotogramas.
  const ROZAMIENTO = 0.35;  // amortiguamiento suave para facilitar que el movimiento se estabilice.
  const $ = (id) => document.getElementById(id);

  // El tema elegido se conserva entre aperturas del simulador.
  let temaActual = 'light';
  try { temaActual = localStorage.getItem('laboratorio-tema') === 'dark' ? 'dark' : 'light'; } catch (_) {}
  document.documentElement.dataset.theme = temaActual;

  let modo = '1D';
  let unidadCarga = 'uC';
  let unidadDist = 'm';
  let idSiguiente = 4;
  let cargas = [
    { id: 1, nombre: 'q₁', q: 2e-6, x: -1, y: 0 },
    { id: 2, nombre: 'q₂', q: -3e-6, x: 1, y: 0 },
    { id: 3, nombre: 'q₃', q: 1e-6, x: 0, y: 0 }
  ];
  let objetivoId = 2;
  let puntos = [
    { nombre: 'P1', x: -1.8, y: 0 },
    { nombre: 'P2', x: 0.25, y: 0 },
    { nombre: 'P3', x: 2, y: 0 }
  ];

  // La vista se expresa en píxeles por metro y desplazamiento respecto al centro.
  const vista = { zoom: 70, offsetX: 0, offsetY: 0 };
  const canvas = $('plano');
  const ctx = canvas.getContext('2d');
  let anchoCanvas = 0;
  let altoCanvas = 0;
  let dpr = 1;
  let gesto = null;
  let ultimaValidacion = '';
  let animActivo = !window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  let animTiempo = 0;
  let rafAnimacion = null;
  let cacheRutasCampo = { clave: '', rutas: [] };
  let fuerzaInterpolada = null;
  let objetivoInterpolado = null;

  // Estado independiente de la animación de partículas: integra la dinámica de la carga objetivo.
  let movimientoActivo = false;
  let velocidadObjetivo = { x: 0, y: 0 };
  let ultimoTiempoFisica = 0;
  let ultimoRefrescoPanel = 0;
  let objetivoMovimientoId = null;

  // ---------------------------------------------------------------------------
  // 2. Conversiones y funciones físicas solicitadas
  // ---------------------------------------------------------------------------

  /** Convierte una magnitud a unidades SI: coulombs o metros. */
  function conv_unid_base(val, unid) {
    const factor = U_CARGA[unid] ?? U_DIST[unid];
    if (!Number.isFinite(Number(val)) || factor === undefined) return NaN;
    return Number(val) * factor;
  }

  /** Distancia euclidiana en el plano XY, con posiciones expresadas en metros. */
  function calc_dist_2d(p1, p2) {
    return Math.hypot(p2.x - p1.x, (modo === '1D' ? 0 : p2.y - p1.y));
  }

  /** Magnitud de la fuerza eléctrica de Coulomb en newtons. */
  function calc_fuerz_coul(q1, q2, r) {
    if (!(r > 0)) return Infinity;
    return K_COULOMB * Math.abs(q1 * q2) / (r * r);
  }

  /** Vector de campo eléctrico producido por q en pos_p, en N/C. */
  function calc_camp_elec(q, pos_q, pos_p) {
    const dx = pos_p.x - pos_q.x;
    const dy = modo === '1D' ? 0 : pos_p.y - pos_q.y;
    const r2 = dx * dx + dy * dy;
    if (r2 === 0) return { ex: NaN, ey: NaN, magnitud: Infinity, r: 0 };
    const r = Math.sqrt(r2);
    const factor = K_COULOMB * q / (r2 * r);
    return { ex: factor * dx, ey: factor * dy, magnitud: K_COULOMB * Math.abs(q) / r2, r };
  }

  /** Suma las componentes x e y de una lista de vectores. */
  function sum_vect_2d(lista_vect) {
    return lista_vect.reduce((s, v) => ({ x: s.x + (v.x ?? 0), y: s.y + (v.y ?? 0) }), { x: 0, y: 0 });
  }

  /**
   * Comprueba que una posición no sea exactamente igual a la de otra carga.
   * No impone radio ni distancia de seguridad: las cargas pueden estar tan cerca
   * como permita la precisión numérica, tanto al editar como al arrastrar.
   */
  function val_pos_valida(lista_cargas, pos_nueva, idExcluir = null) {
    return !lista_cargas.some(c => c.id !== idExcluir &&
      c.x === pos_nueva.x && (modo === '1D' || c.y === pos_nueva.y));
  }

  /** Desplazamiento diminuto usado únicamente para deshacer una coincidencia exacta. */
  function siguientePosicionX(valor) {
    const paso = Math.max(Number.EPSILON * Math.max(1, Math.abs(valor)) * 4, 1e-12);
    return valor + paso;
  }

  /** Calcula la fuerza vectorial que cada carga fuente ejerce sobre la objetivo. */
  function calc_fuerza_vector(fuente, destino) {
    const dx = destino.x - fuente.x;
    const dy = modo === '1D' ? 0 : destino.y - fuente.y;
    const r2 = dx * dx + dy * dy;
    if (r2 === 0) return { fx: NaN, fy: NaN, magnitud: Infinity, r: 0 };
    const r = Math.sqrt(r2);
    const factor = K_COULOMB * fuente.q * destino.q / (r2 * r);
    return { fx: factor * dx, fy: factor * dy, magnitud: calc_fuerz_coul(fuente.q, destino.q, r), r };
  }

  // ---------------------------------------------------------------------------
  // 3. Funciones auxiliares de formato, validación y cálculo agregado
  // ---------------------------------------------------------------------------
  function num_es(valor, decimales = 4) {
    if (!Number.isFinite(valor)) return '—';
    if (valor === 0) return '0';
    const abs = Math.abs(valor);
    if (abs >= 1e5 || abs < 1e-3) return valor.toExponential(3).replace('e', ' × 10^');
    return valor.toLocaleString('es-MX', { maximumFractionDigits: decimales });
  }

  function fmtCoord(metros) {
    return num_es(metros / U_DIST[unidadDist], 4);
  }

  function fmtCarga(coulombs) {
    return num_es(coulombs / U_CARGA[unidadCarga], 4);
  }

  // Representación numérica simple para los campos editables, sin separadores de miles.
  function valorInput(valor) {
    if (!Number.isFinite(valor)) return '';
    return String(Number(valor.toPrecision(8)));
  }

  // Number('') devuelve cero en JavaScript; esta función trata el campo vacío como inválido.
  function leerNumero(elemento) {
    return elemento && elemento.value.trim() !== '' ? Number(elemento.value) : NaN;
  }

  function mostrarAviso(id, mensaje, tipo = 'error') {
    const el = $(id);
    el.textContent = mensaje;
    el.className = `notice show ${tipo}`;
  }

  function ocultarAviso(id) {
    const el = $(id);
    el.textContent = '';
    el.className = 'notice';
  }

  function validarEstado() {
    if (cargas.length < (modo === '1D' ? 2 : 3)) {
      return `El modo ${modo} requiere al menos ${modo === '1D' ? 2 : 3} cargas.`;
    }
    for (let i = 0; i < cargas.length; i++) {
      for (let j = i + 1; j < cargas.length; j++) {
        const mismaPosicion = cargas[i].x === cargas[j].x &&
          (modo === '1D' || cargas[i].y === cargas[j].y);
        if (mismaPosicion) {
          return `Las cargas ${cargas[i].nombre} y ${cargas[j].nombre} no pueden ocupar exactamente el mismo punto.`;
        }
      }
    }
    return '';
  }

  /** Produce un cálculo individual y el vector resultante de la fuerza neta. */
  function calcularFuerzaNeta() {
    const destino = cargas.find(c => c.id === objetivoId);
    if (!destino) return { destino: null, aportes: [], total: { x: 0, y: 0 }, valido: false };
    const aportes = [];
    cargas.filter(c => c.id !== destino.id).forEach(fuente => {
      const f = calc_fuerza_vector(fuente, destino);
      aportes.push({ fuente, r: f.r, magnitud: f.magnitud, fx: f.fx, fy: f.fy });
    });
    const total = sum_vect_2d(aportes.map(a => ({ x: a.fx, y: a.fy })));
    return { destino, aportes, total, valido: aportes.every(a => Number.isFinite(a.fx) && Number.isFinite(a.fy)) };
  }

  /** Calcula los campos individuales y el total en un punto de prueba. */
  function calcularCampoPunto(punto) {
    const coincide = cargas.find(c => calc_dist_2d(c, punto) < 1e-9);
    if (coincide) return { punto, coincide, aportes: [], total: { x: NaN, y: NaN }, magnitud: Infinity, angulo: NaN };
    const aportes = cargas.map(c => {
      const e = calc_camp_elec(c.q, c, punto);
      return { carga: c, r: e.r, ex: e.ex, ey: e.ey, magnitud: e.magnitud };
    });
    const total = sum_vect_2d(aportes.map(a => ({ x: a.ex, y: a.ey })));
    return {
      punto, aportes, total,
      magnitud: Math.hypot(total.x, total.y),
      angulo: Math.atan2(total.y, total.x) * 180 / Math.PI
    };
  }

  // ---------------------------------------------------------------------------
  // 3A. Dinámica de la carga objetivo y prevención de colisiones
  // ---------------------------------------------------------------------------

  /** Limita la magnitud de un vector sin alterar su dirección. */
  function limitarVector(vector, maximo) {
    const magnitud = Math.hypot(vector.x, vector.y);
    if (magnitud <= maximo || magnitud === 0) return { x: vector.x, y: vector.y };
    const escala = maximo / magnitud;
    return { x: vector.x * escala, y: vector.y * escala };
  }

  /**
   * Permite que la carga objetivo pase a cualquier distancia de las fuentes.
   * Solo si el siguiente paso cae exactamente sobre otra carga, mueve la coordenada
   * x una cantidad numérica imperceptible para evitar una división entre cero.
   */
  function resolverSeparacion(destino, candidata) {
    const pos = { x: candidata.x, y: modo === '1D' ? 0 : candidata.y };

    for (const fuente of cargas) {
      if (fuente.id === destino.id) continue;
      const coincideX = pos.x === fuente.x;
      const coincideY = modo === '1D' || pos.y === fuente.y;
      if (coincideX && coincideY) {
        pos.x = siguientePosicionX(pos.x);
      }
    }
    return pos;
  }

  /**
   * Integra la segunda ley de Newton para la carga seleccionada: a = F_neta / m.
   * El resto de las cargas se consideran fuentes fijas durante esta simulación sencilla.
   */
  function actualizarMovimientoCargas(dt) {
    if (!movimientoActivo || gesto) return;
    const destino = cargas.find(c => c.id === objetivoId);
    const masa = leerNumero($('masaObjetivo'));

    // Comprueba que el objetivo y la masa sean válidos antes de avanzar el tiempo.
    if (!destino || !Number.isFinite(masa) || masa <= 0) {
      detenerMovimiento('La masa debe ser un número mayor que cero.');
      return;
    }
    if (objetivoMovimientoId !== destino.id) {
      objetivoMovimientoId = destino.id;
      velocidadObjetivo = { x: 0, y: 0 };
    }

    const resultado = calcularFuerzaNeta();
    if (!resultado.valido) {
      detenerMovimiento('No se puede mover la carga: revisa las posiciones y los cálculos.');
      return;
    }

    // Aceleración física calculada a partir de la fuerza de Coulomb y la masa indicada.
    const aceleracion = limitarVector({
      x: resultado.total.x / masa,
      y: modo === '1D' ? 0 : resultado.total.y / masa
    }, ACEL_MAX);

    velocidadObjetivo.x += aceleracion.x * dt;
    velocidadObjetivo.y += aceleracion.y * dt;
    // El rozamiento es solo amortiguamiento numérico para que la animación no crezca sin límite.
    const amortiguamiento = Math.exp(-ROZAMIENTO * dt);
    velocidadObjetivo.x *= amortiguamiento;
    velocidadObjetivo.y *= amortiguamiento;
    velocidadObjetivo = limitarVector(velocidadObjetivo, VELOC_MAX);

    // Se calcula una posición tentativa y se corrige antes de modificar el estado real.
    const candidata = {
      x: destino.x + velocidadObjetivo.x * dt,
      y: modo === '1D' ? 0 : destino.y + velocidadObjetivo.y * dt
    };
    const segura = resolverSeparacion(destino, candidata);

    // Última barrera: solo rechaza una coincidencia exacta con otra carga.
    if (val_pos_valida(cargas, segura, destino.id)) {
      destino.x = segura.x;
      destino.y = segura.y;
    } else {
      velocidadObjetivo = { x: 0, y: 0 };
    }

    // Sincroniza las coordenadas y los cálculos visibles sin reconstruir el formulario en cada frame.
    if (animTiempo - ultimoRefrescoPanel > 120) {
      actualizarCamposCargaEnPanel(destino);
      ultimoRefrescoPanel = animTiempo;
    }
  }

  /** Actualiza botones, velocidad y estado de la simulación de movimiento. */
  function detenerMovimiento(mensaje = '') {
    movimientoActivo = false;
    velocidadObjetivo = { x: 0, y: 0 };
    ultimoTiempoFisica = 0;
    actualizarBotonMovimiento();
    if (mensaje) mostrarAviso('avisoCargas', mensaje, 'error');
  }

  function actualizarBotonMovimiento() {
    // Un solo botón gobierna el movimiento en la dimensión que esté seleccionada.
    const boton = $('iniciarSimulacion');
    if (boton) {
      boton.textContent = movimientoActivo ? 'Ⅱ' : '▶';
      boton.title = movimientoActivo ? 'Pausar simulación' : `Iniciar simulación ${modo}`;
      boton.setAttribute('aria-label', boton.title);
      boton.setAttribute('aria-pressed', String(movimientoActivo));
    }
    $('estadoMovimiento').textContent = movimientoActivo ? 'En movimiento' : 'Detenido';
  }

  /** Inicia o detiene el movimiento de la carga objetivo seleccionada. */
  function alternarMovimiento() {
    if (movimientoActivo) {
      detenerMovimiento();
      return;
    }
    const problema = validarEstado();
    const masa = leerNumero($('masaObjetivo'));
    if (problema) {
      mostrarAviso('avisoCargas', problema, 'error');
      return;
    }
    if (!Number.isFinite(masa) || masa <= 0) {
      mostrarAviso('avisoCargas', 'La masa efectiva debe ser un número mayor que cero.', 'error');
      $('masaObjetivo').classList.add('invalid');
      return;
    }
    $('masaObjetivo').classList.remove('invalid');
    ocultarAviso('avisoCargas');
    movimientoActivo = true;
    velocidadObjetivo = { x: 0, y: 0 };
    objetivoMovimientoId = objetivoId;
    ultimoTiempoFisica = 0;

    // El movimiento utiliza el mismo ciclo de animación que el flujo del campo y los vectores.
    if (!animActivo) {
      animActivo = true;
      actualizarBotonAnimacion();
    }
    actualizarBotonMovimiento();
    if (rafAnimacion === null) rafAnimacion = requestAnimationFrame(cicloAnimacion);
  }

  // ---------------------------------------------------------------------------
  // 4. Construcción de los formularios y sincronización de datos
  // ---------------------------------------------------------------------------
  function construirListaCargas() {
    $('contadorCargas').textContent = `${cargas.length} ${cargas.length === 1 ? 'carga' : 'cargas'}`;
    $('listaCargas').innerHTML = cargas.map(c => `
      <div class="charge-row" data-charge="${c.id}">
        <div class="charge-row-head">
          <div class="charge-name"><span class="charge-dot ${c.q < 0 ? 'negative' : ''}"></span>${c.nombre}</div>
          <button class="remove-btn" type="button" data-remove="${c.id}" aria-label="Eliminar ${c.nombre}" title="Eliminar carga">×</button>
        </div>
        <div class="charge-row-fields">
          <div class="mini-field"><label>q (${unidadCarga === 'uC' ? 'µC' : unidadCarga})</label><input data-prop="q" type="number" step="any" value="${valorInput(c.q / U_CARGA[unidadCarga])}" aria-label="Valor de ${c.nombre}" /></div>
          <div class="mini-field"><label>x (${unidadDist})</label><input data-prop="x" type="number" step="any" value="${valorInput(c.x / U_DIST[unidadDist])}" aria-label="Coordenada x de ${c.nombre}" /></div>
          <div class="mini-field"><label>y (${unidadDist})</label><input data-prop="y" type="number" step="any" value="${valorInput(c.y / U_DIST[unidadDist])}" ${modo === '1D' ? 'disabled' : ''} aria-label="Coordenada y de ${c.nombre}" /></div>
        </div>
      </div>`).join('');
    actualizarIndicadorObjetivo();
  }

  // Escapa los valores numéricos antes de insertarlos en atributos HTML.
  function limpiarInput(texto) {
    return String(texto).replace(/[^0-9eE+\-.]/g, '');
  }

  /** Muestra en el menú qué carga se eligió tocándola directamente en el plano. */
  function actualizarIndicadorObjetivo() {
    const indicador = $('objetivoSeleccionado');
    if (!indicador) return;
    if (!cargas.some(c => c.id === objetivoId)) objetivoId = cargas[0]?.id;
    const objetivo = cargas.find(c => c.id === objetivoId);
    if (!objetivo) {
      indicador.textContent = 'No hay una carga objetivo seleccionada.';
      return;
    }
    const unidad = unidadCarga === 'uC' ? 'µC' : unidadCarga;
    indicador.innerHTML = `
      <span class="target-pick-mark" aria-hidden="true">◎</span>
      <span class="target-pick-copy">
        <strong>${objetivo.nombre} · ${fmtCarga(objetivo.q)} ${unidad}</strong>
        <small>Carga objetivo actual · selecciónala tocándola en el plano</small>
      </span>`;
  }

  /** Cambia la carga objetivo cuando el usuario la toca o hace clic sobre ella. */
  function seleccionarCargaObjetivo(id) {
    if (!cargas.some(c => c.id === id)) return;
    if (movimientoActivo) detenerMovimiento();
    if (objetivoId !== id) {
      objetivoId = id;
      velocidadObjetivo = { x: 0, y: 0 };
      objetivoMovimientoId = id;
      fuerzaInterpolada = null;
      objetivoInterpolado = null;
    }
    actualizarIndicadorObjetivo();
    dibujarPlano();
    dibujarResultados();
  }

  function construirPuntos() {
    $('listaPuntos').innerHTML = puntos.map((p, i) => `
      <div class="probe-row" data-point="${i}">
        <div class="probe-tag">${p.nombre}</div>
        <div class="mini-field"><label>x (${unidadDist})</label><input type="number" data-prop="x" step="any" value="${valorInput(p.x / U_DIST[unidadDist])}" aria-label="Coordenada x de ${p.nombre}" /></div>
        <div class="mini-field"><label>y (${unidadDist})</label><input type="number" data-prop="y" step="any" value="${valorInput(p.y / U_DIST[unidadDist])}" ${modo === '1D' ? 'disabled' : ''} aria-label="Coordenada y de ${p.nombre}" /></div>
      </div>`).join('');
  }

  /** Lee las entradas modificadas sin reconstruir el DOM que tiene el foco. */
  function leerEntradasPanel() {
    // La edición manual tiene prioridad sobre la simulación automática.
    if (movimientoActivo) detenerMovimiento();
    let error = '';
    document.querySelectorAll('.charge-row').forEach(row => {
      const id = Number(row.dataset.charge);
      const carga = cargas.find(c => c.id === id);
      if (!carga) return;
      const leer = prop => {
        const el = row.querySelector(`[data-prop="${prop}"]`);
        return el ? Number(el.value) : NaN;
      };
      const qVal = leerNumero(row.querySelector('[data-prop="q"]'));
      const xVal = leerNumero(row.querySelector('[data-prop="x"]'));
      const yVal = modo === '1D' ? 0 : leerNumero(row.querySelector('[data-prop="y"]'));
      const qEl = row.querySelector('[data-prop="q"]');
      const xEl = row.querySelector('[data-prop="x"]');
      const yEl = row.querySelector('[data-prop="y"]');
      qEl.classList.toggle('invalid', !Number.isFinite(qVal));
      xEl.classList.toggle('invalid', !Number.isFinite(xVal));
      if (yEl) yEl.classList.toggle('invalid', modo === '2D' && !Number.isFinite(yVal));
      if (!Number.isFinite(qVal) || !Number.isFinite(xVal) || (modo === '2D' && !Number.isFinite(yVal))) {
        error = 'Hay entradas vacías o no numéricas. Corrige los campos marcados.';
        return;
      }
      const nuevaPos = { x: conv_unid_base(xVal, unidadDist), y: conv_unid_base(yVal, unidadDist) };
      if (!val_pos_valida(cargas, nuevaPos, id)) {
        xEl.classList.add('invalid');
        if (modo === '2D') yEl.classList.add('invalid');
        error = `La carga ${carga.nombre} no puede ocupar exactamente el mismo punto que otra carga.`;
        return;
      }
      carga.q = conv_unid_base(qVal, unidadCarga);
      row.querySelector('.charge-dot').classList.toggle('negative', carga.q < 0);
      carga.x = nuevaPos.x;
      if (modo === '2D') carga.y = nuevaPos.y;
    });

    document.querySelectorAll('.probe-row').forEach(row => {
      const i = Number(row.dataset.point);
      const px = row.querySelector('[data-prop="x"]');
      const py = row.querySelector('[data-prop="y"]');
      const xVal = leerNumero(px), yVal = modo === '1D' ? 0 : leerNumero(py);
      px.classList.toggle('invalid', !Number.isFinite(xVal));
      py.classList.toggle('invalid', modo === '2D' && !Number.isFinite(yVal));
      if (!Number.isFinite(xVal) || (modo === '2D' && !Number.isFinite(yVal))) {
        error = error || `Las coordenadas de ${puntos[i].nombre} deben ser numéricas.`;
        return;
      }
      puntos[i].x = conv_unid_base(xVal, unidadDist);
      if (modo === '2D') puntos[i].y = conv_unid_base(yVal, unidadDist);
    });

    if (error) mostrarAviso('avisoCargas', error, 'error');
    else ocultarAviso('avisoCargas');
    actualizarIndicadorObjetivo();
    dibujarPlano();
    dibujarResultados();
  }

  // ---------------------------------------------------------------------------
  // 5. Sistema de coordenadas y renderizado del plano
  // ---------------------------------------------------------------------------
  function mundo_a_pantalla(p) {
    return {
      x: anchoCanvas / 2 + vista.offsetX + p.x * vista.zoom,
      y: altoCanvas / 2 + vista.offsetY - (modo === '1D' ? 0 : p.y * vista.zoom)
    };
  }

  function pantalla_a_mundo(p) {
    return {
      x: (p.x - anchoCanvas / 2 - vista.offsetX) / vista.zoom,
      y: modo === '1D' ? 0 : -(p.y - altoCanvas / 2 - vista.offsetY) / vista.zoom
    };
  }

  /** Lee una variable CSS para que Canvas siga el tema claro/oscuro. */
  function colorTema(nombre, respaldo) {
    return getComputedStyle(document.documentElement).getPropertyValue(nombre).trim() || respaldo;
  }

  /** Dibuja una cuadrícula cartesiana cuadrada, los ejes y las marcas graduadas. */
  function dib_ejes_malla(contexto, zoom, offset) {
    const w = anchoCanvas, h = altoCanvas;
    contexto.clearRect(0, 0, w, h);
    contexto.fillStyle = colorTema('--canvas-bg', '#ffffff');
    contexto.fillRect(0, 0, w, h);

    // El paso principal cambia con el zoom para conservar marcas legibles.
    const pasos = [0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 5, 10, 20, 50, 100];
    let paso = 1;
    for (const p of pasos) {
      if (p * zoom >= 42) { paso = p; break; }
      paso = p;
    }
    const origen = { x: w / 2 + offset.x, y: h / 2 + offset.y };

    // Líneas secundarias a medio intervalo: aportan una referencia espacial
    // uniforme incluso en el modo 1D, sin dibujar un eje Y físico en ese modo.
    function trazarCuadricula(intervalo, color, grosor) {
      if (!(intervalo > 0)) return;
      contexto.beginPath();
      contexto.strokeStyle = color;
      contexto.lineWidth = grosor;
      const xInicio = Math.floor((-origen.x / zoom) / intervalo) * intervalo;
      for (let x = xInicio, n = 0; origen.x + x * zoom <= w && n < 3000; x += intervalo, n++) {
        const sx = origen.x + x * zoom;
        if (sx >= 0) { contexto.moveTo(sx, 0); contexto.lineTo(sx, h); }
      }
      const yInicio = Math.floor(((origen.y - h) / zoom) / intervalo) * intervalo;
      for (let y = yInicio, n = 0; origen.y - y * zoom >= 0 && n < 3000; y += intervalo, n++) {
        const sy = origen.y - y * zoom;
        if (sy <= h) { contexto.moveTo(0, sy); contexto.lineTo(w, sy); }
      }
      contexto.stroke();
    }
    trazarCuadricula(paso / 2, colorTema('--grid-minor', '#f0f2f4'), .65);
    trazarCuadricula(paso, colorTema('--grid-line', '#e0e4e8'), .95);

    // Ejes principales resaltados.
    contexto.strokeStyle = colorTema('--axis-color', '#42474c');
    contexto.lineWidth = 1.5;
    contexto.beginPath();
    contexto.moveTo(0, origen.y); contexto.lineTo(w, origen.y);
    if (modo === '2D') { contexto.moveTo(origen.x, 0); contexto.lineTo(origen.x, h); }
    contexto.stroke();

    // Graduaciones y números del eje X.
    contexto.fillStyle = colorTema('--axis-label', '#747c83');
    contexto.strokeStyle = colorTema('--axis-color', '#42474c');
    contexto.font = '10px Inter, system-ui, sans-serif';
    contexto.textAlign = 'center';
    contexto.textBaseline = 'top';
    const xMin = Math.ceil((-origen.x / zoom) / paso) * paso;
    for (let x = xMin, n = 0; origen.x + x * zoom <= w && n < 3000; x += paso, n++) {
      const sx = origen.x + x * zoom;
      if (sx < 0 || sx > w) continue;
      contexto.beginPath(); contexto.moveTo(sx, origen.y - 3); contexto.lineTo(sx, origen.y + 3); contexto.stroke();
      if (Math.abs(sx - origen.x) > 19 && origen.y + 5 < h - 12) contexto.fillText(formatoEje(x), sx, origen.y + 6);
    }
    if (modo === '2D') {
      contexto.textAlign = 'right'; contexto.textBaseline = 'middle';
      const yMin = Math.ceil(((origen.y - h) / zoom) / paso) * paso;
      for (let y = yMin, n = 0; origen.y - y * zoom >= 0 && n < 3000; y += paso, n++) {
        const sy = origen.y - y * zoom;
        if (sy < 0 || sy > h) continue;
        contexto.beginPath(); contexto.moveTo(origen.x - 3, sy); contexto.lineTo(origen.x + 3, sy); contexto.stroke();
        if (Math.abs(sy - origen.y) > 16 && origen.x - 7 > 28) contexto.fillText(formatoEje(y), origen.x - 7, sy);
      }
    }
    contexto.fillStyle = colorTema('--axis-label', '#42474c');
    contexto.font = 'bold 11px Inter, system-ui, sans-serif';
    contexto.textAlign = 'right'; contexto.textBaseline = 'top';
    contexto.fillText('x (m)', w - 10, Math.max(7, origen.y - 19));
    if (modo === '2D') {
      contexto.textAlign = 'left'; contexto.textBaseline = 'top';
      contexto.fillText('y (m)', Math.min(w - 40, origen.x + 8), 8);
    }
    contexto.fillStyle = colorTema('--axis-label', '#626b73');
    contexto.font = '10px Inter, system-ui, sans-serif';
    contexto.textAlign = 'left'; contexto.textBaseline = 'top';
    contexto.fillText('O', origen.x + 5, origen.y + 5);
  }

  function formatoEje(valor) {
    return Number(valor.toPrecision(4)).toString();
  }

  /** Calcula el campo en un punto del plano sin modificar el estado. */
  function campoEn(pos) {
    let ex = 0, ey = 0;
    for (const c of cargas) {
      const dx = pos.x - c.x;
      const dy = modo === '1D' ? 0 : pos.y - c.y;
      const r2 = dx * dx + dy * dy;
      if (r2 < 1e-12) return null;
      const r = Math.sqrt(r2);
      const factor = K_COULOMB * c.q / (r2 * r);
      ex += factor * dx;
      ey += factor * dy;
    }
    return { x: ex, y: ey };
  }

  /**
   * En 1D muestra sobre el eje X pequeñas flechas que siguen el sentido local
   * del campo resultante. Así también hay una representación del campo detrás
   * de las cargas cuando el modelo está restringido a una dimensión.
   */
  function dib_line_camp_1d(contexto, lista_cargas) {
    const y = altoCanvas / 2 + vista.offsetY;
    const color = colorTema('--field-line', '#1a73e8');
    contexto.save();
    contexto.strokeStyle = color;
    contexto.fillStyle = color;
    contexto.lineWidth = 1.7;
    contexto.globalAlpha = .62;
    for (let sx = 24; sx < anchoCanvas - 24; sx += 52) {
      const x = (sx - anchoCanvas / 2 - vista.offsetX) / vista.zoom;
      // Evita dibujar flechas encima de los círculos de las cargas.
      if (lista_cargas.some(c => Math.abs((c.x * vista.zoom + anchoCanvas / 2 + vista.offsetX) - sx) < 23)) continue;
      let ex = 0;
      for (const c of lista_cargas) {
        const dx = x - c.x;
        if (dx === 0) continue;
        ex += K_COULOMB * c.q * dx / Math.pow(Math.abs(dx), 3);
      }
      if (!Number.isFinite(ex) || Math.abs(ex) < 1e-18) continue;
      const direccion = Math.sign(ex);
      const inicio = sx - direccion * 11;
      const fin = sx + direccion * 11;
      contexto.beginPath(); contexto.moveTo(inicio, y); contexto.lineTo(fin, y); contexto.stroke();
      contexto.beginPath(); contexto.moveTo(fin, y);
      contexto.lineTo(fin - direccion * 6, y - 4);
      contexto.lineTo(fin - direccion * 6, y + 4);
      contexto.closePath(); contexto.fill();
    }
    contexto.restore();
  }

  /**
   * Traza líneas integradas del campo eléctrico y anima partículas que fluyen
   * desde las cargas positivas. Las rutas se almacenan en caché para evitar
   * recalcular la integración física en cada fotograma. En 1D usa flechas sobre X.
   */
  function dib_line_camp(contexto, lista_cargas) {
    if (modo === '1D') {
      dib_line_camp_1d(contexto, lista_cargas);
      return;
    }
    const clave = JSON.stringify({
      modo, cargas: lista_cargas.map(c => [c.id, c.q, c.x, c.y]),
      zoom: vista.zoom, ox: vista.offsetX, oy: vista.offsetY,
      w: anchoCanvas, h: altoCanvas
    });

    const debeActualizarRutas = cacheRutasCampo.clave !== clave &&
      (!movimientoActivo || animTiempo - (cacheRutasCampo.tiempo || 0) >= 90);
    if (debeActualizarRutas) {
      const rutas = [];
      const positivos = lista_cargas.filter(c => c.q > 0);
      positivos.forEach(carga => {
        const centro = mundo_a_pantalla(carga);
        const cantidad = Math.max(12, Math.min(28, Math.round(14 + Math.abs(carga.q) / 1e-6 * 1.2)));
        for (let i = 0; i < cantidad; i++) {
          const ang = (i / cantidad) * Math.PI * 2;
          let sx = centro.x + Math.cos(ang) * 15;
          let sy = centro.y + Math.sin(ang) * 15;
          const puntosRuta = [{ x: sx, y: sy }];
          let activo = true;
          for (let paso = 0; paso < 700 && activo; paso++) {
            const pos = {
              x: (sx - anchoCanvas / 2 - vista.offsetX) / vista.zoom,
              y: -(sy - altoCanvas / 2 - vista.offsetY) / vista.zoom
            };
            const e = campoEn(pos);
            if (!e) break;
            const mag = Math.hypot(e.x, e.y);
            if (!Number.isFinite(mag) || mag < 1e-18) break;
            const avance = 3.1;
            sx += e.x / mag * avance;
            sy -= e.y / mag * avance;
            if (sx < -10 || sy < -10 || sx > anchoCanvas + 10 || sy > altoCanvas + 10) break;
            for (const destino of lista_cargas) {
              const p = mundo_a_pantalla(destino);
              if (Math.hypot(sx - p.x, sy - p.y) < 10) { activo = false; break; }
            }
            puntosRuta.push({ x: sx, y: sy });
          }
          if (puntosRuta.length > 2) {
            const acumuladas = [0];
            let longitud = 0;
            for (let j = 1; j < puntosRuta.length; j++) {
              longitud += Math.hypot(puntosRuta[j].x - puntosRuta[j - 1].x, puntosRuta[j].y - puntosRuta[j - 1].y);
              acumuladas.push(longitud);
            }
            if (longitud > 12) rutas.push({ puntos: puntosRuta, acumuladas, longitud });
          }
        }
      });
      cacheRutasCampo = { clave, rutas, tiempo: animTiempo };
    }

    contexto.save();
    contexto.strokeStyle = colorTema('--field-line', '#1a73e8');
    contexto.fillStyle = colorTema('--field-line', '#1a73e8');
    cacheRutasCampo.rutas.forEach(ruta => {
      // Halo tenue para que las trayectorias se distingan de la cuadrícula.
      contexto.globalAlpha = .16;
      contexto.lineWidth = 4;
      contexto.setLineDash([]);
      contexto.beginPath();
      contexto.moveTo(ruta.puntos[0].x, ruta.puntos[0].y);
      for (let i = 1; i < ruta.puntos.length; i++) contexto.lineTo(ruta.puntos[i].x, ruta.puntos[i].y);
      contexto.stroke();

      // Trazo principal con guiones animados en el sentido del campo eléctrico.
      contexto.globalAlpha = .78;
      contexto.lineWidth = 1.45;
      contexto.setLineDash([7, 5]);
      contexto.lineDashOffset = animActivo ? -(animTiempo * .035) : 0;
      contexto.beginPath();
      contexto.moveTo(ruta.puntos[0].x, ruta.puntos[0].y);
      for (let i = 1; i < ruta.puntos.length; i++) contexto.lineTo(ruta.puntos[i].x, ruta.puntos[i].y);
      contexto.stroke();

      // Punta de flecha fija para identificar el sentido incluso si se pausan las partículas.
      const objetivoFlecha = ruta.longitud * .55;
      let indiceFlecha = 1;
      while (indiceFlecha < ruta.acumuladas.length - 1 && ruta.acumuladas[indiceFlecha] < objetivoFlecha) indiceFlecha++;
      const aFlecha = ruta.puntos[indiceFlecha - 1], bFlecha = ruta.puntos[indiceFlecha];
      const angFlecha = Math.atan2(bFlecha.y - aFlecha.y, bFlecha.x - aFlecha.x);
      contexto.setLineDash([]);
      contexto.globalAlpha = .88;
      contexto.beginPath();
      contexto.moveTo(bFlecha.x, bFlecha.y);
      contexto.lineTo(bFlecha.x - 8 * Math.cos(angFlecha - Math.PI / 6), bFlecha.y - 8 * Math.sin(angFlecha - Math.PI / 6));
      contexto.lineTo(bFlecha.x - 8 * Math.cos(angFlecha + Math.PI / 6), bFlecha.y - 8 * Math.sin(angFlecha + Math.PI / 6));
      contexto.closePath(); contexto.fill();

      // Dos partículas por trayectoria muestran visualmente el sentido del flujo.
      if (animActivo && ruta.longitud > 35) {
        for (let n = 0; n < 2; n++) {
          const recorrido = (animTiempo * .075 + n * ruta.longitud * .5) % ruta.longitud;
          let indice = 1;
          while (indice < ruta.acumuladas.length - 1 && ruta.acumuladas[indice] < recorrido) indice++;
          const d0 = ruta.acumuladas[indice - 1], d1 = ruta.acumuladas[indice];
          const t = d1 === d0 ? 0 : (recorrido - d0) / (d1 - d0);
          const a = ruta.puntos[indice - 1], b = ruta.puntos[indice];
          const px = a.x + (b.x - a.x) * t;
          const py = a.y + (b.y - a.y) * t;
          contexto.setLineDash([]);
          contexto.globalAlpha = .98;
          contexto.shadowColor = colorTema('--field-line', '#1a73e8');
          contexto.shadowBlur = 7;
          contexto.fillStyle = colorTema('--field-line', '#1a73e8');
          contexto.beginPath(); contexto.arc(px, py, 2.7, 0, Math.PI * 2); contexto.fill();
          contexto.shadowBlur = 0;
          contexto.globalAlpha = .56;
          contexto.setLineDash([5, 8]);
        }
      }
    });
    contexto.restore();
  }

  /** Dibuja un vector con pulso de magnitud y un marcador móvil en su dirección. */
  function dib_vect_fuerz(contexto, origen, vector, color = '#188038', factorVisual = 1, fase = 0, etiqueta = '') {
    const mag = Math.hypot(vector.x, vector.y);
    if (!Number.isFinite(mag) || mag === 0) return;
    const ux = vector.x / mag, uy = vector.y / mag;
    const pulso = animActivo ? 1 + .055 * Math.sin(animTiempo * .004 + fase) : 1;
    const longitudBase = Math.min(105, Math.max(24, 32 + 16 * Math.log10(1 + mag)));
    const longitud = longitudBase * factorVisual * pulso;
    const fin = { x: origen.x + ux * longitud, y: origen.y - uy * longitud };
    const ang = Math.atan2(fin.y - origen.y, fin.x - origen.x);
    contexto.save();
    contexto.strokeStyle = color; contexto.fillStyle = color;
    contexto.lineWidth = animActivo ? 2.45 + .25 * pulso : 2.4;
    contexto.shadowColor = color;
    contexto.shadowBlur = animActivo ? 5 + 3 * pulso : 0;
    contexto.beginPath(); contexto.moveTo(origen.x, origen.y); contexto.lineTo(fin.x, fin.y); contexto.stroke();
    contexto.shadowBlur = 0;
    contexto.beginPath(); contexto.moveTo(fin.x, fin.y);
    contexto.lineTo(fin.x - 9 * Math.cos(ang - Math.PI / 6), fin.y - 9 * Math.sin(ang - Math.PI / 6));
    contexto.lineTo(fin.x - 9 * Math.cos(ang + Math.PI / 6), fin.y - 9 * Math.sin(ang + Math.PI / 6));
    contexto.closePath(); contexto.fill();

    // La flecha de fuerza resultante muestra explícitamente su magnitud y unidad SI.
    if (etiqueta) {
      contexto.save();
      contexto.font = '700 11px Inter, system-ui, sans-serif';
      const anchoTexto = contexto.measureText(etiqueta).width;
      const cajaW = anchoTexto + 12, cajaH = 20;
      const cajaX = Math.max(5, Math.min(anchoCanvas - cajaW - 5, fin.x + 9));
      const cajaY = Math.max(5, Math.min(altoCanvas - cajaH - 5, fin.y - cajaH - 7));
      contexto.globalAlpha = .96;
      contexto.fillStyle = colorTema('--hint-bg', 'rgba(255,255,255,.92)');
      contexto.strokeStyle = color;
      contexto.lineWidth = 1;
      contexto.beginPath();
      if (typeof contexto.roundRect === 'function') contexto.roundRect(cajaX, cajaY, cajaW, cajaH, 5);
      else contexto.rect(cajaX, cajaY, cajaW, cajaH);
      contexto.fill(); contexto.stroke();
      contexto.fillStyle = colorTema('--charge-label', '#3c4043');
      contexto.textAlign = 'left'; contexto.textBaseline = 'middle';
      contexto.fillText(etiqueta, cajaX + 6, cajaY + cajaH / 2);
      contexto.restore();
    }

    // El punto luminoso avanza desde el origen hacia la punta del vector.
    if (animActivo) {
      const t = (animTiempo * .00042 + fase * .137) % 1;
      const px = origen.x + (fin.x - origen.x) * t;
      const py = origen.y + (fin.y - origen.y) * t;
      contexto.shadowColor = color; contexto.shadowBlur = 9;
      contexto.beginPath(); contexto.arc(px, py, 3.1, 0, Math.PI * 2);
      contexto.fillStyle = color; contexto.fill();
      contexto.shadowBlur = 0;
      contexto.beginPath(); contexto.arc(px, py, 1.25, 0, Math.PI * 2);
      contexto.fillStyle = '#ffffff'; contexto.fill();
    }
    contexto.restore();
  }

  /** Renderiza las cargas con signo, etiqueta y zona de interacción. */
  function dib_carg_elem(contexto, lista_cargas) {
    lista_cargas.forEach(c => {
      const p = mundo_a_pantalla(c);
      contexto.save();
      contexto.shadowColor = 'rgba(20,30,45,.15)'; contexto.shadowBlur = 7; contexto.shadowOffsetY = 2;
      const pulso = animActivo ? 1 + .045 * Math.sin(animTiempo * .0045 + c.id) : 1;
      const radio = 13 * pulso;
      // La carga objetivo se distingue con un anillo verde: es el cuerpo sobre el que actúa F_neta.
      if (c.id === objetivoId) {
        contexto.beginPath(); contexto.arc(p.x, p.y, radio + 9, 0, Math.PI * 2);
        contexto.strokeStyle = colorTema('--force-color', '#188038');
        contexto.lineWidth = 1.5; contexto.setLineDash([4, 3]); contexto.stroke(); contexto.setLineDash([]);
      }
      contexto.beginPath(); contexto.arc(p.x, p.y, radio + 5, 0, Math.PI * 2);
      contexto.fillStyle = c.q >= 0 ? 'rgba(26,115,232,.10)' : 'rgba(217,48,37,.10)'; contexto.fill();
      contexto.beginPath(); contexto.arc(p.x, p.y, radio, 0, Math.PI * 2);
      contexto.fillStyle = c.q >= 0 ? colorTema('--blue', '#1a73e8') : colorTema('--red', '#d93025'); contexto.fill();
      contexto.shadowColor = 'transparent'; contexto.shadowBlur = 0; contexto.shadowOffsetY = 0;
      contexto.strokeStyle = '#fff'; contexto.lineWidth = 2;
      contexto.beginPath(); contexto.moveTo(p.x - 6, p.y); contexto.lineTo(p.x + 6, p.y);
      if (c.q >= 0) { contexto.moveTo(p.x, p.y - 6); contexto.lineTo(p.x, p.y + 6); }
      contexto.stroke();
      contexto.fillStyle = colorTema('--charge-label', '#3c4043'); contexto.font = 'bold 11px Inter, system-ui, sans-serif';
      contexto.textAlign = 'center'; contexto.textBaseline = 'bottom';
      contexto.fillText(`${c.nombre} (${fmtCarga(c.q)} ${unidadCarga === 'uC' ? 'µC' : unidadCarga})`, p.x, p.y - 17);
      contexto.restore();
    });
  }

  function dib_puntos_prueba(contexto) {
    puntos.forEach((punto, i) => {
      const p = mundo_a_pantalla(punto);
      contexto.save();
      contexto.beginPath(); contexto.arc(p.x, p.y, 5, 0, Math.PI * 2);
      contexto.fillStyle = colorTema('--canvas-bg', '#ffffff'); contexto.fill(); contexto.lineWidth = 2; contexto.strokeStyle = colorTema('--probe-color', '#7e57c2'); contexto.stroke();
      const resultado = calcularCampoPunto(punto);
      if (!resultado.coincide) dib_vect_fuerz(contexto, p, resultado.total, colorTema('--probe-color', '#7e57c2'), .72, i + 1);
      contexto.fillStyle = colorTema('--probe-color', '#6941a5'); contexto.font = 'bold 11px Inter, system-ui, sans-serif';
      contexto.textAlign = 'left'; contexto.textBaseline = 'top'; contexto.fillText(punto.nombre, p.x + 8, p.y + 7);
      contexto.restore();
    });
  }

  function dibujarPlano() {
    if (!canvas.clientWidth || !canvas.clientHeight) return;
    const rect = canvas.getBoundingClientRect();
    dpr = Math.max(1, window.devicePixelRatio || 1);
    anchoCanvas = rect.width; altoCanvas = rect.height;
    const wPix = Math.round(anchoCanvas * dpr), hPix = Math.round(altoCanvas * dpr);
    if (canvas.width !== wPix || canvas.height !== hPix) { canvas.width = wPix; canvas.height = hPix; }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    dib_ejes_malla(ctx, vista.zoom, { x: vista.offsetX, y: vista.offsetY });
    dib_line_camp(ctx, cargas);

    // Vectores de fuerza sobre la carga seleccionada.
    const fuerza = calcularFuerzaNeta();
    if (fuerza.destino && fuerza.valido) {
      const origen = mundo_a_pantalla(fuerza.destino);
      if (!fuerzaInterpolada || objetivoInterpolado !== fuerza.destino.id) {
        fuerzaInterpolada = { x: fuerza.total.x, y: fuerza.total.y };
        objetivoInterpolado = fuerza.destino.id;
      } else if (animActivo) {
        // La flecha persigue el nuevo valor mientras las cargas se acercan o alejan.
        fuerzaInterpolada.x += (fuerza.total.x - fuerzaInterpolada.x) * .22;
        fuerzaInterpolada.y += (fuerza.total.y - fuerzaInterpolada.y) * .22;
      } else {
        fuerzaInterpolada = { x: fuerza.total.x, y: fuerza.total.y };
      }
      const fuerzaResultante = Math.hypot(fuerza.total.x, fuerza.total.y);
      const etiquetaFuerza = `F_R = ${num_es(fuerzaResultante, 4)} N`;
      dib_vect_fuerz(ctx, origen, fuerzaInterpolada, colorTema('--force-color', '#188038'), 1.05, .35, etiquetaFuerza);
    }
    dib_puntos_prueba(ctx);
    dib_carg_elem(ctx, cargas);
  }

  // ---------------------------------------------------------------------------
  // 6. Tablas y tarjetas de resultados
  // ---------------------------------------------------------------------------
  function dibujarResultados() {
    const mensaje = validarEstado();
    const avisoResultados = $('avisosResultados');

    // Si falta una carga o hay una coincidencia exacta, se informa sin romper el panel.
    if (mensaje) {
      mostrarAviso('avisosResultados', mensaje, 'error');
      $('tarjetasResultados').innerHTML = '';
      $('tablaFuerza').innerHTML = '<div class="empty-state">Corrige la configuración para calcular la fuerza.</div>';
      $('tituloFuerzaResultado').textContent = 'Fuerza neta no disponible';
      $('detalleFuerzaResultado').textContent = mensaje;
    } else {
      ocultarAviso('avisosResultados');
      const r = calcularFuerzaNeta();
      const mag = Math.hypot(r.total.x, r.total.y);
      const ang = Math.atan2(r.total.y, r.total.x) * 180 / Math.PI;
      $('tituloFuerzaResultado').textContent = `Fuerza neta sobre ${r.destino.nombre}`;
      $('detalleFuerzaResultado').textContent = `${r.destino.nombre} = ${r.destino.q >= 0 ? '+' : ''}${fmtCarga(r.destino.q)} ${unidadCarga} · (${fmtCoord(r.destino.x)}, ${fmtCoord(r.destino.y)}) ${unidadDist}`;

      // Las cuatro tarjetas resumen la fuerza resultante como en la referencia visual.
      $('tarjetasResultados').innerHTML = `
        <div class="metric-card force"><div class="metric-label">|F neta|</div><div class="metric-value">${num_es(mag, 4)} N</div></div>
        <div class="metric-card"><div class="metric-label">Fx</div><div class="metric-value">${num_es(r.total.x, 4)} N</div></div>
        <div class="metric-card"><div class="metric-label">Fy</div><div class="metric-value">${num_es(r.total.y, 4)} N</div></div>
        <div class="metric-card"><div class="metric-label">Dirección θ · desde +X</div><div class="metric-value">${num_es(ang, 3)}°</div></div>`;

      // Cada renglón muestra la fuerza de una fuente sobre la carga seleccionada.
      const filasFuerza = r.aportes.map(a => {
        const tipo = a.fuente.q * r.destino.q > 0 ? 'repulsión' : 'atracción';
        const theta = Math.atan2(a.fy, a.fx) * 180 / Math.PI;
        return [`${a.fuente.nombre} → ${r.destino.nombre}`, num_es(a.r, 5), num_es(a.magnitud, 5), tipo,
          num_es(a.fx, 5), num_es(a.fy, 5), `${num_es(theta, 2)}°`];
      });
      $('tablaFuerza').innerHTML = tablaHTML(
        ['Fuente', 'r (m)', '|F| (N)', 'Tipo', 'Fx (N)', 'Fy (N)', 'θ'],
        filasFuerza,
        ['Fuerza neta', '—', num_es(mag, 5), 'Σ vectorial', num_es(r.total.x, 5), num_es(r.total.y, 5), `${num_es(ang, 2)}°`]
      );
    }

    // Cada punto de prueba obtiene una tarjeta propia con magnitud, componentes,
    // dirección y desglose de las contribuciones individuales de todas las cargas.
    const campos = puntos.map(calcularCampoPunto);
    const invalido = campos.find(c => c.coincide);
    if (invalido) {
      mostrarAviso('avisosResultados', `${invalido.punto.nombre} coincide con ${invalido.coincide.nombre}: el campo en esa posición no está definido.`, 'error');
    }

    $('tablaCampo').innerHTML = campos.map(c => {
      const coordenadas = `(${fmtCoord(c.punto.x)}, ${fmtCoord(c.punto.y)}) ${unidadDist}`;
      if (c.coincide) {
        return `<article class="field-result-card">
          <div class="field-result-head"><h4>${c.punto.nombre}</h4><span>${coordenadas}</span></div>
          <div class="notice show error">Campo no definido: el punto coincide con ${c.coincide.nombre}.</div>
        </article>`;
      }

      const filas = c.aportes.map(a => [
        `${a.carga.nombre} · ${a.carga.q >= 0 ? '+' : ''}${fmtCarga(a.carga.q)} ${unidadCarga}`,
        num_es(a.r, 5), num_es(a.magnitud, 5), a.carga.q >= 0 ? 'se aleja' : 'se acerca',
        num_es(a.ex, 5), num_es(a.ey, 5)
      ]);
      return `<article class="field-result-card">
        <div class="field-result-head"><h4>${c.punto.nombre}</h4><span>${coordenadas}</span></div>
        <div class="field-result-metrics">
          <div class="metric-card field"><div class="metric-label">|E total|</div><div class="metric-value">${num_es(c.magnitud, 4)} N/C</div></div>
          <div class="metric-card"><div class="metric-label">Ex</div><div class="metric-value">${num_es(c.total.x, 4)} N/C</div></div>
          <div class="metric-card"><div class="metric-label">Ey</div><div class="metric-value">${num_es(c.total.y, 4)} N/C</div></div>
          <div class="metric-card"><div class="metric-label">Dirección θ · desde +X</div><div class="metric-value">${num_es(c.angulo, 3)}°</div></div>
        </div>
        <div class="table-wrap">${tablaHTML(
          ['Fuente', 'r (m)', '|E| (N/C)', 'El campo', 'Ex (N/C)', 'Ey (N/C)'],
          filas,
          ['E total', '—', num_es(c.magnitud, 5), 'Σ vectorial', num_es(c.total.x, 5), num_es(c.total.y, 5)]
        )}</div>
      </article>`;
    }).join('');
  }

  function tablaHTML(encabezados, filas, total) {
    let html = `<table><thead><tr>${encabezados.map(h => `<th>${h}</th>`).join('')}</tr></thead><tbody>`;
    filas.forEach(f => { html += `<tr>${f.map(v => `<td>${v}</td>`).join('')}</tr>`; });
    if (total) html += `<tr class="total-row" style="font-weight:750">${total.map(v => `<td>${v}</td>`).join('')}</tr>`;
    if (!filas.length) html += `<tr><td colspan="${encabezados.length}" class="empty-state">Sin datos.</td></tr>`;
    return html + '</tbody></table>';
  }

  // ---------------------------------------------------------------------------
  // 7. Interacción directa: drag de cargas, pan del lienzo y zoom con rueda
  // ---------------------------------------------------------------------------
  function obtenerPuntero(evento) {
    const rect = canvas.getBoundingClientRect();
    return { x: evento.clientX - rect.left, y: evento.clientY - rect.top };
  }

  function cargaEnPunto(p) {
    for (let i = cargas.length - 1; i >= 0; i--) {
      const s = mundo_a_pantalla(cargas[i]);
      if (Math.hypot(p.x - s.x, p.y - s.y) <= 18) return cargas[i];
    }
    return null;
  }

  /** Gestor de eventos para arrastrar cargas, desplazar el plano y ajustar zoom. */
  function man_inte_drag(event) {
    if (event.type === 'pointerdown') {
      const p = obtenerPuntero(event);
      const carga = cargaEnPunto(p);
      // Tocar/clicar una carga la convierte inmediatamente en el objetivo de la fuerza neta.
      if (carga) seleccionarCargaObjetivo(carga.id);
      gesto = carga
        ? { tipo: 'carga', id: carga.id, puntero: p, inicio: { x: carga.x, y: carga.y } }
        : { tipo: 'pan', puntero: p, offset: { x: vista.offsetX, y: vista.offsetY } };
      canvas.setPointerCapture?.(event.pointerId);
      canvas.style.cursor = carga ? 'grabbing' : 'grabbing';
      event.preventDefault();
    } else if (event.type === 'pointermove' && gesto) {
      const p = obtenerPuntero(event);
      if (gesto.tipo === 'pan') {
        vista.offsetX = gesto.offset.x + p.x - gesto.puntero.x;
        vista.offsetY = gesto.offset.y + p.y - gesto.puntero.y;
      } else {
        const nueva = pantalla_a_mundo(p);
        const carga = cargas.find(c => c.id === gesto.id);
        if (carga && val_pos_valida(cargas, nueva, carga.id)) {
          carga.x = nueva.x;
          if (modo === '2D') carga.y = nueva.y;
          actualizarCamposCargaEnPanel(carga);
          ocultarAviso('avisoCargas');
        } else if (carga) {
          mostrarAviso('avisoCargas', 'Dos cargas no pueden ocupar exactamente el mismo punto. Puedes acercarlas tanto como quieras.', 'error');
        }
      }
      dibujarPlano();
      dibujarResultados();
    } else if (event.type === 'pointerup' || event.type === 'pointercancel') {
      if (gesto?.tipo === 'carga') actualizarCamposCargaEnPanel(cargas.find(c => c.id === gesto.id));
      gesto = null;
      canvas.style.cursor = 'crosshair';
    } else if (event.type === 'wheel') {
      const p = obtenerPuntero(event);
      const mundoAntes = pantalla_a_mundo(p);
      const factor = event.deltaY < 0 ? 1.12 : 1 / 1.12;
      vista.zoom = Math.max(12, Math.min(500, vista.zoom * factor));
      // Mantiene fija la coordenada bajo el cursor mientras cambia la escala.
      vista.offsetX = p.x - anchoCanvas / 2 - mundoAntes.x * vista.zoom;
      if (modo === '2D') vista.offsetY = p.y - altoCanvas / 2 + mundoAntes.y * vista.zoom;
      dibujarPlano();
      $('zoomNivel').textContent = `${Math.round(vista.zoom)} px/m`;
      event.preventDefault();
    }
  }

  function actualizarCamposCargaEnPanel(carga) {
    if (!carga) return;
    const row = document.querySelector(`.charge-row[data-charge="${carga.id}"]`);
    if (!row) return;
    const campoX = row.querySelector('[data-prop="x"]');
    const campoY = row.querySelector('[data-prop="y"]');
    if (document.activeElement !== campoX) campoX.value = valorInput(carga.x / U_DIST[unidadDist]);
    if (modo === '2D' && document.activeElement !== campoY) campoY.value = valorInput(carga.y / U_DIST[unidadDist]);
    dibujarResultados();
  }

  // ---------------------------------------------------------------------------
  // 8. Eventos generales de controles y cambios de configuración
  // ---------------------------------------------------------------------------
  function cambiarModo(nuevoModo) {
    if (nuevoModo === modo) return;
    if (movimientoActivo) detenerMovimiento();
    modo = nuevoModo;
    if (modo === '1D') {
      // Al pasar a 1D, solo ajusta las cargas que quedan exactamente en la misma x.
      cargas.forEach((c, i) => {
        c.y = 0;
        while (cargas.slice(0, i).some(otra => otra.x === c.x)) c.x = siguientePosicionX(c.x);
      });
      puntos.forEach(p => p.y = 0);
    } else {
      // El modo 2D exige al menos tres cargas; crea una carga de prueba si veníamos de dos.
      while (cargas.length < 3) {
        const id = idSiguiente++;
        let x = 0, y = 1;
        while (!val_pos_valida(cargas, { x, y })) x = siguientePosicionX(x);
        cargas.push({ id, nombre: `q${id}`, q: 1e-6, x, y });
      }
      // Si todas siguen sobre X, desplaza la tercera para evidenciar la geometría 2D sin acercarla demasiado a otra carga.
      if (cargas.every(c => Math.abs(c.y) < 1e-12)) {
        let candidata = { x: cargas[2].x, y: 1 };
        while (!val_pos_valida(cargas, candidata, cargas[2].id)) candidata.x = siguientePosicionX(candidata.x);
        cargas[2].y = candidata.y;
      }
      if (puntos.every(p => Math.abs(p.y) < 1e-12)) puntos.forEach((p, i) => p.y = [1.2, 2, 1.5][i]);
    }
    $('modo1d').classList.toggle('active', modo === '1D');
    $('modo2d').classList.toggle('active', modo === '2D');
    $('textoModo').textContent = modo === '1D' ? 'Vista unidimensional · eje X' : 'Vista bidimensional · plano XY';
    $('leyenda').innerHTML = modo === '1D'
      ? '<div class="legend-item"><span class="legend-dot positive-dot"></span>Carga +</div><div class="legend-item"><span class="legend-dot negative-dot"></span>Carga −</div><div class="legend-item"><span class="legend-line"></span>Fuerza neta</div>'
      : '<div class="legend-item"><span class="legend-dot positive-dot"></span>Carga +</div><div class="legend-item"><span class="legend-dot negative-dot"></span>Carga −</div><div class="legend-item"><span class="legend-line"></span>Líneas E</div><div class="legend-item"><span class="legend-dot" style="background:#7e57c2"></span>Puntos de prueba</div>';
    construirListaCargas(); construirPuntos();
    dibujarPlano(); dibujarResultados();
  }

  function agregarCarga() {
    if (movimientoActivo) detenerMovimiento();
    const minimo = modo === '1D' ? 2 : 3;
    let x = 2 + (cargas.length - minimo) * .7;
    let y = modo === '1D' ? 0 : -1 - (cargas.length % 3) * .6;
    while (!val_pos_valida(cargas, { x, y })) x = siguientePosicionX(x);
    const id = idSiguiente++;
    cargas.push({ id, nombre: `q${id}`, q: 1e-6, x, y });
    objetivoId = id;
    construirListaCargas(); dibujarPlano(); dibujarResultados();
  }

  function eliminarCarga(id) {
    if (movimientoActivo) detenerMovimiento();
    const minimo = modo === '1D' ? 2 : 3;
    if (cargas.length <= minimo) {
      mostrarAviso('avisoCargas', `El modo ${modo} necesita conservar al menos ${minimo} cargas.`, 'error');
      return;
    }
    cargas = cargas.filter(c => c.id !== id);
    if (objetivoId === id) objetivoId = cargas[0].id;
    construirListaCargas(); dibujarPlano(); dibujarResultados();
    ocultarAviso('avisoCargas');
  }


  // ---------------------------------------------------------------------------
  // 8. Tema visual y control de las animaciones del campo y de los vectores
  // ---------------------------------------------------------------------------
  function actualizarBotonTema() {
    const boton = $('toggleTema');
    const oscuro = temaActual === 'dark';
    boton.textContent = oscuro ? '☀️' : '🌙';
    boton.setAttribute('aria-pressed', String(oscuro));
    boton.setAttribute('aria-label', oscuro ? 'Cambiar al tema claro' : 'Cambiar al tema oscuro');
    boton.title = oscuro ? 'Cambiar al tema claro' : 'Cambiar al tema oscuro';
    document.querySelector('meta[name="theme-color"]')?.setAttribute('content', oscuro ? '#0d1117' : '#f8f9fa');
  }

  function cambiarTema() {
    temaActual = temaActual === 'dark' ? 'light' : 'dark';
    document.documentElement.dataset.theme = temaActual;
    try { localStorage.setItem('laboratorio-tema', temaActual); } catch (_) {}
    actualizarBotonTema();
    dibujarPlano();
  }

  function actualizarBotonAnimacion() {
    const boton = $('toggleAnimacion');
    boton.textContent = animActivo ? 'Ⅱ Pausar animación' : '▶ Reanudar animación';
    boton.setAttribute('aria-pressed', String(animActivo));
  }

  function cicloAnimacion(marcaTiempo) {
    if (!animActivo) return;
    // Limita dt para evitar grandes saltos si la pestaña estuvo inactiva o el navegador se retrasó.
    const dt = ultimoTiempoFisica ? Math.min((marcaTiempo - ultimoTiempoFisica) / 1000, 0.04) : 0;
    ultimoTiempoFisica = marcaTiempo;
    animTiempo = marcaTiempo;

    // La carga objetivo se actualiza antes del render, por lo que su vector y campo siguen su nueva posición.
    if (movimientoActivo && dt > 0) actualizarMovimientoCargas(dt);
    dibujarPlano();
    rafAnimacion = requestAnimationFrame(cicloAnimacion);
  }

  function cambiarAnimacion() {
    animActivo = !animActivo;
    actualizarBotonAnimacion();
    if (animActivo) {
      ultimoTiempoFisica = 0;
      rafAnimacion = requestAnimationFrame(cicloAnimacion);
    } else {
      if (rafAnimacion !== null) cancelAnimationFrame(rafAnimacion);
      rafAnimacion = null;
      dibujarPlano();
    }
  }


  // Un único control Play/Pause inicia la dinámica según el modo 1D o 2D seleccionado.
  $('iniciarSimulacion').addEventListener('click', alternarMovimiento);

  $('toggleTema').addEventListener('click', cambiarTema);
  $('toggleAnimacion').addEventListener('click', cambiarAnimacion);
  $('masaObjetivo').addEventListener('input', e => {
    const masa = leerNumero(e.target);
    e.target.classList.toggle('invalid', !Number.isFinite(masa) || masa <= 0);
    if (movimientoActivo && (!Number.isFinite(masa) || masa <= 0)) detenerMovimiento('La masa debe ser mayor que cero.');
  });
  actualizarBotonTema();
  actualizarBotonAnimacion();
  actualizarBotonMovimiento();

  $('modo1d').addEventListener('click', () => cambiarModo('1D'));
  $('modo2d').addEventListener('click', () => cambiarModo('2D'));
  $('agregarCarga').addEventListener('click', agregarCarga);
  $('listaCargas').addEventListener('click', e => {
    const btn = e.target.closest('[data-remove]');
    if (btn) eliminarCarga(Number(btn.dataset.remove));
  });
  $('listaCargas').addEventListener('input', leerEntradasPanel);
  $('listaPuntos').addEventListener('input', leerEntradasPanel);
  $('unidadCarga').addEventListener('change', e => {
    unidadCarga = e.target.value;
    construirListaCargas(); dibujarResultados(); dibujarPlano();
  });
  $('unidadDist').addEventListener('change', e => {
    unidadDist = e.target.value;
    construirListaCargas(); construirPuntos(); dibujarResultados(); dibujarPlano();
  });

  $('zoomMas').addEventListener('click', () => {
    vista.zoom = Math.min(500, vista.zoom * 1.2); $('zoomNivel').textContent = `${Math.round(vista.zoom)} px/m`; dibujarPlano();
  });
  $('zoomMenos').addEventListener('click', () => {
    vista.zoom = Math.max(12, vista.zoom / 1.2); $('zoomNivel').textContent = `${Math.round(vista.zoom)} px/m`; dibujarPlano();
  });
  $('restablecerVista').addEventListener('click', () => {
    vista.zoom = 70; vista.offsetX = 0; vista.offsetY = 0;
    $('zoomNivel').textContent = '70 px/m'; dibujarPlano();
  });

  canvas.addEventListener('pointerdown', man_inte_drag);
  canvas.addEventListener('pointermove', man_inte_drag);
  canvas.addEventListener('pointerup', man_inte_drag);
  canvas.addEventListener('pointercancel', man_inte_drag);
  canvas.addEventListener('wheel', man_inte_drag, { passive: false });
  canvas.addEventListener('pointermove', e => {
    if (gesto) return;
    canvas.style.cursor = cargaEnPunto(obtenerPuntero(e)) ? 'grab' : 'crosshair';
  });
  window.addEventListener('resize', dibujarPlano);

  // ---------------------------------------------------------------------------
  // 9. Inicio de la aplicación
  // ---------------------------------------------------------------------------
  construirListaCargas();
  construirPuntos();
  dibujarPlano();
  dibujarResultados();
  if (animActivo) rafAnimacion = requestAnimationFrame(cicloAnimacion);
})();