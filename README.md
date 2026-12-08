# Simulador de Cargas Eléctricas y Campo Eléctrico

**Materia:** Física y Electromagnetismo — Proyecto Final  
**Integrante:** Alan David Pérez Germán  
**Grupo:** 2CV2  

## Descripción
Aplicación web interactiva para simular sistemas de cargas puntuales en 1D y 2D aplicando la Ley de Coulomb ($k = 8.99 \times 10^9\ \text{N}\cdot\text{m}^2/\text{C}^2$), el principio de superposición, el cálculo de campo eléctrico en puntos del espacio y la simulación dinámica de movimiento bajo la segunda ley de Newton ($\vec{a} = \vec{F}/m$).

Permite editar cargas en C, mC, μC, nC o pC, mover cargas y puntos directamente en el plano con el mouse (*drag & drop*), visualizar las fuerzas individuales y la fuerza neta vectorial sobre la carga seleccionada, y activar la simulación del movimiento en tiempo real.

## Lenguaje y librerías
- HTML5 (Canvas 2D API nativa del navegador)
- CSS3
- JavaScript puro (sin librerías ni frameworks externos)

## Instrucciones de instalación y ejecución
No requiere instalar dependencias ni levantar un servidor local:
1. Descarga o clona este repositorio.
2. Abre la carpeta del proyecto.
3. Haz doble clic en `index.html` para abrirlo en cualquier navegador web (Chrome, Edge, Firefox).

## Ejemplo de uso
1. Selecciona la dimensión del modelo (`1D · Eje X` o `2D · Plano XY`) en el menú del panel lateral.
2. En la sección **Cargas puntuales**, haz clic sobre cualquier carga del lienzo para ver sus fuerzas individuales y la fuerza neta resultante ejercida sobre ella.
3. En la sección **Puntos de prueba**, revisa o edita las coordenadas de $P_1$, $P_2$ y $P_3$ para ver la magnitud y dirección del campo eléctrico total en cada posición.
4. Ajusta la masa en kg y presiona el botón ▶ para iniciar la animación del movimiento de la carga seleccionada.