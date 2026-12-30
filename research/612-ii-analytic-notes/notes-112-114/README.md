# Erdős #612(ii) · Notas analíticas CXII–CXIV

**Ivaj · Resultados parciales.** Se obtienen cinco familias de contraejemplos y se mide hasta qué distancia puede ser necesario transportar las reservas en el multiplicador nueve. La [clasificación asistida por ordenador de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es independiente de estas pruebas. La clasificación completa por medios puramente analíticos sigue abierta.

[CXII · Radio de transporte](notes/112-radio-de-transporte.md) · [CXIII · Dos mitades](notes/113-dos-mitades.md) · [CXIV · Alternancia cerrada](notes/114-alternancia-cerrada.md) · [Auditoría](AUDIT.md) · [Manifiesto](SHA256SUMS) · [Índice de la rama](../README.md)

## Cinco familias negativas

Para enteros fijos $r\ge2$ y $t\ge1$, sea $d=(3r-1)t$. La [cota eventual](../../../lean/Odd/Eventual.lean) pide constantes $C,N_0$ independientes del grafo tales que todo grafo simple finito conexo, sin $K_{2r+1}$, de grado mínimo **exactamente** $d$ y orden $n\ge N_0$ tenga diámetro a lo sumo $n/(rt)+C$.

La cota falla en cada fila de la tabla. [CXIII](notes/113-dos-mitades.md) da una palabra admisible de longitud $N=6r-5$ con $\sum a_i=rtN-1$. [Elm.family y Elm.negative](src/ElmAll.lean) prueban el resultado en palabras. La consecuencia para grafos emplea la reducción publicada en [ScalarWord](../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../lean/Odd/Contacts.lean).

| $r$ | Todo entero $t$ desde | Longitud $N$ | Pares por debajo de 58 |
|---:|---:|---:|---:|
| 5 | 22 | 25 | 36 |
| 6 | 30 | 31 | 28 |
| 7 | 36 | 37 | 22 |
| 8 | 46 | 43 | 12 |
| 9 | 54 | 49 | 4 |

Los 102 pares se cuentan respecto del umbral uniforme de [LXXXI](../notes-21-103/notes/081-multiplicadores-58.md). Entre ellos, $t=30,45$ en ambos rangos $r=5,6$ ya se deducían de [XCV](../notes-21-103/notes/095-centros-y-enlaces.md) por escala. Los umbrales de la tabla son suficientes. Para todo $r\ge5$, la [propagación en saltos de $4r-2$](src/ElmShift.lean) requiere una construcción de tipo `Elm.Seed`. No implica monotonía del signo en $t$.

## Transporte e identidad de seis capas

* **CXII.** Si $1\le t\le\min(r,21)$, la ausencia de palabras deficitarias equivale al pago en todos los intervalos con radio $R=9\lceil r/512\rceil\cdot402653184000$. La [versión de semirrecta](src/AlderEquiv.lean) deja dos posiciones antes del intervalo ensanchado. La [versión periódica](checks/AuditWindows.lean) permite cualquier origen y cuenta multiplicidades. Queda por probar el pago en las regiones positivas pendientes. El radio acota distancias de transporte, sin limitar la longitud de los intervalos.
* **CXIV.** Para $t=9$, $k\ge1$ y $r\ge2035k+23$, una vuelta estrictamente alternante de $30k+6$ capas requiere radio mayor que $6k$ con los saldos originales. Tiene superávit de anchura. [La obstrucción con correcciones](src/SprigPrice.lean) impone una oscilación mínima al precio. Junto con el signo positivo para $r\ge2000$ de [C](../notes-21-103/notes/100-nueve-desde-2000.md) y CXII se deduce en papel que el radio universal mínimo para nueve crece como $\Theta(r)$.
* **Cierre condicional.** La [identidad con peso total seis](src/SprigRibbon.lean) utiliza siete posiciones, con peso medio en los extremos. Vale sin alternancia. El argumento de suma exige que un mismo precio satisfaga todas las desigualdades del recorrido. La existencia de ese precio sigue pendiente.

## Reproducción

Usar un clon de la rama `research/612-ii-analytic-notes`, Python 3.10 o posterior, Lean 4.37.1 con su biblioteca estándar y `leanchecker`, y GNU `sha256sum`. Desde la raíz del clon ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-112-114
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [verificador](verify.py) reúne las dependencias de esta rama y recompila en un directorio temporal vacío. Comprueba 57 módulos, 139 consultas de axiomas y los controles originales y adicionales. Para usar solo los controles numéricos ejecutar `python3 verify.py --controls-only`. La [auditoría](AUDIT.md) explica cómo reproducir cada nota por separado, qué se ha formalizado y qué se ha comprobado por otros medios.

**Asistencia de IA.** ChatGPT y Codex de OpenAI participaron en la investigación, la formalización, la programación, la exposición y las comprobaciones de esta edición.
