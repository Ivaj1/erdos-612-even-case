# Erdős #612(ii) · Notas analíticas CVI y CVII

**Ivaj · Resultados parciales.** [CVI](notes/106-reparto-local-y-diez-desde-130.md) construye una palabra deficitaria para $t=10$ en todo rango $r\ge130$. [CVII](notes/107-precio-unico-y-deuda-acotada.md) reduce la ausencia de déficit a la existencia de una función de dos anchuras que satisface una regla de propagación. La [clasificación de v30 con certificados](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) se mantiene separada. Sigue pendiente una demostración puramente analítica de toda la clasificación.

[Auditoría y mapa de pruebas](AUDIT.md) · [Manifiesto](SHA256SUMS) · [CIV y CV](../notes-104-105/README.md) · [Rangos anteriores](../notes-21-103/README.md) · [Índice general](../README.md)

## Enunciado

Para enteros fijos $r\ge2$ y $t\ge1$, sea $d=t(3r-1)$. La [cota eventual](../../../lean/Odd/Eventual.lean) pide que existan constantes $C,N_0$, elegidas antes del grafo, tales que todo grafo simple finito, conexo, sin $K_{2r+1}$ y con grado mínimo **exactamente** $d$ tenga diámetro a lo sumo $n/(rt)+C$ cuando su número de vértices $n$ sea al menos $N_0$.

Las pruebas nuevas parten de la [reducción a palabras](../../../lean/Odd/ScalarWord.lean) y los [contactos](../../../lean/Odd/Contacts.lean). La cota falla si y solo si existe una palabra periódica de longitud $N>0$ con contactos completos y déficit $\Delta=rtN-\sum_i a_i>0$. Las anchuras $a_i$ son enteras entre 1 y $2d$. Los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d$ son positivos y los conteos $k_i=\lceil a_i/u_i\rceil$ son a lo sumo $2r$. En cada centro la suma de los dos cobros $[a_j-(2r-k_i)u_j]_+$ para $j=i-1,i+1$ debe caber en $k_i u_i-a_i$, contando ambos vecinos con multiplicidad.

## Qué se consigue

| Resultado | Hipótesis | Alcance |
|---|---|---|
| [CVI, §§6–8](notes/106-reparto-local-y-diez-desde-130.md) · [Fir.ten](src/FirTen.lean) | $t=10,\ r\ge130$ | Una sola fórmula con doce tipos de paso da contactos completos y déficit estricto. Frente a [LXV](../notes-21-103/notes/065-diez-240.md), que empezaba en 240, cubre 110 valores adicionales, de 130 a 239 inclusive. |
| [CVI, §§1–5](notes/106-reparto-local-y-diez-desde-130.md) · [Cedar.sharing](src/CedarJoin.lean) | $d<4r^2$ | La ausencia de déficit equivale a dos reglas de reparto local entre capas altas y bajas. |
| [CVII, §§1–5](notes/107-precio-unico-y-deuda-acotada.md) · [Juniper.onePrice](src/JuniperClose.lean) | $d<4r^2$ | La ausencia de déficit equivale a la existencia de un precio entero suave $W(a,x)$ con propagación válida y deuda positiva de altura a lo sumo $\lceil 3t/2\rceil$. |

En $t=9,\ r\ge16$ la altura es **14**. En $(r,t)=(12,10)$ es **15**. En ambos casos se obtiene también la equivalencia con la [desigualdad de intervalos disjuntos de CV](../notes-104-105/notes/105-intervalos-disjuntos-y-niveles.md). La altura limita la deuda transportada. La prueba admite períodos de cualquier longitud positiva.

CVII no exhibe precios que funcionen uniformemente en las familias positivas sin suponer el signo. Los fallos de la regla de deuda cero en $t=9$ para $r=16$ y $r\ge22$, y en $(12,10)$, descartan esa regla restringida. La construcción de CVI deja fuera $17\le r\le129$ para diez y no implica monotonía al variar $t$.

## Reproducción

Desde la raíz de un clon de la rama `research/612-ii-analytic-notes`, con Lean 4.37.1 y `leanchecker` en el `PATH`, la biblioteca estándar de Lean y Python 3.10 o posterior, ejecutar en Linux con las aserciones activadas

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-106-107
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
python3 -I -B checks/verify_heights.py | diff -u evidence/heights.txt -
~~~

El [verificador](verify.py) recupera del mismo clon las [59 dependencias anteriores](checks/inherited.json) por ruta y hash, crea un directorio vacío y compila únicamente lo necesario para estas dos notas y sus auditorías. Comprueba firmas, axiomas y cuatro salidas de Python. La opción `--replay` ejecuta `leanchecker` sobre los 100 módulos. El último control de alturas se ejecuta por separado. La [auditoría](AUDIT.md) explica cómo extraer cada nota con sus fuentes y guion originales.

**Asistencia de IA.** Se utilizaron ChatGPT y Codex de OpenAI en la investigación matemática, la redacción, la formalización en Lean, la programación y los controles de esta edición.
