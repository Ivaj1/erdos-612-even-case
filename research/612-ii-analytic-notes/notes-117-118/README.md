# Erdős #612(ii) · Notas analíticas CXVII y CXVIII

**Ivaj · Resultados parciales.** Para $t=9$ y $r\ge16$ se obtiene una cota de superávit que depende de cuántas ventanas de cuatro capas carecen de marca. En $(r,t)=(12,10)$ se prueba una condición suficiente distinta.

[CXVII · Transporte entre marcas](notes/117-transporte-entre-marcas.md) · [CXVIII · Densidad de ventanas](notes/118-densidad-de-ventanas.md) · [Auditoría y precisión sobre CI](AUDIT.md) · [Serie completa](../README.md)

## Qué se demuestra

Sea $a$ una [palabra admisible](src/IvyOriginal.lean) de periodo $N>0$. Una posición es marca cuando $a_i\le D$. Se prueban condiciones sobre **todas las ventanas consecutivas** de la longitud indicada. Pueden solaparse y cruzar el final del periodo. El periodo puede tener menos de cuatro posiciones y no tiene que ser mínimo.

| Parámetros | Umbral de marca $D$ | Basta al menos una marca cada | Conclusión |
|---|---:|---:|---|
| $t=2s+1,\ s\ge1,\ r\ge s+1$ | $r-1$ | 3 capas | $\sum a_i\ge rtN$ |
| $t=2s,\ s\ge1,\ r\ge2,\ 2r\ge3s-1$ | $s$ | 3 capas | $\sum a_i\ge rtN$ |
| $t=9,\ r\ge16$ | $r-6$ | 4 capas | $\sum a_i\ge9rN+\lceil N/360\rceil$ |
| $(r,t)=(12,10)$ | $5$ | 4 capas | $\sum a_i\ge120N$ |

Las [dos primeras filas](src/IvyGlobal.lean) y las [dos condiciones de cuatro capas](src/IvyFinal.lean) proceden de CXVII. La ganancia estricta de la tercera fila se deduce de [CXVIII](src/CanopyDensity.lean). Para $t=9,\ r\ge16$ definimos **el superávit con signo** $E=\sum_{i=0}^{N-1}a_i-9rN$. Sea $W$ el número de inicios $0\le i<N$ para los que las cuatro anchuras $a_i,\ldots,a_{i+3}$ son todas al menos $r-5$. Se cumple, incluso sin marcas,

$$
N\le360E+7200W.
$$

En consecuencia, $7200W\le N$ garantiza $E\ge0$. Un déficit $b=-E>0$ exigiría $7200W\ge N+360b$. El recíproco no se deduce. El [control de signo y conteo](checks/AuditDensity.lean) incluye un ejemplo de once capas con una cuenta local negativa y superávit total positivo.

## Relación con el problema

Para $r,t$ fijos se buscan constantes $C,N_0$ tales que todo grafo simple finito y conexo de orden $n\ge N_0$, sin $K_{2r+1}$ y de grado mínimo **exactamente** $t(3r-1)$, satisfaga $\operatorname{diam}(G)\le n/(rt)+C$. Por la [reducción anterior](../../../lean/Odd/ScalarWord.lean), el fallo equivale a la existencia de una palabra admisible con $\sum a_i<rtN$. Las dos notas parten de las palabras. Queda por controlar el signo fuera de las condiciones suficientes mediante argumentos analíticos. La [clasificación asistida por ordenador de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) se mantiene separada. Aquí no se usan sus certificados. Véanse los [antecedentes del proyecto](../../../PART-II-V29.md).

## Reproducción

Desde la raíz de un clon de `research/612-ii-analytic-notes`, con Lean 4.37.1 y su biblioteca estándar, `leanchecker`, Python 3.10 o posterior y `sha256sum`, ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-117-118
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [verificador](verify.py) lee [49 dependencias anteriores](checks/inherited.json) del clon, compila desde cero en un directorio temporal y compara [95 módulos, 153 consultas de axiomas y los controles](evidence/run.txt). Se pueden ejecutar solo los cálculos con `python3 verify.py --controls-only`. Las notas explican cómo exportar cada paquete ejecutable por separado. La [auditoría](AUDIT.md) distingue los teoremas Lean, los argumentos escritos y las comprobaciones finitas.

**Asistencia de IA.** ChatGPT y Codex de OpenAI participaron en la investigación, formalización, programación, redacción y comprobación. No se acredita una revisión humana.
