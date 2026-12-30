# Erdős #612(ii) · Notas analíticas CXV y CXVI

**Ivaj · Resultados parciales.** Para $r\ge2$ y $1\le t\le r$ la cota de diámetro equivale a que **toda cadena finita de fondos y demandas tenga saldo no negativo**. Se permite volver a un vértice, repetir un fondo o usar un solo fondo. Sigue pendiente probar de manera uniforme las desigualdades necesarias para la clasificación analítica completa.

[CXV · Reflexión y transporte](notes/115-reflexion-y-transporte.md) · [CXVI · Cadenas y reparto interior](notes/116-cadenas-y-reparto-interior.md) · [Auditoría](AUDIT.md) · [Índice de la serie](../README.md)

## Qué se reduce

Fijados $r,t$, la cota pide constantes $C,N$ tales que, para todo grafo simple finito y conexo de orden $n\ge N$, sin $K_{2r+1}$ y de grado mínimo **exactamente** $t(3r-1)$, se tenga $\operatorname{diam}(G)\le n/(rt)+C$. Las notas parten de la reducción anterior a palabras cíclicas. La [clasificación de v30 asistida por ordenador](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es un resultado aparte. Esta entrega no emplea sus certificados.

* [CXV](src/AshClosureLaw.lean) caracteriza el pago simultáneo mediante cargas enteras entre $0$ y $2t-2$, límites individuales y fondos comunes. Cada fondo es una reserva más los costes de dos rutas mixtas de longitud libre. El [criterio previo de precios sin restricción de signo](src/AshClosure.lean) también admite $t>r$.
* [CXVI](src/OakString.lean) elimina los límites individuales del criterio. Para una cadena de $n+1$ fondos unidos por $n$ demandas se exige $\sum z_j\ge\sum b_j$. Otra formulación [equivalente](src/OakDivide.lean) exige la existencia de un reparto semientero por pareja interior válido para **todas** sus salidas.
* [El superávit interior](src/OakCredit.lean) es de al menos dos por demanda. Si $D$ suma $q-t$ en las uniones mixtas de la cadena, una cadena negativa debe satisfacer $n+D\le t-2$. El término $D$ puede ser negativo. La desigualdad sola no certifica pérdida ni acota la longitud.
* [El reparto explícito](src/OakExplicit.lean) conserva cada demanda. Falta descartar tres clases de fallo de sus cotas sobre los fondos. Las condiciones necesarias están desglosadas en la [auditoría](AUDIT.md).

## Ejemplo de igualdad

En la palabra de 122 capas de [CI](../notes-21-103/notes/101-tres-precios-en-doce.md) para $(r,t)=(12,10)$, dos rutas de 30 pasos cuestan $-1$ y $-9$ y terminan en la misma reserva de 10. El fondo vale cero. [Todo presupuesto factible](src/AshTwelve.lean) queda fijado en seis puntos de estas rutas. El ejemplo impone condiciones de igualdad y deja pendiente el control de las demás palabras por esta vía. La [prueba híbrida anterior de CVIII](../notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md) permanece separada.

## Reproducción

Desde la raíz de un clon de `research/612-ii-analytic-notes`, con Lean 4.37.1 y su biblioteca estándar, `leanchecker`, Python 3.10 o posterior y `sha256sum`, ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-115-116
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [verificador](verify.py) comprueba los hashes, reconstruye las dependencias en un directorio vacío y contrasta [salidas, firmas y axiomas](evidence/run.txt). Se reproducen 56 módulos, incluidas las comprobaciones adicionales, y 227 consultas de axiomas. Los controles aritméticos se pueden ejecutar por separado con `python3 verify.py --controls-only`. Se necesita el árbol de la rama para leer [las diez dependencias anteriores](checks/inherited.json). La [auditoría](AUDIT.md) explica cómo exportar cada entrega ejecutable.

**Asistencia de IA.** ChatGPT y Codex de OpenAI participaron en la investigación, formalización, programación, redacción y comprobación. Estos controles no acreditan revisión humana.
