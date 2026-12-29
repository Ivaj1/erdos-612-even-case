# Erdős #612(ii) · Notas analíticas CVIII y CIX

**Ivaj · Resultados parciales.** [CVIII](notes/108-precio-de-cinco-capas-y-fase-tres.md) da pruebas híbridas de la cota en tres pares concretos. [CIX](notes/109-reparto-optimo-en-dos-pasos.md) determina el reparto óptimo entre vecinos para todos los parámetros admisibles. Sigue pendiente una demostración puramente analítica de la clasificación completa.

[Auditoría y mapa de pruebas](AUDIT.md) · [Manifiesto](SHA256SUMS) · [Índice analítico](../README.md) · [Clasificación asistida por ordenador de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md)

## CVIII · Tres casos positivos

Para enteros fijos $r\ge2$ y $t\ge1$, sea $d=t(3r-1)$. La [cota eventual](../../../lean/Odd/Eventual.lean) pide constantes $C,N_0$, elegidas antes de cuantificar los grafos. Todo grafo simple finito conexo sin $K_{2r+1}$, con grado mínimo **exactamente** $d$ y $n\ge N_0$ vértices, debe tener diámetro a lo sumo $n/(rt)+C$.

Por la [reducción previa](../../../lean/Odd/ScalarWord.lean) y el [criterio de contactos](../../../lean/Odd/Contacts.lean), basta demostrar $\sum_i a_i\ge rtN$ en toda palabra admisible de período positivo $N$. [Pine.closed](src/PineClosed.lean) prueba en Lean la implicación desde reglas locales sobre un precio de dos anchuras y conjuntos de deudas. Las reglas se comprueban con aritmética entera externa para cada precio concreto.

| Parámetros | Resultado híbrido | Última etapa con deuda positiva |
|---|---|---|
| $(12,10)$ | Cota válida. La fase $U_3$ de [CI](../notes-21-103/notes/101-tres-precios-en-doce.md) sirve para todos los tramos `hand`. Existe igualdad en una palabra de 122 capas. | Segunda |
| $(16,9)$ | Cota válida para cualquier período. | Segunda |
| $(30,9)$ | Cota válida. La tercera etapa contiene 47 registros de importe uno. Ninguno genera una cuarta deuda positiva. | Tercera |

La profundidad limita la propagación de deuda de estos precios. Las longitudes de los ciclos siguen siendo arbitrarias. Los dos casos de multiplicador nueve no dan una conclusión sobre los rangos intermedios. El cálculo genera los precios desde $r,t$ y prescinde del inventario de certificados de v30. El [enlace en Lean](checks/AuditBridge.lean) mantiene explícitas las hipótesis verificadas externamente.

## CIX · Cuánto se puede compensar con los vecinos

Para cada palabra con contactos completos, sean $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $v_i=a_i-r u_i$. Una posición de saldo positivo solicita ayuda y una de saldo negativo dispone de $[-v_i]_+$ unidades. Si solo se permiten transferencias a las dos posiciones vecinas y se usa cada unidad como máximo una vez, la demanda mínima que queda sin cubrir es

$$
\sum_i E_i=\sum_i [v_i-[-v_{i-1}]_+-[-v_{i+1}]_+]_+ .
$$

El [reparto entero de dos pasos](src/SpruceHalt.lean) alcanza simultáneamente el máximo posible en cada posición. El [balance del ciclo](src/SpruceCycle.lean) da, con $S_i$ la reserva que queda libre,

$$
(3r-1)\Big(rtN-\sum_i a_i\Big)=\sum_i E_i-\sum_i S_i .
$$

Para deducir la cota aún hace falta comparar ambas sumas. La generalización a saldos modificados necesita las condiciones de CIX, §1. La suficiencia del criterio de potencial requiere también la condición de §5. El precio de CVIII en treinta incumple la condición de parejas de CIX.

## Reproducción

Desde la raíz de un clon de `research/612-ii-analytic-notes` en Linux, con Lean 4.37.1 y `leanchecker` en el `PATH`, Python 3.10 o posterior, GNU `sha256sum` y un compilador C++17 con soporte para `-fsanitize=undefined`, ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-108-109
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [verificador](verify.py) usa un directorio temporal vacío, compila las dependencias de las dos notas a partir de este clon y coteja firmas, axiomas y resultados. El control de CVIII incluye el [programa original](checks/controls115.py) y una [enumeración completa independiente](checks/direct.cpp) que lee solo el precio final. El de CIX incluye [programación dinámica](checks/controls116.py) y un [control por flujo máximo](checks/verify_flow.py). Se puede repetir únicamente la parte numérica con `python3 verify.py --controls-only`. La [auditoría](AUDIT.md) detalla las dos enumeraciones, las dependencias y la exportación individual.

**Asistencia de IA.** ChatGPT y Codex de OpenAI participaron en la investigación, la exposición, la programación, las pruebas Lean y las comprobaciones de esta edición.
