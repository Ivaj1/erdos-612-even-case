# Auditoría de CVIII y CIX

**Ivaj · Alcance.** Esta edición, preparada con asistencia de IA, incluye los manuscritos, los módulos nuevos y dos comprobaciones adicionales por vías distintas de los controles originales. Los límites de la formalización difieren entre las dos notas.

| Afirmación | Parte probada en Lean | Parte exterior al núcleo |
|---|---|---|
| [CVIII](notes/108-precio-de-cinco-capas-y-fase-tres.md), tres signos positivos | Deducción para todos los períodos bajo las hipótesis locales | Generación de las tres funciones concretas y verificación de dichas hipótesis |
| CVIII, fase en doce | Paso desde `Rule` y `aligned` hasta la desigualdad para todo `hand` | Comprobación del máximo y de los precios en los 14 puntos de frontera |
| [CIX](notes/109-reparto-optimo-en-dos-pasos.md), reparto | Construcción entera simultánea, capacidades, balance y dualidad con pesos enteros | Comparación con repartos fraccionarios y extensión de la dualidad a pesos reales por desigualdades escritas |
| CIX, criterio de potencial | Suficiencia bajo `Target` para todas las palabras admisibles | El contraste con un precio concreto de CVIII se calcula por separado |

La [reducción a grafos](../../../lean/Odd/ScalarWord.lean) es anterior. Para $r\ge2$, $t\ge1$ y $d=t(3r-1)$, [Eventual](../../../lean/Odd/Eventual.lean) fija las constantes antes de cuantificar los grafos conexos sin $K_{2r+1}$ con grado mínimo igual a $d$. El coeficiente $(3r-1)/(rd)$ es $1/(rt)$. El fallo produce una palabra de período positivo y anchuras acotadas por $2d$ mediante `width_iff`. La implicación de vuelta `Word.refute` admite cualquier período positivo. Los [contactos](../../../lean/Odd/Contacts.lean) se leen en [Large.Counter](../notes-21-103/src/L/LargeCounter.lean) usando excesos positivos, techos enteros y partes positivas para las restas truncadas. Se cuentan los dos vecinos con multiplicidad. Esta identificación es una comparación de enunciados. El proyecto de grafos y los certificados de clasificación de v30 no se compilan ni se consultan para determinar estos signos.

## CVIII · Qué debe demostrar el cálculo

[Pine.Rule](src/PineBill.lean) pide un precio acotado en el cuadrado de anchuras, una cota de las deudas, el pago de cada baja, todas las emisiones iniciales y el pago y la transmisión desde cada registro. El precio puede prolongarse por cero fuera del cuadrado. Una deuda se domina manteniendo **la misma alta, incluido su exceso**, y la misma anchura siguiente, con presupuesto y deuda al menos iguales. En [coverLow](src/PineBill.lean) el máximo que admite el contacto de la palabra se toma después de considerar el presupuesto real. La baja compartida financia juntas las dos demandas. [transfer y totalCost](src/PineClosed.lean) suman el precio efectivo y `closed` excluye un período deficitario a partir de `Rule`. La prueba usa los cobros directamente y no exige $d<4r^2$.

[Formula115.cpp](checks/Formula115.cpp) genera los precios desde $r,t$. Las minimizaciones de longitud a lo sumo $2d$ y las dos correcciones producen candidatos. La suficiencia depende solo de los valores finales, sin hipótesis de convergencia, optimalidad del generador ni validez de los precios intermedios. El [control original](checks/controls115.py) comprueba las diferencias unitarias, las obligaciones de pago y conjuntos dominantes. El uso de la alternativa de contacto libre y del caso $2r$ se describe en [PineFace](src/PineFace.lean). Las omisiones por monotonía y por cota de ganancia se apoyan en [PineFilter](src/PineFilter.lean). Los bucles que las implementan son externos.

### Enumeración completa desde el precio final

[direct.cpp](checks/direct.cpp) no llama al generador ni importa los controles de las notas. Comparte con ellos la definición matemática y el precio final, que recibe como cuadrado de enteros. En la segunda ejecución se genera dicho cuadrado con detección de comportamiento indefinido activada y se coteja su SHA-256 con el del primer cálculo.

1. Se recorre el cubo completo de anchuras $(a,x,b)\in[1,2d]^3$. Para $p=a+x+b-d$, la condición $x\le rp$ identifica las bajas y $rp<x\le2rp$ las altas. Ambas implican $p>0$. Se prueba cada baja y se guardan todas las altas por sus dos primeras anchuras.
2. Para cada terna alta $(x,y,b)$ se prueban **todas** las anchuras exteriores izquierdas. Si la capa de anchura $x$ es baja y la deuda positiva, se calculan los dos cobros directamente. Cuando el conteo de $y$ es $2r$, se exige que el presupuesto residual cubra $b$. Un registro se identifica por cinco enteros, pues anchura y exceso determinan el conteo. Solo se eliminan duplicados exactos.
3. Para cada registro se prueban todas las anchuras siguientes. Se comprueban el consentimiento de la alta anterior, la holgura de la baja y el pago. Se prueban todas las continuaciones altas guardadas para ese corte, restando de la baja también el cobro anterior. Se conserva toda nueva deuda positiva factible. No hay cortes por la primera deuda no positiva, por la ganancia máxima ni por saturación del presupuesto.
4. La tercera etapa se comprueba en treinta de dos maneras. Se recorre explícitamente cada posible continuación y se verifica también [brake](src/PineBrake.lean) sobre las 71.120 bajas compatibles. Ambas pruebas son externas. Lean justifica que la desigualdad suficiente y la monotonía impiden una nueva transmisión. El precio satisface los cuatro valores requeridos por [Pine.carry](src/PineTrace.lean), que sitúa el registro de anchura 358, exceso 8, siguiente 423, presupuesto 2 y deuda 1 en la tercera familia.
5. El verificador acepta solo los tres parámetros indicados. El mayor $2d$ es 1.602. Los excesos calculados en el cubo son a lo sumo $5d\le4005$ y los conteos de las capas usadas a lo sumo 60. Los precios se acotan antes de operar. Se usan enteros de al menos 32 bits para esas operaciones y contadores de 64 bits para los recorridos. Un fallo de aserción, compilación, proceso o comparación de salida invalida la ejecución.

| $(r,t)$ | $D_1$ reducido | $D_1$ completo | $D_2$ completo | $D_3$ completo | $D_4$ completo |
|---|---:|---:|---:|---:|---:|
| $(12,10)$ | 74.812 | 102.314 | 1.458 | 0 | 0 |
| $(16,9)$ | 85.829 | 116.059 | 1.259 | 0 | 0 |
| $(30,9)$ | 306.113 | 417.027 | 6.581 | 47 | 0 |

Los [recuentos originales](evidence/examples115.txt) se refieren a conjuntos dominantes. La [enumeración completa](evidence/direct.txt) conserva también emisiones dominadas. Los recuentos de las etapas segunda y tercera coinciden en ambos procedimientos. En las tres instancias se verificó el mismo máximo de ganancia alta, respectivamente 6, 6 y 7. Como controles negativos se probó que una tabla truncada falla la lectura y que un cuadrado nulo en doce falla el pago de una baja.

### El paso a períodos y tramos arbitrarios

[AuditBridge.lean](checks/AuditBridge.lean) explicita la composición. En doce y dieciséis, `assemble` forma `Rule` con la unión de dos familias y el vacío de la tercera. Para los conjuntos exactos las inclusiones valen por igualdad. En treinta `atThirty` usa las tres familias y [Pine.three](src/PineBrake.lean). En los tres casos se aplica después [Birch.pack](../notes-104-105/src/BirchPack.lean) bajo $r\ge3,t\le r+2$. El corolario de dos etapas `Pine.nine` por sí solo no se aplica al precio de treinta.

En doce, para $160\le x\le173$, se inspeccionan los registros de alta de anchura $346-x$, conteo a lo sumo 19 y siguiente anchura 5. El cobro contra $(5,1,5)$ es cero. Se incluye el valor cero, realizable con una capa de conteo uno. El máximo es 1 en 162 y 164 y 0 en los otros doce puntos. Se comprueba directamente

$$
W(346-x,5)+B_x+115=55+\left\lfloor\frac{5(x-5)+3}{14}\right\rfloor-57 .
$$

Así se justifica la hipótesis `aligned` para la unión completa. [Pine.pin y phaseThree](src/PineDoor.lean) aplican la cota a la ruta y a la ruta invertida de [CI](../notes-21-103/notes/101-tres-precios-en-doce.md), con los mismos extremos permitidos y el coste desplazado en 115. La fase es la misma para todas las longitudes. El período de 122 capas muestra igualdad y no interviene como hipótesis de la cota universal.

## CIX · Hipótesis y optimalidad

Para toda palabra admisible de período $n>0$, [Briar.setUp](../notes-104-105/src/BriarPressure.lean) obtiene `Field` a partir de los contactos completos, periodicidad, positividad y sumas de ternas. No requiere una cota cuadrática del grado. [Spruce.origin](src/SpruceLaw.lean) da `Law` para $v_i=a_i-ru_i$. Para otros saldos enteros se mantiene la palabra admisible y se exige el mismo período, $v_i>0\Rightarrow a_i>ru_i$ y $u_{i+1}v_i+u_iv_{i+1}\le0$.

* [relay y room](src/SprucePush.lean) controlan la petición que llega desde la primera alta. Dos peticiones positivas permiten usar [Briar.five](../notes-104-105/src/BriarSix.lean). Una tercera consecutiva obligaría a $f<p$ y a $q-p+f-h+s>g$ en la notación de CIX. [Briar.reserve](../notes-104-105/src/BriarBank.lean) da $q+s+1\le h+g$ y, por tanto, $q-p+f-h+s\le g-2$. Esto justifica [halt, fixed y spare](src/SpruceHalt.lean).
* `allocation` en [AuditBridge](checks/AuditBridge.lean) deduce directamente de los datos de la palabra y de `Law` que las dos peticiones son no negativas, suman $A_i$ y respetan la capacidad compartida. Los índices desplazados recorren todo el ciclo por periodicidad. La capacidad se aplica incluso si dos incidencias caen en la misma posición. Todo competidor real factible satisface $L_i+R_i\le\min(B_i,D_{i-1}+D_{i+1})$. Esta cota escrita y el reparto entero que la alcanza dan la optimalidad fraccionaria.
* [Spruce.dual y optimal](src/SpruceDual.lean) dan la cota para pesos enteros y el selector binario óptimo. Para pesos reales entre cero y uno se multiplica cada petición por el peso de su destino. La suma en cada fuente queda acotada por su capacidad multiplicada por el mayor de los dos pesos vecinos. El selector binario sigue alcanzando la cota. Este último paso se argumenta en papel.
* [Spruce.exact](src/SpruceCycle.lean) y `original` en el enlace adicional identifican el déficit escalado con la demanda sin cubrir menos la reserva sobrante. [Spruce.necessary](src/SpruceExample.lean) muestra que borrar la primera petición en la fórmula de dos pasos puede provocar un gasto doble para nueve desde 16. La afirmación concierne a esa simplificación concreta.
* Para [Spruce.rule](src/SprucePrice.lean) hace falta un único potencial y una escala positiva que cumplan las condiciones pertinentes para todas las palabras. En treinta, la ganancia de CVIII multiplicada por 89 produce los saldos de CIX, §5. El ejemplo cerrado con dos copias de 801 da $1246>0$ en la primera desigualdad de pareja. El fallo de esta hipótesis no afecta al método de CVIII.

El [control original](checks/controls116.py) calcula el dual por programación dinámica. [verify_flow.py](checks/verify_flow.py) contrasta el lado primal con una red de flujo máximo. Cada posición que aporta fondos tiene una sola arista de entrada con su capacidad, incluso en períodos uno y dos. Se comprueban las 106.182 palabras admisibles de longitudes 1 a 5 en $(2,1)$, los siete ciclos de CI, seis ejemplos de la familia de nueve y saldos modificados que satisfacen `Law`. De CI se reutilizan solo los datos de los bloques, reconstruyendo las anchuras por la recurrencia de excesos. El contraste de treinta lee el precio generado y calcula el potencial en la palabra cerrada. [Resultados del flujo](evidence/flow.txt) · [Resultados originales](evidence/examples116.txt).

## Construcción y reproducción

Con Lean 4.37.1 y `Std` se compilaron 98 módulos de prueba distintos más tres de auditoría en un directorio vacío. Se reutilizan por [ruta y hash](checks/inherited.json) 81 módulos idénticos a los de [5650eaf](https://github.com/Ivaj1/erdos-612-even-case/commit/5650eaf353f3635a9f2f64f86e5a232725211d65), uno de XI, 26 de XXI–CIII, 32 de CIV–CV y 22 de CVI–CVII. Las pruebas finitas de frontera en CI forman parte de esas dependencias. Las únicas fuentes añadidas al conjunto de demostraciones son nueve módulos `Pine` y ocho `Spruce`.

| Comprobación | Módulos de prueba usados | Firmas | Sin axiomas | Solo `propext` | `propext`, `Classical.choice` y `Quot.sound` |
|---|---:|---:|---:|---:|---:|
| [Audit115](evidence/audit115.txt) | 90 | 14 | 1 | 1 | 40 |
| [Audit116](evidence/audit116.txt) | 20 | 12 | 0 | 1 | 42 |
| [AuditBridge](evidence/bridge.txt) | Ambas cadenas | 0 | 1 | 0 | 5 |

Las 85 consultas originales cubren los 74 teoremas públicos nuevos. Los tres lemas internos de `PineTrace` se usan en `carry` y se reproducen con el módulo. Las seis consultas adicionales dan 91 en total. Se comprobó la ausencia de admisiones, `native_decide` y declaraciones axiomáticas añadidas en las fuentes. Se conservan los [nueve avisos de argumentos de simplificación sin usar](evidence/PineTrace.txt) para no alterar los originales. [Registro conjunto](evidence/run.txt) · [101 módulos reproducidos con leanchecker](evidence/replay.txt).

Para repetir la auditoría conjunta, seguir las [instrucciones](README.md). Los dos conjuntos de ejecución originales pueden exportarse aparte a carpetas nuevas. Desde este directorio, con `sh` y `diff`, ejecutar

~~~sh
set -e
python3 verify.py --export 108 nota-108
(cd nota-108 && sha256sum --quiet -c SHA256SUMS && sh reproduce115.sh)
python3 verify.py --export 109 nota-109
(cd nota-109 && sha256sum --quiet -c SHA256SUMS && sh reproduce116.sh)
~~~

## Procedencia de las fuentes

Se comprobaron las sumas internas y la integridad de los tres ZIP. Los archivos individuales coincidieron con el acumulado XI–CIX. Los 90 archivos de notas y paquetes compartidos con XI–CVII no cambiaron. Se conservaron los bytes de los módulos, controles y resultados de [CVIII](checks/inputs115.sha256) y [CIX](checks/inputs116.sha256). La edición de los manuscritos precisa los niveles de evidencia, separa los recuentos completos y reducidos e incorpora enlaces e instrucciones. El [manifiesto de esta edición](SHA256SUMS) fija el contenido publicado.

| Entrada original | SHA-256 |
|---|---|
| XI–CIX, ZIP | `fd20bb227a9d000ff4ab379e7fd4062dce1edb120003ab111fa95eb1fd561c25` |
| CVIII, manuscrito | `e30d5a355dd6e12df6b0a5dee2d9118b2a1deb871ac8e04db9f4c3613a2f73ff` |
| CVIII, ZIP | `b201016e9b2ec07037b368a253a451e4b44d7177240952636f75e4eb1095a92a` |
| CIX, manuscrito | `c22039bf8e15bd2d2097f124f3a245fa4fa21ca2af659c06cf7b575553137f6d` |
| CIX, ZIP | `1b7d8e5fffc46aee635642e2b356ad78595463d189c629a4d737bedb274b1931` |
