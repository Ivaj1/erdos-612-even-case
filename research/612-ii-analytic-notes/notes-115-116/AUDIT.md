# Auditoría de CXV y CXVI

**Ivaj · Edición con asistencia de IA.** [Guía](README.md) · [Nota CXV](notes/115-reflexion-y-transporte.md) · [Nota CXVI](notes/116-cadenas-y-reparto-interior.md)

## Enunciado de partida

Para $r\ge2$ y $t\ge1$ enteros, $d=t(3r-1)$. La [cota eventual](../../../lean/Odd/Eventual.lean) fija $C,N$ antes de cuantificar sobre los grafos simples finitos conexos de orden al menos $N$, sin $K_{2r+1}$ y de grado mínimo igual a $d$. El coeficiente de $|V|$ es $(3r-1)/(rd)=1/(rt)$.

Se ha cotejado la siguiente conexión por lectura de las fuentes anteriores. [`Scalar.width_iff`](../../../lean/Odd/ScalarWord.lean) proporciona, si falla la cota, una palabra periódica con anchuras enteras de 1 a $2d$, exceso positivo, contactos y media menor que $rt$. En [`Large.Counter`](../notes-21-103/src/L/LargeCounter.lean) el periodo es positivo y tanto las anchuras como los excesos son periódicos. La ecuación de tres anchuras determina cada exceso, incluido el del índice cero por periodicidad. Con valores positivos, $(k-1)u<a\le ku$ determina el mismo techo que `(a-1)/u+1`. La resta natural truncada coincide con la parte positiva en los contactos. En sentido inverso [`list_iff`](../../../lean/Odd/Contacts.lean) y `Word.refute` aceptan cualquier periodo positivo. La cota de longitud de `width_iff` sólo se necesita para obtener un testigo en la ida.

Las pruebas de esta entrega arrancan en `Large.Counter`. Se recompiló el código analítico con la biblioteca estándar, sin recompilar el desarrollo de grafos de Mathlib. Para los antecedentes de Kitamura, Cambie–Jooken y Chen–Chen véanse [las referencias de la serie](../../../PART-II-V29.md). La [clasificación asistida por ordenador](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) no interviene en la verificación.

## De la reflexión a las cadenas

1. [`Ash.test`](src/AshEnds.lean) permite restringirse a distancias $6(n+1)$ con dos reflejos hacia el interior. Para obtener un bloque, la [repetición](src/AshLoops.lean) absorbe el coste de las dos paredes. Para recuperar un ciclo se [refleja](src/AshDouble.lean) un interior no vacío. [`Ash.criterion`](src/AshClosure.lean) admite $t>r$. El argumento del bloque mínimo, el precio con signo impuesto y la reducción a vértices reflejables usan la [alternativa](src/AshTwo.lean) para $t\le r$.
2. [`live` y `link`](src/AshBridge.lean) distinguen el testigo de actividad de una unión efectiva. `Check` sólo impone los límites al centro. Los datos auxiliares para probar actividad pueden ser ternas enteras. Las uniones exigen igual anchura, validación del centro común y que ningún cobro interior aumente. Los [pasos](src/AshTypes.lean) comprueban los dos centros interiores y las dos fronteras. La positividad de una reserva aislada no excluye fondos negativos tras sumarle dos rutas mixtas.
3. [`Ash.transport`](src/AshClosureLaw.lean) caracteriza la ausencia de déficit por las dos cotas de `Clear` para cargas `Load`. La prueba del punto medio usa ambas. [`Oak.equivalence`](src/OakTransfer.lean) usa cargas `Due` sin arranque en paredes. [`joint`](src/OakRun.lean) recupera la cota simultánea a partir de una sola carga por comparación. La transmisión necesita $0\le z\le4t-5$ y la comparación final sólo $z\le2t-3$, **incluidos los fondos negativos**. No hay corte de longitud.
4. [`Oak.exactSeries`](src/OakString.lean) da la equivalencia con saldo no negativo en toda cadena finita de $n+1$ fondos y $n\ge0$ demandas. `realize` transforma una carga que viola la comparación final en una cadena con saldo negativo. En el otro sentido `stringCost` suma las cotas simultáneas y mantiene los precios de los extremos. Se admiten repeticiones y bucles.
5. [`actual` y `represent`](src/OakEnds.lean) permiten combinar **cualquier** salida de $P$ con **cualquier** salida de su orientación inversa. Cada lado comprueba su centro con el par interior fijo. Hay que exigir salidas en ambos sentidos. La cara vacía tiene pérdida cero y se admite en todo vértice. [`Oak.division`](src/OakDivide.lean) es una equivalencia existencial para un reparto común a todas las continuaciones. [`part`](src/OakExplicit.lean) es una propuesta concreta. Su conservación local no asegura que todas las sumas de cuotas quepan en los fondos.

## Superávit y alcance pendiente

El [lema estricto](src/OakMargin.lean) exige $2\le r$, $1\le t\le r$, los contactos de los centros interiores y de sus dos uniones efectivas, $p+w<2t$ y las dos faltas de reflexión. No se aplica a cualquier paso negativo. Bajo esas condiciones $q+s\ge2t+1$, sin requerir $4t-4\le3r$ como en CXV. En la prueba se separan $p+w\le2t-2$ y el [caso de borde](src/OakLast.lean) $p+w=2t-1$. La [cota de cada flanco](src/OakFloor.lean) usa denominador positivo en orientaciones realizables y división entera hacia abajo, incluso para $p+x-y<0$.

Cada demanda deja $m_I+m_J-b=2(q+s-2t)\ge2$. Por [telescopía](src/OakWhole.lean), con $D$ igual a la suma de $q-t$ sobre las uniones mixtas, el saldo de la cadena es al menos $m_{\rm inicio}+m_{\rm fin}+2(D+n)$. Se usa $m\ge1-t$ en los dos extremos. El módulo [`AuditChains`](checks/AuditChains.lean) comprueba también la vuelta de `Account` a `Series` y la equivalencia entre déficit y existencia de una cuenta con **saldo negativo** y $D+n\le t-2$. En el ejemplo de doce se cumple la última desigualdad con saldo cero.

[`Oak.remains`](src/OakExplicit.lean) implica que, si existe una palabra deficitaria, el reparto $h_0$ de CXVI falla en algún fondo de importe $z<b_P+b_Q$ con $z<h_0(P)+h_0(Q)$. Éstas son las tres posibilidades, con $D_W$ referido al fondo concreto.

| Cuotas estrictamente positivas | Condición necesaria para el fallo | Para $t=9$ o $10$ |
|---|---|---|
| Cero | $z<0$ | $z\le-1$ |
| Una | $2D_W<t-2$ | $D_W\le3$ |
| Dos | $D_W\le-2$ | $D_W\le-2$ |

Un fondo negativo ya es una cadena negativa de longitud uno. Con $z\ge0$, una sobrecarga por $h_0$ sólo invalida este reparto. Queda por controlar estos casos en los parámetros positivos buscados o construir otro reparto válido. No se deducen nuevos umbrales. Se conservan los resultados anteriores, incluidos los [tres casos híbridos de CVIII](../notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md).

## Ejemplos y controles separados

[`AshTwelve`](src/AshTwelve.lean) proporciona los tres fondos. [`AuditChains`](checks/AuditChains.lean) verifica sus consecuencias en el lenguaje de CXVI. Los costes, los fondos y los precios de la tabla usan unidades ordinarias. `Budget`, `Trail`, `need` y `part` usan unidades dobles.

| $(r,t)$ | Costes de rutas y reserva | $(z,D_W)$ | Cuenta comprobada $(\text{saldo},D,n)$ |
|---|---|---|---|
| $(11,10)$ | $-10,-3,10$ | $(-3,-9)$ | $(-3,-9,0)$ |
| $(12,10)$ | $-1,-9,10$ | $(0,-9)$ | $(0,-9,0)$ |
| $(16,10)$ | $-8,0,10$ | $(2,-5)$ | $(-6,-10,1)$ |

En dieciséis se invierte la primera copia para que la demanda de diez una el mismo vértice consigo mismo. En doce, la suma de las holguras de los 60 pasos y la reserva, más los dos precios iniciales, es cero. Cada sumando es no negativo. De existir un presupuesto, los dos precios iniciales son cero y cada paso es exacto. Los prefijos de longitudes 17 y 19 fuerzan precios 85 y 96, y los finales de longitud 30 fuerzan 1 y 9. [`pinned`](src/AshTwelve.lean) certifica los seis valores bajo la hipótesis `Budget 12 10 F`. El argumento de las 60 igualdades se expone aquí por suma. Este ejemplo aislado no prueba que exista un presupuesto.

* [`paths.py`](checks/paths.py) lee los siete paquetes Lean de CI y reconstruye las anchuras por la ecuación de tres términos. Verifica directamente los contactos cíclicos, los reflejos, todos los datos de las seis rutas de [`AshPaths`](src/AshPaths.lean) y las dos asignaciones antiguas que gastaban siete frente a seis. [Resultados](evidence/paths.txt).
* [`chains.py`](checks/chains.py) contrasta 103.243 modelos abstractos de dos vértices con $t=3$, hasta dos pares de orientaciones y fondos ausentes o de importe entero de $-1$ a $4$. Compara enumeración de repartos semienteros, caminos de coste mínimo con detección de ciclos negativos y clausura de las cargas. En 5.800 modelos la mejora tras dos transiciones detecta un ciclo que admite repetición antes de observar saldo negativo. Son pruebas del mecanismo combinatorio, sin exigir que estos modelos provengan de grafos. [Resultados](evidence/chains.txt).
* [`surplus.py`](checks/surplus.py) prueba por búsqueda entera los mínimos de los dos flancos en 2.114.509 tuplas de la relajación aritmética para $2\le r\le7$, $1\le t\le r$, y los pares $(12,10),(16,9)$. Usa $p\ge w$ por intercambio y comprueba las cuotas, incluidos los argumentos negativos del suelo. [Resultados](evidence/surplus.txt). La prueba general no depende de este muestreo de parámetros.

Los controles adicionales se escribieron aparte de los scripts entregados. Comparten las definiciones matemáticas y, para los recorridos, los datos de CI. Los dos scripts Python originales comparten tablas y rutinas. El comentario inicial sobre programación dinámica de dos estados en esos ficheros no describe el código ejecutado. Además, `controls122.py --paths` genera el cuerpo de `AshPaths.lean`, por lo que reproducirlo a partir de ese mismo script sólo verifica consistencia. Las pruebas generales de transporte no importan esos ejemplos.

## Reproducción y procedencia

Lean 4.37.1, biblioteca estándar. Las [dos](evidence/reproduce122.txt) [ejecuciones](evidence/reproduce123.txt) originales en directorios temporales vacíos coincidieron con sus salidas. [Ejecución conjunta](evidence/run.txt) y [lista de módulos reproducidos por `leanchecker`](evidence/replay.txt). El total de 56 incluye 10 módulos anteriores, 29 de `Ash`, 14 de `Oak`, 2 módulos de consultas y un módulo adicional de auditoría.

| Registro | Consultas de axiomas | `propext`, `Classical.choice` y `Quot.sound` | Sólo `propext` | Ninguno |
|---|---:|---:|---:|---:|
| [CXV](evidence/audit122.txt) | 144 | 129 | 4 | 11 |
| [CXVI](evidence/audit123.txt) | 74 | 69 | 1 | 4 |
| [Auditoría adicional](evidence/bridge.txt) | 9 | 6 | 3 | 0 |

Los dos primeros registros cubren 213 nombres distintos, incluidos los 212 teoremas nuevos de `Ash` y `Oak`. El verificador contrasta los nombres, las firmas seleccionadas y las salidas exactas, y revisa las fuentes en busca de términos como `sorry`, `admit`, `axiom` y `native_decide`. No se detectaron axiomas adicionales ni omisiones. No se afirma una verificación independiente del núcleo de Lean.

Se comprobaron los CRC y el manifiesto del paquete acumulado y los manifiestos de los 54 paquetes interiores. Los 52 pares de manuscrito y ZIP ya presentes en XI–CXIV coinciden byte a byte. La [lista de procedencias](checks/inherited.json) evita duplicar las dependencias anteriores. Las ediciones públicas precisan el dominio del testigo de actividad, la hipótesis $t\le r$ en el bloque mínimo, el significado de precio común, el caso de un fondo y las instrucciones de ejecución. Las listas [122](checks/inputs122.sha256) y [123](checks/inputs123.sha256) fijan los bytes de los 44 y 54 ficheros ejecutables o de evidencia originales. Las exportaciones excluyen la prosa y regeneran el manifiesto de ese subconjunto.

Para obtener los dos conjuntos por separado desde `notes-115-116`, con las herramientas de la [guía](README.md), `sh`, `diff`, `sed` y `mktemp`, ejecutar

~~~sh
set -e
python3 verify.py --export 115 nota-115
(cd nota-115 && sha256sum --quiet -c SHA256SUMS && sh reproduce122.sh)
python3 verify.py --export 116 nota-116
(cd nota-116 && sha256sum --quiet -c SHA256SUMS && sh reproduce123.sh)
~~~

| Entrada original | SHA-256 |
|---|---|
| XI–CXVI, ZIP | `51b91cce3acde8000efde0acf4f879a12897dd8bef3ead3cb3a2974519922b11` |
| CXV, manuscrito | `7024e40e864fe3ea598951735297b157063dfca5e5da433289cbe0b034af8f66` |
| CXV, ZIP | `053852a20ce9f60c195eca2052ee9eed6a82aa72c6234edbca552cbd81f5e867` |
| CXVI, manuscrito | `20aad87f109e022824bba667678598e1a6a95f4dc69da37775449d0e9436adb9` |
| CXVI, ZIP | `a840ce42267a887f2493fae31a354319be0906e5b0e5293edf41df2c95d9630f` |
