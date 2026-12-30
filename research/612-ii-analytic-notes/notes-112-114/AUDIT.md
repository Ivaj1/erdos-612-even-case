# Auditoría de las notas CXII–CXIV

**Ivaj · Edición con asistencia de IA.** [Guía](README.md) · [CXII](notes/112-radio-de-transporte.md) · [CXIII](notes/113-dos-mitades.md) · [CXIV](notes/114-alternancia-cerrada.md)

## Qué afirman las pruebas

| Resultado | Comprobación formal | Alcance adicional |
|---|---|---|
| Radio uniforme de CXII | [Alder.criterion](src/AlderEquiv.lean) en la semirrecta y [NoteCXII.periodicCriterion](checks/AuditWindows.lean) para palabras periódicas | La asignación de unidades a intervalos disjuntos se interpreta en papel a partir de [Alder.ordered](src/AlderSlots.lean). La cota superior para cada parámetro requiere ausencia de déficit. |
| Cinco familias de CXIII | [Elm.family y Elm.negative](src/ElmAll.lean) con $t$ libre, [Elm.repeatSeed](src/ElmShift.lean) para una semilla admisible | La [comprobación afín](checks/families.py) verifica aparte las fórmulas explícitas para todos los multiplicadores de la tabla. |
| Obstrucción en nueve | [Alder.distance](src/AlderLimit.lean), [Sprig.distance](src/SprigLimit.lean), [Sprig.barrier](src/SprigPrice.lean) y [NoteCXIV.oneWord](checks/AuditWindows.lean) | El paso a precios reales usa la prueba escrita. La deducción asintótica usa además un resultado anterior de C. |
| Siete posiciones de peso total seis | [Sprig.motion, project y nonloss](src/SprigRibbon.lean) | La desigualdad del precio es una hipótesis. No se ha construido un precio universal. |

### Enlace a la formulación en grafos

En [Eventual](../../../lean/Odd/Eventual.lean) los valores $r,d$ están fijados antes de elegir $C,N_0$ y antes de cuantificar los grafos. Para $r\ge2$ y $d=t(3r-1)$, $t\ge1$, el coeficiente $(3r-1)/(rd)$ es $1/(rt)$. Se pide conexidad, ausencia de $K_{2r+1}$ y grado mínimo igual a $d$. La equivalencia con `Claim` permite absorber los órdenes pequeños.

La dirección de fallo a testigo acotado usa [Scalar.width_iff](../../../lean/Odd/ScalarWord.lean). En sentido inverso, `Word.refute` sirve para cualquier período positivo. Por [list_iff](../../../lean/Odd/Contacts.lean), en las anchuras y excesos positivos el conteo es el entero $c$ que satisface $(c-1)u<a\le cu$. La resta truncada en los naturales da la parte positiva usada sobre enteros en [Large.Check](../notes-21-103/src/L/LargeScan.lean). Cada lado se cuenta incluso si los dos vecinos coinciden módulo el período. La ecuación de terna determina el exceso y [Large.Counter](../notes-21-103/src/L/LargeCounter.lean) exige déficit estricto. Este enlace se cotejó por lectura de las definiciones y teoremas publicados. La compilación de esta carpeta empieza en el modelo de palabras. No recompila la biblioteca de grafos ni utiliza datos de v30.

## CXII · Distancia y longitud

Para $r\ge2$ y $1\le t\le\min(r,21)$ fijamos $R=9\lceil r/512\rceil\cdot402653184000$. Con $v=a-ru$ se comparan las partes positivas de $v$ en un intervalo con las de $-v$ en su ensanchamiento. La longitud del intervalo es arbitraria.

* En [Data](src/AlderBudget.lean) se exige `Good` también en el punto inicial. Las ternas y contactos se centran desde el índice 1. En [el criterio](src/AlderEquiv.lean), `later` desplaza dos posiciones antes de contar el flanco izquierdo. Para origen $i\ge0$, el pago cubre la demanda desde $i+2+R$ con reservas desde $i+2$. En la versión periódica se puede mover el origen sin modificar las sumas. La [auditoría Lean adicional](checks/AuditWindows.lean) conserva la periodicidad de los puntos completos por unicidad del conteo y desplaza el inicio dos períodos. En el retorno se usa `noProfit` sobre el período del testigo.
* [quiet](src/AlderQuiet.lean) admite $k=1$ o $256k\le r$ con $k\ge1$. Para $k=\lceil r/512\rceil\ge2$ se cumple $256k\le r\le512k$. Si $256M<k^2$, donde $M$ es la masa absoluta de las $9k$ capas, las dos ventanas de cinco suman menos de $k/16$ para algún inicio de los primeros $k$. El desplazamiento respecto del múltiplo inicial de $r$ es a lo sumo $126k+M/r+k/16<128k\le r/2$. Los dos extremos del recorrido corresponden al mismo múltiplo. La cota de [pendiente](src/AlderSlope.lean) da $|u_{x+2}-u_{x+1}|<1$, con lo que se obtienen cuatro excesos consecutivos iguales a $t$. El caso $k=1$ usa los ceros y $t\le r$.
* Bajo `¬Counter` el [cierre por los extremos](src/AlderBudget.lean) da coste al menos $-568r$ y saldo a lo sumo $2000r^2$. En cada flanco sin corte neutro, $402653184000$ bloques de $9k$ capas fuerzan masa al menos $6000r^2$, pues $402653184000=6000\cdot256\cdot512^2$. Por la identidad $2D=M-v$ en sumas, un flanco así ya cubre el saldo posible. Con dos cortes neutros el segmento entre ellos se cierra. Esta es la alternativa exacta de [Alder.cover](src/AlderRadius.lean).
* En palabras periódicas el mínimo de [Alder.extremal](src/AlderSlots.lean) es periódico. Los intervalos de reserva por demanda están ordenados y disjuntos. Al avanzar una vuelta, todos los extremos aumentan en la reserva total de la vuelta. Por eso se pueden identificar las unidades módulo esa reserva incluso cuando $R$ supera el período. Si la reserva total es cero, el criterio exige demanda cero.
* En la construcción de CXII, $m=14h$, $h\ge1$, $r\ge3584h$. El exceso de demanda de las $12h$ filas centrales frente a la reserva de las $14h$ filas es $286h$. [NoteCXII.allShort](checks/AuditWindows.lean) permite elegir una vuelta de $84h+4$ posiciones antes del radio $\ell\le6h$. La vuelta tiene superávit de anchura $23m+22r-17$.

## CXIII · Déficit exactamente uno y propagación

[Step](src/ElmLink.lean) impone las dos desigualdades de contacto en cada pareja. Las cotas de los dos conteos suman $2r+1$. Si la suma real supera $2r$, ambas cotas se alcanzan y hay que pagar el contacto en cada dirección. [Join](src/ElmEnds.lean) controla también la pareja final e inicial. El contacto allí es nulo porque $3+3\le2r$. [Track](src/ElmTrack.lean) conserva longitud y coste bajo inversión y suma. El cierre da $\sum(u_i-t)=-3$ y por consiguiente $\sum a_i=rt(6r-5)-1$.

La [semilla](src/ElmShift.lean) exige las dos mitades encajadas y el empalme. Para todo $r\ge5$, el paso $t\mapsto t+4r-2$ preserva esa estructura. El incremento de margen en las dos posiciones grandes del empalme es $2r^2-9r+2$, positivo desde 5. [NoteCXII.propagated](checks/AuditWindows.lean) muestra simultáneamente `UnitWord` y `Counter` para todos los iterados. La premisa `Seed` es más específica que la mera existencia de una palabra deficitaria.

### Comprobación afín independiente

[Familias](checks/families.py) usa las alturas del manuscrito. Resuelve por separado las dos restricciones de contacto para obtener $P_i$, comprueba que $P_i-1$ no basta y reconstruye las anchuras. Hay dos verificaciones distintas.

1. Se parte de $2M=4r-2$ semillas consecutivas por rango y se propagan sin reoptimizar $v$. En total son 130 clases.
2. Para la fórmula que recalcula $v$ se toman progresiones de paso $2M(2r-3)$. Al avanzar en una progresión, $d$ aumenta en $2M(2r-3)(3r-1)$ y cada $P_i$ en $2(2r-3)(3r-1)$. Así $T$ gana $6(2r-3)(3r-1)$. Las divisiones entre dos y tres tienen residuos fijos. Los dos términos del máximo de $v$ tienen pendientes $(4r-4)(3r-1)$ y $(5r-3)(2r-3)$. Basta dividir cada progresión en el primer índice en que predomina el primero. Hay 1.510 clases y 34 cambios de rama en su interior.

En ambos recorridos se calculan los excesos a partir de las anchuras cíclicas. En cada posición se separan los cambios de signo de $a_i-cu_i$ para $1\le c\le2r$. Se comprueba el conteo efectivo y se sustituye la suma de dos partes positivas por el máximo de las cuatro sumas de subconjuntos, incluida la vacía. Cada restricción afín se verifica en los dos extremos enteros o, en una cola infinita, en el primero y en la pendiente. La [salida](evidence/families.txt) da 5.399 y 63.455 tramos de posición, respectivamente. Comprueba también los primeros valores de $T$ y los extremos de $MT-3d$. En seis el máximo real es 62, dentro de la cota 65 de la prueba.

**Comparación.** Las cinco regiones abarcan $36+28+22+12+4=102$ pares bajo el umbral 58 de [Delta.global58](../notes-21-103/src/D/DeltaGlobal.lean). Las palabras [de cinco](../notes-21-103/src/L/LoomR5T15.lean) y [de seis](../notes-21-103/src/L/LoomR6T15.lean) en $t=15$, por [Cover.scale](../notes-21-103/src/C/Covered.lean), ya implican cuatro de esos pares. Los 98 restantes quedan fuera de esa comparación concreta. No se ha intentado agotar las demás fórmulas anteriores ni determinar los umbrales mínimos.

## CXIV · Una misma palabra, distintos cortes

Para $t=9$, $m\ge1$ y $r\ge407m+23$, la vuelta de $6m+6$ capas alterna estrictamente por debajo y por encima de $r$, incluso en el cierre. Su superávit de anchura es $24m+34$. El coste de las $6m$ capas interiores cambia de $24m$ a $-13m$ al correr la ventana una posición, como prueba [Sprig.endpoints](src/SprigExpense.lean).

Para $5k\le m$ y $0\le\ell\le6k$, si el intervalo central de $6(m-2k)$ capas se paga tras corregir $v_i$ por $P_{i+1}-P_i$ y $P_i-P_j\le b$ para todo $i,j$, entonces

$$
(6k+1)b\ge(m-5k)(2r+24)+88k.
$$

La [versión original](src/SprigPrice.lean) fija $k$ antes de elegir la palabra. [NoteCXIV.oneWord](checks/AuditWindows.lean) elige la palabra de `Sprig.cycle` primero y subdivide sus filas para cada $k$. Los precios en Lean son enteros, sin periodicidad ni hipótesis de localidad. La prueba escrita para reales usa que la corrección interior telescopa y dos caídas positivas consecutivas suman a lo sumo $b$. Quedan $6k$ parejas exteriores y un término interior. Esto incluye $k=0$.

Con $m=5k$, $k\ge1$, el margen sin corregir es $88k$. La palabra exige distancia mayor que $6k$ desde $r=2035k+23$. Para un radio fijo se puede tomar $k=\lceil\ell/6\rceil$ y $m=\lfloor(r-23)/407\rfloor$ cuando $m\ge\max(1,5k)$. La oscilación necesaria es entonces al menos de orden $r^2$. Esto deja abiertos los precios de mayor oscilación. Para los saldos originales, [Rill.nineWords](../notes-21-103/src/R/RillNine.lean) de C proporciona el signo desde 2000. Combinando CXII y CXIV, para $r\ge2058$ el radio universal mínimo satisface

$$
6\left\lfloor\frac{r-23}{2035}\right\rfloor < R_{\min}(r)
\le 9\left\lceil\frac r{512}\right\rceil\,402653184000 .
$$

Es una deducción escrita que cita C. No se volvió a compilar C ni se probó el signo positivo general de nueve por este método.

**Identidad de seis capas.** En [SprigRibbon](src/SprigRibbon.lean), `motion` no requiere alternancia. Se formaliza con `Alder.Data`, en particular $r\ge2$, $1\le t\le\min(r,21)$. La identidad usa siete posiciones con pesos $1,2,2,2,2,2,1$ para el margen duplicado. La prueba de `nonloss` exige el mismo precio entero en las $n$ aplicaciones con paso seis para una palabra de período $n$. Se recorren seis vueltas completas y los términos extremos del precio se cancelan también si $\gcd(6,n)>1$. El resultado es $\sum v_i\le0$. Sigue pendiente la construcción del precio. No se ha demostrado que tal precio sea necesario.

### Otros controles exactos

* [rows.py](checks/rows.py) y su [salida](evidence/rows.txt) revisan ambas familias de transporte mediante formas afines de coeficientes racionales. Se usan las variables no negativas $j$, $m-1-j$ y el exceso sobre el umbral de rango. Entre filas se usa $m-2-j$, y se comprueba por separado el cierre. Se acota cada techo por $(a+u-1)/u$ para $u$ fijo. En los dos bajos exteriores de exceso variable de CXIV se usa el denominador inferior 50. Así se comprueban las ternas, todos los empalmes, la alternancia donde se afirma, los contactos y los importes por fila. Para las tres identidades se verifica una base de las nueve anchuras y $d$ en $r=0,1$. Esto basta algebraicamente porque son lineales en aquellos datos y afines en $r$ con $d$ independiente. Se usa $-4d=4t-12rt$. El ensayo de pesos cíclicos cubre períodos del 1 al 100.
* [transport.py](checks/transport.py) y su [salida](evidence/transport.txt) contrastan los intervalos con un flujo máximo bipartito circular en 3.905 ciclos de longitud 1 a 5 y saldos de $-2$ a 2. De 26.365 combinaciones de ciclo y radio, 12.541 admiten el pago y 13.824 lo impiden. Se reconstruyen además los siete ejemplos de [CI](../notes-21-103/notes/101-tres-precios-en-doce.md) desde las ternas de sus fuentes Lean. En la vuelta de 122 capas de $(12,10)$ el flujo deja dos unidades sin pagar a radio cuatro y ninguna a radio cinco. Es un resultado sobre esa vuelta.
* El mismo control minimiza el margen corregido para 1.200 elecciones de parámetros y oscilación. Tras trasladar el precio al intervalo $[0,b]$, el margen es lineal en el interior y suma términos cóncavos en los flancos. Al menos un mínimo se alcanza en un vértice de la caja. Una recurrencia con los dos extremos de cada coordenada comprueba esa pérdida máxima. En las 720 pruebas por debajo de la cota necesaria el margen sigue siendo estrictamente positivo. Estos ensayos finitos complementan la prueba general.

## Fuentes, comprobaciones y reproducción

Las 52 entregas interiores del acumulado pasaron las comprobaciones de integridad. Los 49 pares de manuscrito y ZIP anteriores coinciden byte a byte con XI–CXI. Se publican aquí solo los tres incrementos y su auditoría. Los manuscritos incluyen enlaces, instrucciones para este árbol y precisiones sobre los índices, techos, solapamientos y cuantificadores anteriores.

Se ejecutaron los tres guiones originales por separado en directorios limpios. En la ejecución conjunta se reutilizaron por [ruta y huella](checks/inherited.json) 11 fuentes de la rama en [f55d57c](https://github.com/Ivaj1/erdos-612-even-case/commit/f55d57c3de46833a02d423d7a11b194652b09798), una de XI–XX y diez de XXI–CIII. Se recompilaron esas 11, los 13 módulos `Alder`, 20 `Elm`, 9 `Sprig` y cuatro módulos de auditoría con Lean 4.37.1 y su biblioteca estándar. Se comprobaron los 57 con [leanchecker](evidence/replay.txt).

| Auditoría | Firmas | Consultas | Ningún axioma | Solo `propext` | `propext`, `Classical.choice` y `Quot.sound` |
|---|---:|---:|---:|---:|---:|
| [CXII](evidence/audit119.txt) | 9 | 57 | 0 | 1 | 56 |
| [CXIII](evidence/audit120.txt) | 7 | 45 | 1 | 0 | 44 |
| [CXIV](evidence/audit121.txt) | 7 | 31 | 1 | 0 | 30 |
| [Adicional](evidence/bridge.txt) | 4 | 6 | 0 | 0 | 6 |
| Total | 27 | 139 | 2 | 1 | 136 |

Las 133 consultas originales cubren 130 nombres distintos, incluidos los 128 teoremas nuevos de las tres notas. Las seis consultas adicionales son de esta edición. No se encontraron admisiones, `native_decide` ni declaraciones de axiomas adicionales. El [verificador](verify.py) compara las firmas, salidas y módulos reproducidos. [Registro](evidence/run.txt) · [Control CXII](evidence/examples119.txt) · [Control CXIII](evidence/examples120.txt) · [Márgenes](evidence/margins120.txt) · [Control CXIV](evidence/examples121.txt).

Los números 119 a 121 son los de los guiones originales. Los [29](checks/inputs119.sha256), [30](checks/inputs120.sha256) y [38](checks/inputs121.sha256) archivos ejecutables o de referencia se reconstruyen con las huellas originales. En seis fuentes `Elm` se omitieron siete espacios finales al guardarlas en Git. El verificador los [restaura](checks/spaces.json) antes de cotejar, compilar y exportar. Los manuscritos se consultan en esta carpeta y en las notas anteriores. Los textos y datos usados para las comparaciones quedan [fijados aparte](checks/comparison.sha256).

Para ejecutar todo junto seguir la [guía](README.md). Para exportar cada entrega ejecutable a un directorio nuevo desde `notes-112-114`, usar

~~~sh
set -e
python3 verify.py --export 112 nota-112
(cd nota-112 && sha256sum --quiet -c SHA256SUMS && sh reproduce119.sh)
python3 verify.py --export 113 nota-113
(cd nota-113 && sha256sum --quiet -c SHA256SUMS && sh reproduce120.sh && python3 -B margins120.py)
python3 verify.py --export 114 nota-114
(cd nota-114 && sha256sum --quiet -c SHA256SUMS && sh reproduce121.sh)
~~~

| Entrada original | SHA-256 |
|---|---|
| XI–CXIV, ZIP | `52bbcb41fe21e9a80b4f632e6af68e0a82cb960d17709030fce35e6dba376f6f` |
| CXII, manuscrito | `872e772d9477aeb7fd51dd327d0a934eb960457392329fcdad31c3c74592b5f5` |
| CXII, ZIP | `d4cd1d4d092926c6bfa8b6b909eeb03c294e8ee43cc0bab10d39c90fc38bf19d` |
| CXIII, manuscrito | `09c9b9f55f275f6d484accdc74f12ce4f06081157e460edc28147e1de6970c2f` |
| CXIII, ZIP | `3969cb061af643e94d5c856a05e32f05e8bed1f197e5676e84a885ef814b7013` |
| CXIV, manuscrito | `3ed6b81bae9717aabb590384d54ffba03859b27d6cb10af934bd0e62c67f67f1` |
| CXIV, ZIP | `23690b83c042f11aa8308d6ee23c736df5420365696691f06a985fd6cf595302` |
