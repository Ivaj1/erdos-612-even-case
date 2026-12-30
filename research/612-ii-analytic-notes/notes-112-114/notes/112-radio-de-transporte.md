# Erdős 612(ii) · El radio de transporte de las reservas

**Ivaj · Nota CXII.** Asistencia de IA en investigación, programación, formalización y redacción. Se reutilizan los cierres de CIII. No se emplea el inventario de v30.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [C](../../notes-21-103/notes/100-nueve-desde-2000.md) · [CI](../../notes-21-103/notes/101-tres-precios-en-doce.md) · [CIII](../../notes-21-103/notes/103-criterio-alternante.md) · [CIX](../../notes-108-109/notes/109-reparto-optimo-en-dos-pasos.md) · [CX](../../notes-110-111/notes/110-obstruccion-y-pagos-paralelos.md)

## Resultado

Hay una formulación del problema como transporte de masa en la recta periódica. Demostramos un límite lineal en $r$ para el radio necesario en los parámetros positivos y un obstáculo lineal en nueve, incluso dentro de una sola cadena alternante. El límite superior es condicional al signo del parámetro. La equivalencia lógica y el ejemplo que obliga a ese orden de magnitud son incondicionales.

Para $r\ge2$ y $1\le t\le\min(r,21)$ ponemos
$$
 d=(3r-1)t,\quad k=\lceil r/512\rceil,\quad
 Q=6000\cdot256\cdot512^2=402653184000,\qquad R=9kQ .
$$
En una palabra escribimos $v_i=a_i-ru_i$, $B_i=[v_i]_+$ y $D_i=[-v_i]_+$. Se cuenta la multiplicidad en la prolongación periódica. El **criterio** es
$$
 \boxed{\quad\sum_{j\in I} B_j\ \le\ \sum_{j\in I+[-R,R]} D_j\quad}       \tag{1}
$$
para todo intervalo entero finito $I$. La ausencia de palabras deficitarias equivale a (1) para todas las palabras. Incluso se puede exigir la desigualdad sobre tramos de sucesiones admisibles en una semirrecta, dejando dos capas previas al intervalo **ya ensanchado**. En la semirrecta de índices naturales el intervalo de demanda comienza en $i+2+R$ y el de reservas en $i+2$, con $i\ge0$. La magnitud de $R$ se ha elegido para una prueba transparente. No se propone como umbral práctico. La versión adaptativa usa en cada flanco el primer corte neutro o una masa $6000r^2$ en valor absoluto, lo que ocurra antes.

Para $t=9$ y cada entero $h\ge1$ con $3584h\le r$ hay una palabra admisible, de periodo $84h+4$, para la que (1) falla con **todo radio a lo sumo $6h$**. La palabra tiene superávit global. Prueba una limitación del transporte de los saldos originales. También se obtiene un intervalo con saldo positivo de orden $r^2$. Son `Alder.distance` y `Alder.load`. La cota inferior vale sin presuponer la clasificación. Junto con la positividad desde 2000 de la nota C, que utiliza aritmética finita uniforme en Lean, el radio universal mínimo en nueve es $\Theta(r)$ cuando $r\to\infty$. La deducción de esta última frase combina dos notas.

Queda abierta la desigualdad (1) en los parámetros positivos pendientes. El radio acota la distancia de pago. La longitud del intervalo cuyo saldo se compara sigue libre. Probarla en cada grupo de una longitud fija sería insuficiente como justificación del caso general.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Modelo y significado de la desigualdad de corte

Se pide $1\le a_i\le2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d>0$, $m_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i
$$
en enteros. Hay dos sumandos aunque coincidan los vecinos módulo el periodo $n$. Se tiene
$$
 \sum_i v_i=(3r-1)\left(rtn-\sum_i a_i\right).
$$
En una semirrecta las ternas se exigen donde caben. En cada posición, incluida la inicial, se imponen los límites de anchura, exceso y conteo de `Large.Good`. La igualdad de terna y el contacto centrados en $i+1$ se exigen desde $i=0$. En una palabra periódica se puede elegir el origen. La [auditoría adicional](../checks/AuditWindows.lean) prueba la equivalencia para sucesiones periódicas de puntos completos y para todo origen, sin el desplazamiento de dos.

La condición (1) es necesaria para asignar las demandas a reservas con desplazamiento a lo sumo $R$. La suficiencia admite una fórmula directa. Escribimos $F[i,j)=\sum_{s=i}^{j-1}F_s$ y
$$
 P_i=\min_{n\ge0}\left(D[i,i+2R+n)-B[i+R,i+R+n)\right).
$$
Todos los argumentos son enteros no negativos por (1). El término $n=0$ y la comparación con el minimizador de $P_{i+1}$ dan
$$
 0\le P_i\le D[i,i+2R),\qquad P_i+B_{i+R}\le D_i+P_{i+1}.             \tag{2}
$$
En la semirrecta, la fórmula asigna las demandas con vecino izquierdo de radio $R$ dentro del dominio. En sentido inverso la iteración de (2) acota $P_i$ por cada término del mínimo. Así la fórmula produce la mayor solución. Si los datos son periódicos, esta solución es periódica.

Numeramos las unidades de reserva en orden y ponemos $S_i=D[0,i)$. Para $B_{i+R}$ usamos los enteros del intervalo semiabierto
$$
 [S_i+P_i,\ S_i+P_i+B_{i+R}).
$$
Comienza como pronto en $S_i$, termina a más tardar en $S_{i+2R+1}$ y su extremo final no supera el comienzo del siguiente. De ese modo cada unidad se paga dentro del radio y no se puede usar dos veces. Para una palabra periódica se aplica la asignación a una vuelta, con origen desplazado si hace falta. En una vuelta los extremos se trasladan exactamente en la masa de reserva del periodo. Se puede reducir la numeración módulo esa masa sin duplicaciones, pues el final de la última asignación no supera el inicio de la primera trasladada. Si la masa vale cero todas las demandas valen cero. La interpretación de los enteros como unidades es en papel. `Alder.extremal`, `ordered`, `upper` y `noProfit` prueban (2), sus límites, periodicidad, orden y suma. Esto incluye mezclas arbitrarias y periodos más cortos que el radio.

## 2. Un intervalo de poca masa contiene un corte neutro

Un corte neutro en $j$ tiene $a_j=a_{j+1}=rt$ y $u_j=u_{j+1}=t$. En particular, los dos conteos son $r$. Escribimos $M_i=|v_i|$. Vamos a probar
$$
 256 M[i,i+9k)<k^2 \quad\Longrightarrow\quad
 \text{hay un corte neutro con }i\le j<i+9k .                         \tag{3}
$$
Este paso es incondicional. La geometría de la palabra entra por
$$
 a_{j+3}-a_j=u_{j+2}-u_{j+1},\qquad
 0<r u_j\le126r+M_j.
$$
Además, cuando dos excesos consecutivos valen $t$, el contacto de la segunda capa implica $a_j+a_{j+1}\le2rt$. Si hay cuatro excesos seguidos iguales a $t$, tres anchuras consecutivas suman $3rt$ y la cuarta repite la primera. Las tres cotas de parejas fuerzan las tres anchuras iguales a $rt$.

Si $k=1$, se anulan todos los $v$ de las nueve capas. En el centro de tres ceros se cumple $r\sum_{\rm terna}u=3rt-t+u_{\rm centro}$. Por $1\le t\le r$ y la positividad del exceso, $u_{\rm centro}\ge t$. En los centros que tienen dos cotas así a sus lados, la misma ecuación fuerza $u_{\rm centro}=t$. Ya hay cuatro seguidos.

Cuando $k\ge2$ se cumple $256k\le r\le512k$. Sea $M=M[i,i+9k)$. Entre los primeros $k$ comienzos hay un $j$ con
$$
 16\left(M[j,j+5)+M[j+3k,j+3k+5)\right)<k .
$$
Cada capa interviene a lo sumo diez veces al sumar y $160M<k^2$. Para $x=j,\ldots,j+4$ y $0\le b\le k$, sumando los desplazamientos de tres en tres,
$$
 |a_{x+3b}-a_x|\le126b+M/r,\qquad
 |a_{x+3b}-r u_x|\le126k+M/r+k/16\le r/2.
$$
En consecuencia
$$
 r|u_{x+3b}-u_x|\le 2 M_{x+3b}.
$$
En efecto, si los dos excesos difieren, sus múltiplos de $r$ están separados al menos por $r$. En el extremo $b=k$ los excesos coinciden por la cota pequeña sobre $M_{x+3k}$. Para $x=j,j+1,j+2$ sumamos otra vez los desplazamientos, descontando ahora la pendiente inicial,
$$
 \left|r(a_{x+3k}-a_x)-rk(u_{x+2}-u_{x+1})\right|\le 2M .
$$
Los dos extremos del recorrido están a distancia menor que $k/16$ del mismo múltiplo de $r$. Resulta $|u_{x+2}-u_{x+1}|<1$. Por integralidad hay cuatro excesos consecutivos iguales en $j+1,\ldots,j+4$. Si valen $q$, la suma de $v$ en las primeras tres es $(3r-1)(t-q)$ y su módulo es menor que $k/16$, luego $q=t$. Esto demuestra (3), formalizado en `Alder.average`, `walk`, `near`, `linear`, `flat` y `quiet`.

## 3. Transporte entre extremos y cierre del ciclo

Suponemos en esta sección que **no hay palabra deficitaria** para los parámetros fijados. Por las compuertas de CIII, en cualquier intervalo con dos capas previas,
$$
 \sum_I(a_i-rt)\ge -568r .                                            \tag{4}
$$
En efecto, si el coste fuese menor, con $d\le63r$ sería a lo sumo $-9d-2$. Se conservan las dos anchuras exteriores y se aumentan sus excesos según `Quoin.enlarge` para unir las capas $1,2d,A$ por la izquierda y $B,2d,1$ por la derecha. `Quoin.closeArc` daría un tramo de coste a lo sumo $-d$ entre cortes $(1,1)$. El límite de `Quoin.universal` allí es $t-2\lceil d/(4r-4)\rceil>-d$. Para la semirrecta el extremo izquierdo requiere el contacto de la capa inmediatamente anterior. Es la razón del desplazamiento de dos.

Por telescopado, para $I=[i+1,j+1)$,
$$
 \sum_I v_s=-(3r-1)\sum_I(a_s-rt)+r(a_{i+1}-a_i-a_{j+1}+a_j)
 \le 2000r^2 .                                                        \tag{5}
$$
En cortes neutros en $i,j$ la lista interior se cierra sobre sí misma, con todas las ternas y contactos originales. Su saldo es a lo sumo cero, también cuando la lista es vacía. Son `Alder.base`, `divergence`, `cap` y `between`.

En cada flanco de $I$ basta un intervalo contiguo que contenga un corte neutro o tenga masa $M$ al menos $6000r^2$. Si ocurre lo segundo en algún lado, (5) en ese flanco da $2\sum D=\sum M-\sum v\ge4000r^2$ y cubre todo el saldo de $I$ por (5). Si hay dos cortes neutros se usa el saldo entre ambos. Así se prueba la versión adaptativa de (1) en `Alder.cover`. Para obtener el radio fijo, cada flanco se divide en $Q$ bloques contiguos de $9k$ capas. En ausencia de corte neutro, (3) da masa al menos $Qk^2/256\ge6000r^2$. No hay que sumar reservas de intervalos solapados. Se usa el mínimo de la sección 1 para asignar las unidades.

`Alder.criterion` prueba la equivalencia en ambas direcciones y `casesNine` y `casesTwelve` sus dos especializaciones principales. La necesidad de (1) usa el signo universal en (4) y entre cortes neutros. La suficiencia usa (2) en una palabra periódica y suma las desigualdades. Así queda identificada la obligación que falta sin suponer independencia entre tramos.

## 4. Cota inferior dentro de una alternancia

Sea $t=9$, $m\ge1$, $r\ge256m$. Definimos
$$
 X_j=2r+35(m-j)+13,\qquad Z_j=2r+35j,\qquad Y=23r-35m-6 .
$$
Tomamos $d=27r-9$, después $2r-12$, luego las $m$ filas
$$
 (X_j,\ Y,\ Z_j,\ X_j-12,\ Y-2,\ Z_j+23)
 \quad (0\le j<m),
$$
y terminamos con $X_m,d$. Los cuatro excesos exteriores son $d+2r-12,\ 2r-12+X_0,\ Z_m-12+X_m,\ d+X_m$. Los conteos exteriores valen uno. Los excesos de cada fila son
$$
 (4,16,4,2,25,2).
$$
Los conteos alternan estrictamente por debajo y por encima de $r$ en todas las filas. Cada suma de dos conteos vecinos es a lo sumo $2r$, incluidos los empalmes. Para verificarlo basta sustituir $X_j+Z_j=4r+35m+13$, $2r+48\le X_j$, $2r\le Z_j$ y $256m\le r$ en los techos. Por ejemplo,
$$
 \left\lceil\frac{X_j-12}2\right\rceil+
 \left\lceil\frac{Y-2}{25}\right\rceil
 \le\frac{2r+35m+2}{2}+\frac{23r-35m+16}{25}\le2r .
$$
El caso de $Z_j+23$ es más débil porque $Z_j+23\le2r+35m-12$. Las comparaciones completas se prueban en `Alder.rowScan`, `live` y `circle`. No hay cobros de contacto.

En cada fila se obtiene exactamente
$$
 \sum B_i=7r+18,\quad \sum D_i=6r-5,\quad \sum v_i=r+23 .
$$
Es `Alder.rowCost`. Cada fila tiene suma de anchuras $54r+23$. Las cuatro anchuras exteriores suman $58r-17$. El superávit de anchura en toda la vuelta es $23m+22r-17>0$. El saldo en las $6m$ capas interiores es $m(r+23)$, por lo que una cota uniforme de acumulación de orden menor que $r^2$ no puede valer en nueve. Más aún, para $14h\le m$, al quitar $h$ filas de cada extremo quedan demandas por
$$
 (m-2h)(7r+18)>m(6r-5).
$$
El ensanchamiento por $6h$ solo recupera las filas quitadas. Esto contradice (1) con ese radio, y por inclusión con cualquier radio menor. Tomando $m=14h$ se obtiene la cota anunciada. El margen en el corte es $286h$. En [`NoteCXII.allShort`](../checks/AuditWindows.lean) se elige una sola palabra para todos los radios permitidos. Una combinación de pagos por vecinos y un radio fijo para la deuda que queda tampoco puede pagar todas las demandas originales con unidades distintas a esa distancia. La obstrucción se limita a los saldos originales. Al corregirlos previamente por diferencias de un precio cambian $B$ y $D$.

## 5. Alcance y reproducción

El paquete de CXII contiene 24 módulos de Lean 4.37.1, 13 de ellos nuevos, las firmas y la auditoría de 57 consultas de axiomas. En la recompilación limpia, 56 dependen únicamente de `propext`, `Classical.choice` y `Quot.sound`, y una usa solo `propext`. Con Python 3 e intérprete POSIX, desde la carpeta `notes-112-114` ejecutar

~~~sh
set -e
python3 verify.py --export 112 nota-112
cd nota-112
sha256sum --quiet -c SHA256SUMS
sh reproduce119.sh
~~~

`controls119.py` calcula el radio mínimo de varios ejemplos por el mínimo cíclico de la sección 1 y comprueba que no se solapen las reservas asignadas. En la palabra de 122 capas de CI en $(12,10)$ resulta cinco. En las seis palabras con déficit de aquella nota no existe reparto. Son controles de ejemplos independientes de la demostración. El resultado de signo de CVIII para doce con diez sigue siendo híbrido. No se ha deducido el signo universal para nueve ni para los demás parámetros por esta vía, ni se han sustituido las partes aritméticas de las pruebas anteriores. No se recompila la reducción entre grafos y palabras.
