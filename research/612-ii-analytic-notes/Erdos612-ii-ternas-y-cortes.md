# Erdős 612(ii) · Ternas dominantes y cortes abiertos

**Ivaj · Sexta nota analítica · Borrador para revisión.** Investigación, redacción, formalización y comprobaciones asistidas por IA. Continuación de la [quinta nota](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/Erdos612-ii-potencial.md). Se emplean la reducción a palabras y el criterio de contacto de Ivaj. Las pruebas de esta nota son independientes de las superficies y las listas de certificados.

## Resultado y límite

Se demuestra una desigualdad para **todo el ciclo**, válida para cualquier multiplicador con $d=t(3r-1)\le 2r^2+3r$. En particular vale para $t=9$ desde $r=12$. La demostración usa desigualdades enteras, dos inducciones sobre cadenas alternas y un reparto explícito entre vecinos. Conserva el signo de las ternas dominantes, incluso cuando sus aportaciones favorecen la cota. Una segunda desigualdad paga los huecos entre bloques bajo condiciones locales en sus extremos. La constante de corte para $t=9$ y $r\ge16$ es **$14r+17$**, óptima para esa afirmación local.

Estos resultados **no prueban** que toda palabra tenga la media exigida. La suma de las ternas seleccionadas puede ser positiva aun en una palabra con superávit arbitrariamente grande. El argumento deja pendiente garantizar la compensación global entre bloques y huecos. No se reemplaza la verificación híbrida de la quinta nota ni se cambia la clasificación previa.

## 1. Alcance de la reducción

Para $r\ge2$, $t\ge1$ enteros y $d=t(3r-1)$, la cota de diámetro buscada en grafos finitos simples conexos sin $K_{2r+1}$ de grado mínimo **exactamente** $d$ es $|V|/(rt)+C$. El umbral de orden y la constante dependen de los parámetros y se eligen antes del grafo. Se usa la equivalencia previa con la versión para todos los órdenes, por ampliación de la constante.

Sean $a_i$ anchuras enteras positivas periódicas de periodo $N\ge1$ y

$$
u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil.
$$

Con $[v]_+=\max(0,v)$ se exige $k_i\le 2r$ y, para todo $i$,

$$
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
+[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i. \tag{1}
$$

El teorema previo `Scalar.width_iff` y `list_iff` dan la equivalencia entre fallo de la cota y existencia de una palabra así con $\sum a_i<rtN$. En la extracción pueden imponerse además las cotas de periodo del proyecto y $a_i\le2d$. En el sentido inverso, `Word.refute` admite cualquier palabra deficitaria con el criterio exacto. Una ventana aislada o las desigualdades de pares por sí solas no bastan para refutar la cota. Fuentes del commit de referencia en [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean), [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) y [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean). Esta nota formaliza de nuevo solo la parte escalar que necesita.

Escribamos $b_i=a_i-r u_i$ y $g_i=b_i/u_i$. De (1) se deduce $g_i+g_{i+1}\le0$. En efecto, para dos posiciones con datos $(x,p),(y,q)$, si $p\le q$ y el conteo de la primera es $m$, se tiene $x\le mp$ y $x+y-(2r-m)q\le mp$. Se multiplica la primera por $q-p$ y la segunda por $p$, y se suman. El orden inverso usa el otro contacto. Este paso se verifica en `Bridge.pairSmall`, donde los nombres de archivo se usan como referencias de lectura y el espacio de nombres Lean es `E612.Alternating`.

## 2. Desigualdad cíclica con signo

Llamamos alta a una posición con $b_i>0$ y baja a una con $b_i<0$. Un centro seleccionado es una posición alta con $u_i\ge u_{i-1}+u_{i+1}$. Denotemos el conjunto por $J$. Para un centro con excesos $(p,q,w)$ definimos

$$
\delta_i=b_{i-1}+b_i+b_{i+1}=q-t-r(p+q+w-3t).
$$

**Teorema.** Si $d\le 2r^2+3r$, entonces

$$
\boxed{(3r-1)(rtN-\sum_i a_i)=\sum_i b_i\le\sum_{i\in J}\delta_i.} \tag{2}
$$

La igualdad sigue de $\sum u_i=3\sum a_i-Nd$. Para la desigualdad bastan las ternas y las restricciones de pares. Los términos con $q=p+w$ siempre satisfacen $\delta_i\le0$ porque $x+z\le(p+w)(2r-y/q)$ para anchuras $(x,y,z)$. Incluirlos puede mejorar mucho la cota. Los módulos `Circle` y `Bridge` contienen `compression`, `signedContacts` y `nine`. La función `charge` se indexa por el **inicio** de la terna, una posición antes del centro.

### Cadenas y su saldo

En un tramo alterno representamos los excesos por

$$
L_0,H_0,L_1,H_1,\ldots,H_{k-1},L_k.
$$

Las anchuras son $X_j<rL_j$ y $A_j>rH_j$, respectivamente. Toda posición alta tiene dos vecinas bajas. El saldo de una cadena de excesos es $\Delta=\sum H_j-\sum L_j$, distinto de la suma de los $b_i$. En seis posiciones consecutivas de excesos $x,a,y,b,z,c$, empezando por una baja, la identidad $a_{i+3}-a_i=u_{i+2}-u_{i+1}$ y la integridad de los signos dan

$$
r(a-z)\le y-b-2,\qquad r(b-x)\le y-a-2,\qquad r(c-y)\le z-b-2. \tag{3}
$$

Aquí $a,b,c$ son excesos locales. Las anchuras de esas tres altas suman $d+y+z-b$, por lo que $r(a+b+c)+3\le d+y+z-b$.

**Lema de tres altas.** Siempre $a+b+c\le x+y+z$ o $a+b\le y$. Para verlo, si falla la primera desigualdad y $H=a+b+c$, entonces $(r-1)H\le d-6$, luego $H\le2r+4$. En particular $y,z\le2r+2$. Por (3) cada diferencia $a-z,b-x,c-y$ es a lo sumo uno. Si además falla la segunda desigualdad, una diferencia positiva entre las dos primeras exige $y\ge r+3$ y la alta correspondiente es al menos $r+3$. No pueden ser positivas ambas por la cota de $H$, ni puede serlo la tercera porque requeriría también $z\ge r+3$. Las otras dos son cero y $c=y$, imposible porque $H\ge2y+1$. Si solo la tercera es positiva, entonces $z\ge r+3$, $a=z$, $b=x$ y la segunda de (3) exige $y\ge a+2$. También es imposible. Es `three` junto con `mass` y `door`.

Una cadena de dos altas tiene saldo estrictamente negativo sumando las dos primeras desigualdades de (3). En una cadena de saldo positivo se pueden quitar del extremo derecho tres parejas baja-alta o dos, sin disminuir el saldo, aplicando el lema reflejado. En la alternativa de dos se quita además de la baja común otra baja, que aporta exceso positivo. La inducción da $\Delta\le H_0-L_0-L_1$. Por tanto, al empezar por la izquierda, la alternativa $H_0+H_1\le L_1$ queda excluida. Se pueden quitar siempre tres parejas por ese lado mientras haya tres altas. El resultado es

$$
\Delta>0\quad\Longrightarrow\quad
k=3j+1,\qquad H_{3s}-L_{3s}-L_{3s+1}\ge\Delta\quad(0\le s\le j). \tag{4}
$$

Se aplica a cualquier subcadena cerrada por dos bajas. Véanse `head`, `trim` y `residue` en `Alternating`.

### Extracción simultánea y reparto

Cuando $a\ge x+y$, la segunda desigualdad de (3) implica $b<x$ y la primera da $z\ge b+2$. Si existe la tercera alta, entonces $z\ge b+c$. En efecto, si $z<b+c$, la primera y tercera desigualdades sumadas dan $2r\le y+z-2b-4$, luego $a+c\ge 2r+8$. Pero $r(a+b+c)+3\le d+y+z-b$ y $d\le 2r^2+3r$ lo impiden. Esto prueba los dos lemas `guardTwo` y `guardThree`. También valen reflejados.

Retiremos todas las ternas seleccionadas en la cadena, sustituyendo sus excesos por cero. Dos altas seleccionadas no pueden estar a dos ni a cuatro posiciones físicas de distancia, por los lemas anteriores. Llamemos $D_j$ y $R_j$ a los excesos restantes en altas y bajas, respectivamente. Para todo $s\le t$ se tiene

$$
\sum_{j=s}^{t-1}D_j\le\sum_{j=s}^{t}R_j. \tag{5}
$$

Si hay una alta retirada en el interior, se divide allí. Si no se ha retirado ninguna posición del tramo, se aplica (4). Si la primera baja fue retirada por una terna anterior, la siguiente baja cubre las dos primeras altas por `guardThree`. Con una sola alta se usa `guardTwo` y la imposibilidad de que ambas bajas estuviesen retiradas. Para el extremo derecho se procede por reflexión. La inducción completa es `Remove.lean`, teorema `cuts`.

El reparto que convierte (5) en una desigualdad sobre anchuras es explícito. Definimos $C_0=0$ y $C_{j+1}=[C_j+D_j-R_j]_+$. Por (5), $C_j\le R_j$. Sean $h_j=g_{\rm alta}$ y $f_j=-g_{\rm baja}$, con $0\le h_j\le\min(f_j,f_{j+1})$. Entonces

$$
C_j f_j+D_j h_j-R_j f_j\le C_{j+1}f_{j+1}.
$$

Se suma y se usa $C_k\le R_k$. Las posiciones restantes tienen suma de $b_i$ no positiva. Las retiradas contribuyen exactamente las $\delta_i$ con sus signos. Lean trabaja con los cocientes multiplicados por un denominador entero común.

Para cerrar el ciclo se resta $\delta_i$ en cada centro seleccionado, dejando iguales las otras posiciones. Cualquier intervalo con ambos extremos de saldo $b\le0$ tiene suma modificada no positiva. Se parte entre dos posiciones consecutivas no positivas, o se aplica el resultado alterno si no hay tal par. Una posición de saldo nulo no puede ser vecina de una alta. Para cubrir incluso un ciclo totalmente alternante, se parte de una posición no positiva y se recorren $m$ vueltas más esa posición. Si la suma modificada entera por vuelta fuese positiva, $m=1-b_{\rm inicial}$ daría una contradicción. Así se obtiene (2) sin suponer que haya un corte favorable en el periodo. Véanse `Flow`, `Arc` y `Circle`.

## 3. Longitud y niveles altos

La estructura de (4) se puede precisar. En una cadena de $3j+1$ altas y $\Delta>0$ con $j\ge1$, se cumple

$$
r(\Delta+2j+4)<d. \tag{6}
$$

En efecto, al quitar tres parejas por la izquierda en (3), se conserva la siguiente alta $c$ como cantidad entrante en la cuenta del bloque siguiente. Más precisamente, sea $s$ el exceso de la alta inmediatamente anterior al tramo. Al comienzo se usa $s=0$. En los bloques posteriores $s\ge1$, $s<y$ por `guardRear` aplicado al centro $a$ y $r(a+s)+2\le d+x$ por la terna entre las altas. La primera desigualdad de (3) da $a-z\le y-2$ en el primer bloque. En los posteriores da $a-z+s\le y-1$. Si $a-z\ge y-s$, entonces $r(y-s)\le y-b-2$, por lo que $s\ge r+2$. Como $a>x+y$, esto contradice $r(a+s)+2\le d+x$. En todos los bloques $b<x$. Por ello, si $\Delta'$ es el saldo del tramo restante, $\Delta+s+2\le\Delta'+c$, con una unidad adicional en el primer bloque. Al quedar una alta se usa $r(\Delta+s+3)<d$, consecuencia de las dos cotas de entrada y $\Delta=a-x-y$. Esto prueba (6). En $t=9$ se deduce $j\le10$, es decir, **a lo sumo 31 altas**.

Además, si todas las altas tienen $a_i/u_i\ge4r/3$ y todas las bajas $a_i/u_i\le2r/3$, un saldo positivo solo es posible para una alta aislada. Basta reducir por (4) a cuatro altas. Escribamos la cadena como $x,a,y,b,z,c,w,e,v$ en excesos. Las dos altas extremas son dominantes, luego $b<x$ y $c<v$. Por las ecuaciones de ternas, la suma de sus dos anchuras extremas altas es dos veces la anchura de la baja $z$, más $y+w-b-c$. Así

$$
4r(a+e-z)\le3(y+w-b-c).
$$

El saldo positivo exigiría $a+e-z>y+w$, imposible. Véanse `lengthBound`, `length9` y `highLevel` en `Length.lean`. Estos resultados acotan subintervalos de saldo de **excesos** positivo, sin imponer una cota de longitud a la palabra entera.

## 4. Cuánto paga una baja en un extremo abierto

Consideremos los datos consecutivos $(x,y,z)$ con excesos $(p,q,w)$, donde $x>rp$, $y<rq$. Sea $m=\lceil y/q\rceil$. La cantidad local que queremos hacer no positiva es

$$
E=[x-rp]_++y-rq+[z-rw]_+.
$$

Sea $K$ la suma de los excesos de los vecinos altos de $y$. Por el contacto de $y$ y la ecuación de la terna,

$$
E\le(r-m)(K-q),\qquad E\le d+q-r(K+q). \tag{7}
$$

La primera se obtiene conservando en (1) solo los vecinos altos y usando la cota inferior afín para sus partes positivas. En la segunda se omiten las anchuras de los vecinos inactivos, siempre no negativas. Por ello $E>0$ obliga a

$$
m<r,\quad K\ge q+1,\quad (2r-1)q+r<d,\quad y\le(r-1)q.
$$

En particular, una baja de anchura al menos $13r-12$ con $t=9,r\ge16$ paga a ambos vecinos. El paso siguiente aprovecha también el valor de $p$.

Definamos $S=d+p-y$, la suma de la anchura $x$ y la anterior a $x$. Sean

$$
F=\left\lfloor\frac{d-r-1}{2r-1}\right\rfloor,\qquad G=\lfloor4t/3\rfloor .
$$

**Corte orientado.** Si $F<t+r$, entonces

$$
S\le d-\max\{(r-2)F,(r-1)G\}\quad\Longrightarrow\quad E\le0. \tag{8}
$$

Supongamos que $E>0$. Por (7), $q\le F$. Como $y\ge p+(r-1)G$, resulta $q>G$. Además $y\ge p+(r-2)F\ge p+(r-2)q$, luego $m=r-1$ y $p\le q$. Así, $K>q$ obliga a que también el otro vecino sea alto, de modo que $K=p+w$. Como $q-t<r$, la segunda desigualdad de (7) implica $K+q\le3t$. Ahora $E=d+q-r(K+q)\ge q-t$, mientras que la primera da $E\le K-q\le3t-2q$. Esto exigiría $3q\le4t$, contradicción.

En particular, para $r\ge8$, sustituyendo las constantes directamente en (8), las mayores sumas seguras para la **implicación local orientada** son

| $t$ | $F$ | $G$ | Mayor $S$ garantizado |
|---|---:|---:|---|
| 9 | 13 | 12 | $\min(14r+17,15r+3)$ |
| 10 | 14 | 13 | $\min(16r+18,17r+3)$ |
| 11 | 16 | 14 | $\min(17r+21,19r+3)$ |

Las expresiones son consecuencias de dos desigualdades simbólicas. La condición cuadrática sobre $d$ solo se necesita para la reducción cíclica y los huecos. La cota (8) es local e independiente de ella. Véanse `squeeze`, `shortage`, `exactWide`, `cutNine` y `angular`, junto con las tres especializaciones `oriented9`, `oriented10` y `oriented11`.

### Optimalidad local

Para cada una de las dos ramas hay una construcción con $E>0$ una unidad por encima de su cota. Se emplea la palabra de siete posiciones

$$
(2d,L,x,y,z,R,2d),\qquad L=z+p-q,\quad R=x+w-q.
$$

* Para la rama $F$, ponemos $q=F$, $p=q+1$, $x=(r+1)p$, $y=(r-1)q$, $z=d-r-1-(2r-1)q$ y $w=z$. Se tiene $z=3,r+3,4$ para $t=9,10,11$, respectivamente. Luego $S=d-(r-2)F+1$ y $E=1$. Ya el par $x,y$ aporta una unidad.
* Para la rama $G$, ponemos $q=G$, $p=1$, $w=3t-q-1$, $x=r+1$, $y=(r-1)q$ y $z=rw+2q-t-1$. Se tiene $S=d-(r-1)G+1$ y $E=q-t>0$.

En ambos casos $x+y+z=d+q$, y los excesos en $x,y,z$ son $p,q,w$. En las tres especializaciones, para $r\ge8$, $L,R$ son positivos y a lo sumo $2d$, y sus excesos son mayores que sus anchuras por la vecindad de $2d$. Sus conteos valen uno. Las posiciones de anchura $2d$ tienen excesos mayores que $2d$ y conteos uno. En el interior los conteos son $(r+1,r-1,1)$ para $F$ y $(r+1,r-1,r+1)$ para $G$, pues $0<2q-t-1\le w$ en esta última. Los conteos adyacentes suman a lo sumo $2r$, lo que anula todas las partes positivas de (1). Estas familias son admisibles y tienen superávit global por las dos posiciones de anchura $2d$. Prueban la optimalidad local de la afirmación sobre $E$. En la segunda rama, un corte opuesto más caro puede impedir usar el mismo ejemplo para probar optimalidad bilateral.

Para $t=10$ las dos expresiones del corte se cruzan en $r=15$. El cambio de pendiente da una distinción entre tipos de contacto. No explica la excepción $r=12$, donde la primera nota había aislado un patrón particular de nueve ternas. La fórmula local se aplica a ambos lados de esa excepción.

## 5. Huecos entre bloques para nueve

Supongamos $r\ge16$, $t=9$. Definimos $\chi_i=\delta_i$ si $i\in J$ y $\chi_i=0$ en otro caso. Entonces

$$
\boxed{\chi_i>0\quad\Longleftrightarrow\quad q\ge14,\quad p+q+w\le27.} \tag{9}
$$

Para $p+w\le q$ la suma de las desigualdades de pares da $d+q\le2rq$ y $q\ge14$. Si $p+q+w\le27$ y $q\ge14$, tenemos $p+w<q$ y $\delta_i>0$. De $y\le rq$ se seguiría por los pares
$\delta_i\le (1-(p+w)/q)(y-rq)\le0$.
Para la recíproca, con $p+q+w=28+e$, $e\ge0$, la positividad exigiría $q\ge r+10+re$. Pero la positividad de las anchuras a ambos lados de la terna da $x+z\ge 2q-p-w+2$ y $y\ge rq+1$. Por tanto $(r+2)q\le 27r+16+e$, incompatible ya para $r=16$ y para todo $r\ge16$. Esta equivalencia es `Critical.critical`.

**Teorema de los dos cortes.** Sea $[s,t']$ un intervalo de al menos dos posiciones. Supongamos que en su interior estricto no hay centros de (9). Si $b_s>0$ pedimos $a_{s-1}+a_s\le14r+17$, y si $b_{t'}>0$ pedimos $a_{t'}+a_{t'+1}\le14r+17$. Entonces
$$
\sum_{i=s}^{t'} b_i\le0. \tag{10}
$$

Con los dos extremos no positivos basta el argumento de intervalos de (2), pues en el interior $b_i\le b_i-\chi_i$. Si el primero es alto, la posición siguiente es baja y (8) permite retirar el primer par y también la tercera posición si es alta. El tramo restante empieza en una posición no positiva. Se aplica lo mismo al final. Para dos o tres posiciones basta una de las desigualdades de extremo cuando hay un extremo alto. Las coincidencias en intervalos cortos están incluidas en la inducción de `Wide.lean`. Los módulos `OpenNine` y `Bridge` verifican `twoCuts` y `stripGap`, este último directamente desde (1). Por periodicidad se puede desplazar el intervalo para que los índices naturales anteriores existan.

La suma máxima de (10) en cada corte es óptima. En la primera construcción de siete posiciones para $t=9$, el hueco $x,y$ tiene suma de saldos uno, su extremo final es bajo, carece de interior y $L+x=14r+18$. También $y=13r-13$, una unidad por debajo de la cota de anchura anterior.

Se pueden agrupar ternas en bloques disjuntos con mezclas arbitrarias. Si todos los huecos cumplen (10), los huecos de una posición tienen $b_i\le0$ y la suma de los saldos de los bloques es no positiva, la palabra queda pagada. Dentro de un bloque de ternas consecutivas disjuntas la suma es exactamente $\sum(q-9-r(p+q+w-27))$. El control pendiente es encontrar siempre bloques con ese presupuesto, o cargar a los huecos parte de su superávit real. Por sí sola, (10) garantiza cero. La cota se mantiene aunque los centros con $\chi_i\le0$ se mezclen en cualquier orden en el interior del hueco.

## 6. Pruebas de alcance y obstáculo restante

Los controles emplean enteros y verifican todos los contactos con vuelta al origen.

* La [palabra de 2446 capas](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/examples6.py) de la quinta nota, con $r=500,t=9$, da $164\,052$ si se cuentan solo centros estrictos $q>p+w$. Al incluir la igualdad, (2) selecciona 776 centros con suma **$-55\,728$**. El criterio la paga sin superficie. La suma real de los $b_i$ es $-60\,748\,474$.
* La [palabra anterior de 79 capas](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/check_612_arcs.py) de $r=16,t=10$ tiene déficit de anchuras uno. La suma real de los $b_i$ vale $47$, la de las diez ternas seleccionadas $234$. La diferencia de 187 no basta para pagarla. El teorema cíclico es compatible con este periodo negativo.

Hay un obstáculo uniforme incluso para nueve. Para todo $r\ge16$ tomemos

$$
(2d,\ 1,\ 12,\ d-8,\ 12,\ 1),\qquad d=27r-9.
$$

Los excesos son $(d+2,d+13,5,16,5,d+13)$. Los conteos de las posiciones de anchura $12$ son tres y el central es $\lceil(d-8)/16\rceil\le2r-3$. Los restantes son a lo sumo dos. Cada par de conteos suma a lo sumo $2r$, de modo que se cumplen los contactos. El único centro seleccionado es el de exceso $16$ y su terna aporta **$r+7>0$**. El superávit de anchuras de la palabra es $d$. En particular es falsa la tesis de que el lado derecho de (2) deba ser no positivo para toda palabra admisible de nueve. Tomando solo esa terna como bloque, los dos cortes externos son pequeños y el hueco tiene extremos de saldo negativo. Si se reemplaza su saldo por cero se pierde el pago.

Esta última familia no descarta un reparto que conserve reservas cuantitativas. Para un hueco de al menos seis posiciones cuyos dos extremos sean altos, el argumento de (10) permite conservar como cota superior la suma de los dos $E$ reales de sus extremos. Las dos retiradas son disjuntas, y el interior restante tiene extremos no positivos si no está vacío. Con un solo extremo alto se conserva su $E$. Cuando ambos extremos son bajos hay que explotar la holgura del reparto (5) o elegir otros bloques. Esta observación se deduce en papel del argumento de retirada.

Las nuevas desigualdades no eliminan la dependencia de certificados de la clasificación positiva. Ni siquiera para $16\le r<700$ y $t=9$ se ha demostrado que (2) y (10) admitan siempre una compensación suficiente. La prueba desde 700 sigue siendo la híbrida de la quinta nota. Los demás multiplicadores solo heredan los resultados en sus dominios, y no se presupone monotonía en $t$.

## 7. Alcance formal y reproducción

El paquete contiene **13 módulos de demostración**, un archivo de auditoría con 30 consultas de axiomas, el verificador de ejemplos y las salidas de referencia. Solo se importan `Std` y los módulos de la nota. La auditoría de Lean 4.37.1 devuelve únicamente `propext`, `Classical.choice` y `Quot.sound`. No se introduce como hipótesis un catálogo de casos.

* `Alternating`, `Guard`, `Remove` y `Flow` prueban (3)–(5), el reparto y la suma con signo para cadenas. `Arc`, `Circle` y `Bridge` prueban (2) para el ciclo, incluyendo el paso desde los contactos.
* `Length` prueba (6), la cota de 31 y el caso de niveles altos. `Wide` demuestra el criterio de retirada de uno o dos extremos y un umbral auxiliar que usa solo pares. `ExactCut`, `Angular` y `OpenNine` dan las desigualdades de contacto, (7)–(8) y la aplicación a nueve. `Critical` prueba (9) y `Bridge.stripGap` prueba (10) con la condición equivalente sobre las contribuciones interiores.
* La comprobación universal de las familias de siete y seis posiciones se argumenta en esta nota. `controls7.py` comprueba instancias concretas y los dos controles históricos. El código de ejemplos y sus resultados no intervienen en las demostraciones Lean. La equivalencia con grafos se cita del proyecto anterior. No se ha ejecutado la compilación global.

Desde el directorio descomprimido con Lean 4.37.1 y Python 3 disponibles, ejecutar en una terminal POSIX

```sh
sha256sum -c SHA256SUMS
sh reproduce7.sh
```

El script usa una carpeta temporal limpia para los objetos Lean y compara la auditoría y los controles con las referencias incluidas. No necesita conexión a red ni el repositorio global.
