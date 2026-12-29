# Erdős 612(ii) · Nueve desde el rango mil por propagación en las rectas de contacto

**Ivaj · Nota XLI.** Investigación, cálculo, programación y exposición con asistencia de IA. Se empleó optimización numérica para el descubrimiento de las fórmulas. El argumento utiliza exclusivamente fórmulas explícitas y aritmética exacta de sus coeficientes. Las operaciones finitas y el alcance de Lean se detallan en la sección 9.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 41`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 41 --export nota-41` y entre en `nota-41`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

Esta nota modifica los precios interior y exterior de XXXIX. La nueva construcción interior usa las regiones delimitadas por las propias desigualdades de contacto. El control de los gradientes se realiza mediante una desigualdad invariante que incluye los vértices de entrada. En el borde permitimos un precio negativo y lo limitamos por abajo mediante la reserva del corte opuesto.

## 1. Resultado

Sean $r\ge1000$, $d=27r-9$ y $n>0$. Consideremos dos sucesiones de enteros positivos $a_i,u_i$ de periodo común $n$, con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad
 k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Aquí $[v]_+=\max(0,v)$. Entonces
$$
 \boxed{\sum_{i=0}^{n-1}a_i\ge9rn.}
$$
La palabra constante $a_i=9r$ da igualdad. La cadena de equivalencias previa de Ivaj, citada en XXX (`Scalar.width_iff`, `list_iff` y `Word.refute`), lleva este resultado a la cota eventual de diámetro $|V|/(9r)+O_r(1)$ en grafos finitos simples conexos sin $K_{2r+1}$ de grado mínimo $27r-9$. Aquí se comienza en las condiciones escalares, usando el criterio de extracción de XXI. En particular la conclusión abarca las mezclas arbitrarias entre los pasos deficitarios, neutros y positivos.

**Alcance.** Se da una construcción común para todos estos rangos. Se construye el precio mediante una regla de propagación por las rectas de contacto y un límite exterior. El argumento no usa la clasificación v30, certificados por rango, la triangulación de V ni listas precalculadas de precios. Necesita cálculos racionales finitos para varias comparaciones entre funciones lineales por tramos. Por ello es una prueba uniforme con esa parte aritmética asistida, que no satisface todavía la exigencia más fuerte de una demostración corta puramente analítica de la clasificación entera. El umbral de esta nota es suficiente. El argumento híbrido de V ya llegaba a un rango inferior con un método distinto.

## 2. Cadenas, unidades y transporte

Una ventana $L,x,y,z,R$ tiene excesos $p,q,w$ en $x,y,z$. Se pasa del corte $(x,L)$ al corte $(R,z)$. Con
$$
 m=p+q+w-27,\qquad \alpha=q-w,\qquad \beta=q-p,
$$
las igualdades y las condiciones de pareja son
$$
 R=x-\alpha,\quad z=L+\beta,\quad x+y+z=d+q,
 \qquad qx\le p(2rq-y),\qquad qz\le w(2rq-y).
$$
En efecto, para dos vecinos $i,j$, orientemos el par con $u_i\le u_j$. Si $a_j/u_j\le2r-k_i$, la suma de cocientes es a lo sumo $2r$. Si $a_j/u_j>2r-k_i$, el contacto en $i$ implica
$a_j/u_j-(2r-k_i)\le(k_i-a_i/u_i)u_i/u_j\le k_i-a_i/u_i$.

Un corte $(x,L)$ está marcado si
$$
 M(x,L)=\min(28r-18-2x-2L,\ 27r-9-2x-L,\ 27r-9-x-2L)>0 .
$$
Ponemos
$$
 \begin{aligned}
 D_x&=x-L,\qquad e=4(3r-1),\\
 H(x,L)&=\max(r[M(x,L)-30]_+,11r-12L)-4D_x .
 \end{aligned}
$$
Basta obtener una función antisimétrica $P$ tal que en los cortes marcados y pasos entre ellos
$$
 P(x,L)\le H(x,L),\qquad P(R,z)-P(x,L)\le em . \tag{1}
$$
Para fijar la normalización, en esta nota $H$ es el numerador de la reserva de XXXI. La extracción de XXI da en toda palabra deficitaria una cadena $X_0,\ldots,X_l$ con
$$
 H(X_0)+e\sum_i m_i+H(X_l^*)<0,\qquad (x,L)^*=(L,x).
$$
Esto contradice (1) por telescopado. El uso de la extracción completa desde los contactos y el pago conjunto de ambos flancos están en `Wave.lower` y `Wave.amortize`.

Tomemos $N=r+4$. En el segmento de la ventana usamos las coordenadas
$$
 A=(x-1-\lambda\alpha)/N,\qquad B=(L-1+\lambda\beta)/N,\qquad 0\le\lambda\le1.
$$
Por simetría y recorrido inverso bastará el sector
$$
 \mathcal D=\{(A,B):0\le B\le A,\ A+B\le14,\ 2A+B\le27\}.
$$
Para la ventana las coordenadas son no negativas y las dos últimas desigualdades estrictas. Buscamos una de las ramas del precio mediante una función $Z$ en $\mathcal D$. El precio final será nulo en la diagonal. Si un tramo afín de $Z$ tiene gradiente $(-c,-s)$, pedimos
$$
 c\alpha-s\beta\le m. \tag{2}
$$
Es exactamente la derivada de $NZ(A,B)$ respecto a $\lambda$.

## 3. Geometría y reducción de los cargos

De XXXI (`Mid.enough` y `Mid.below`) se tienen $q\ge7$, $q\ge14$ para $m\le0$, $q\ge12$ para $m=1$, y para $q=7,8,9,10$ las cotas inferiores respectivas de $p+w$ son $99,38,26,21$. La identidad de transporte da
$$
 N\{qA-p(A+B+2q-27)\}\le
 p(11-p-4(2q-27))-q-\lambda(q-p)(q+p-w).
$$
La segunda desigualdad se obtiene intercambiando $p,w$, $A,B$ y reemplazando $\lambda$ por $1-\lambda$. Definimos
$$
 E=2q-27,\qquad \epsilon(p,q,w)=
 \frac{[p(11-p-4E)-q+[(p-q)(q+p-w)]_+]_+}{1000}.
$$
Por tanto el paso solo actúa en
$$
 qA<p(A+B+E)+\epsilon(p,q,w),\qquad
 qB<w(A+B+E)+\epsilon(w,q,p). \tag{3}
$$
Cuando el numerador del error es positivo, $N>1000$ da la desigualdad estricta. Cuando es cero y el lado derecho de la estimación del transporte se anula en un extremo, basta usar el interior del segmento. En los casos que precisan (3) se descarta la anulación idéntica.

* Con $m\le0$, los dos errores son cero y hay estricta desigualdad hasta en los extremos, pues $E\ge1$, $q>p+w$ y $p(11-p-4E)-q\le p(7-p)-14\le-2$ para $p$ entero.
* Solo se usará (3) para $m>0$ si $7\le q\le13$. En ese caso la anulación idéntica exigiría $q=p(11-p-4E)$. Entonces $p\le q\le13$, pero $p(11-p-4E)\ge p(15-p)\ge14$, contradicción. Si el segmento está sobre $B=0$ necesariamente se tiene $p=q$ y $m>0$. Con $q\ge14$ se aplican las cotas globales de la sección 4 y con $q\le13$ el argumento anterior garantiza una vecindad relativa con (3) estricta. Así también en ese borde se puede usar un polígono de área positiva para verificar la derivada tangencial.
* Para $(p,q,w)=(14,13,1)$ se cumple además $B<1$. De $z=L-1$, $13z\le x+z-r-4$ y $x+L+9<14r$ se deduce $13L<13r-1$.

Para $m\le0$, eliminando una coordenada en (3) se obtiene
$$
 A<\frac{p(E+B)}{q-p},\qquad (q-p-w)A<pE,\qquad
 (q-p-w)(A+B)<(p+w)E . \tag{4}
$$
También $(q-p-w)B<wE$. En particular $A+B<13$ y para $m<0$ se tiene $3(A+B)<25$. Basta sustituir $p+w\le27-q$ o $26-q$ respectivamente y usar $(q-16)(6q-91)\ge0$ cuando sea necesario. Si $m<0$ y $A\ge6$ entonces $A<15/2$ y solo quedan las siete posibilidades
$$
 \boxed{(10,15,1),\ (9,15,2),\ (9,16,1),\ (8,16,2),\
          (8,17,1),\ (7,17,2),\ (7,18,1).} \tag{5}
$$
Todas tienen $m=-1$. Basta usar $6(q-p-w)<pE$ con $p+w\le26-q$. Primero se obtiene $2q^2-65q+519<0$, luego $q=15,16,17,18$. Sustituyendo estos cuatro valores se obtiene (5). Estas eliminaciones están en `Wave.seven` y `Wave.sumBound`.

## 4. Un criterio finito que controla excesos arbitrarios

Los precios que siguen se verifican con las siguientes cotas sobre el gradiente $(-c,-s)$,
$$
 -1/2\le c\le2/15,\qquad 0\le s\le7/10,\qquad c\le2s,\qquad 13c-s\le1. \tag{6}
$$
Para $m\ge1$ solo hace falta comprobar (2) en las posiciones (3) de los tipos
$$
 7\le q\le13,\quad 1\le m\le37,\quad
 m\ge m_q,\qquad (m_7,\dots,m_{13})=(79,19,8,4,2,1,1).
 \tag{7}
$$
En efecto, si $c+s\ge0$, a $m,q$ fijos la pendiente es a lo sumo $(q-1)c+(26+m-2q)s$ al poner $w=1$. Para $q\ge14$, restando $m$, es máxima en $q=14,m=1$, y se aplica (6). Para $q\le13,m\ge38$ se usa $12(2/15)+(12+m)7/10\le m$. Si $c+s<0$, ponemos $p=1$ y obtenemos $(2q-26-m)c-(q-1)s$. Es a lo sumo $m$ para $q\ge14$ y también para $q\ge7,m\ge38$. Estos argumentos están en `Wave.allHigh` y `Wave.allFar`.

En las extensiones de pendiente $c=-1/4$ y $0\le s\le1/2$ se cumple (2) automáticamente para todo $m\ge1$. En las dos estimaciones anteriores se usan, respectivamente, $2m+5q\ge53$ y $3m+2q\ge26$, que resultan de las cotas de $m_q$. Para $m=0$ basta la positividad de $\alpha,\beta$. Véase `Wave.cheapWing`.

## 5. El puente para $6\le A\le15/2$

Definimos tres funciones de la posición
$$
 J=\tfrac8{11}[A-\tfrac92-\tfrac32B]_+,\qquad
 K=[A+5-15B]_+,\qquad T=[A+3-14B]_+.
$$
Para cada terna de parámetros $(c,s,y_0)$ definimos
$$
 h=\tfrac8{11}(s+3c/2),\quad
 s_2=\tfrac18(1+19h/4),\quad c_2=(7s_2-1)/15,\quad
 s_3=(14c_2+s_2+1)/6,\quad c_3=(5s_3-1)/14,
$$
$$
 F_{c,s,y_0}=y_0-c(A-6-J)-s(B-3/2+J/4)
      +(h/4-c_2)K+(c_2-c_3)T .
$$
Usamos los tres juegos de parámetros
$$
 \begin{array}{ccc}
 c&s&y_0\\
 (6s-1)/13&203/880&7193/10000-6c-3s/2\\
 -12/1000&141/1000&2247/10000\\
 -20/1000&90/1000&2082/10000 .
 \end{array}
$$
Todos los decimales que siguen son racionales exactos. Sea
$$
 F=\max\{1/20,\;0.9500-(2A+13B)/37,\; F_1,F_2,F_3\}. \tag{8}
$$
Los subíndices señalan los tres juegos anteriores. El plano de denominador 37 tiene igualdad en (2) para $(12,14,1),(14,13,1),(10,15,1)$, que poseen tres saldos distintos. Por eso una misma función puede pagar mezclas muy largas con esos tres pasos.

La razón para las otras fórmulas se ve en el orden de las fronteras. Cuando $J>0$, el primer movimiento lleva a $A=4.5+1.5B$ a velocidad $(-4,1)$, la del paso neutro $(11,14,2)$ dividida por tres. Al activarse $J$, los coeficientes pasan a $(h/4,h)$. El primer juego de parámetros da $h=1/5$ y paga con igualdad tanto el neutro como la pérdida $(8,17,1)$. Al cruzar $A=15B-5$ se debe admitir la pérdida $(9,16,1)$. La continuidad tangencial y el pago exacto exigen $15c_2+s_2=19h/4$ y $15c_2-7s_2=-1$. Se procede igual al cruzar $A=14B-3$ con $(10,15,1)$. Las fórmulas de $s_2,c_2,s_3,c_3$ salen de estas cuatro igualdades. En la zona de $A\ge6$ se activan en ese orden al bajar $B$. La validación completa incluye los otros pasos de (5), los neutros y (7).

## 6. Límite exterior de la reserva

La función $U$ se obtiene mediante proyecciones por direcciones neutras y una corrección en la dirección de los pasos positivos. Partiendo de $(A,B)$, se pone
$$
 b=\min(B,1),\qquad
 u=A+4(B-b)-\tfrac54[B-2]_+-\tfrac34[B-3]_+-\tfrac12[B-4]_+ ,
$$
$$
 x=u-3\min(1,[B-1]_+,[(u-8)/7]_+),\qquad
 b'=\min(b,(x+4b+1)/17),\qquad x'=x+4(b-b').
$$
El término que contiene $u-8$ es importante para las ternas $(14,12,2)$ y $(16,11,2)$ cerca de $B=1$. Sin él, la proyección demasiado inclinada puede cobrar una cantidad superior al saldo.

A partir de $(x',b')$, aplicamos en este orden los tres operadores
$$
 \mathcal P_{\rho,f,g}(x,b)=(I-\rho v,v),\qquad
 I=x+\rho b,\qquad v=\min(b,[(I-f)/(\rho+g)]_+),
$$
$$
 (\rho,f,g)=(13/2,6,6),\ (7/2,33/4,11/4),\ (5/2,25/3,5/3).
$$
Las tres rectas de parada $x=f+gb$ provienen del límite en (4) para las ternas neutras con $w=1$, $q=14,15,16$. En el punto final $(Y,b_0)$, ponemos $H_0=Y+13b_0$ y
$$
 a=\frac{2/31-0.0416}{2.52},\qquad b_*=\frac{(2/37)/0.76-0.0416}{2.52},\qquad
 c_*=\frac2{19}-0.08 ,
$$
$$
 \begin{aligned}
 W(H_0)={}&a[13.49-H_0]_++(b_*-a)[12.12-H_0]_+\\
     &+(c_*-b_*)[10.67-H_0]_+-c_*[9.5-H_0]_+,\\
 U(A,B)={}&(27-2Y-b_0)/25+W(H_0).
 \end{aligned} \tag{9}
$$
Antes de la corrección, la pendiente de $(27-2A-B)/25$ es $(27+m-3w)/25\le m$ para $m>0$. Con $m=w=1$ hay igualdad. El movimiento $(-13,1)$ de $(13,14,1)$ deja invariante $A+13B$. Así se explica la variable de la corrección. Su última truncación permite pagar la transición con la proyección de razón $5/2$.

Sea $\Delta=\min(28-2A-2B,27-2A-B)$. Tenemos $19U\le\Delta$, y $22U\le\Delta$ si $\Delta\le6/5$. En efecto, en todos los movimientos se aumenta la primera coordenada al menos tanto como se disminuye la segunda. Para el primer recorte, la parte que recorre $1\le B\le2$ consume como mínimo una unidad de la primera coordenada por unidad de la segunda. En consecuencia $27-2Y-b_0\le\Delta$ porque $b_0\le1$. Y $W(H_0)\le c_*[13.5-H_0]_+$. Si $H_0<13.5$ se usa $13.5-H_0\le(27-2Y-b_0)/2$ junto con $1/25+c_*/2=1/19$. En el resto de la región basta $W=0$ y $\Delta\ge0$. Si $\Delta\le6/5$, entonces $H_0\ge13.5-\Delta/2\ge12.9$. Solo el primer término de $W$ puede contribuir, y $a<1/100$ implica $U\le(1/25+1/200)\Delta\le\Delta/22$.

### Aritmética del puente y del límite

Las siguientes son las comparaciones de las fórmulas (8) y (9).

* $U$ cumple (6) y (2) para $m\ge0$. Se anula o es negativa en la diagonal para $A=B\ge6$.
* $F$ cumple (6), $0\le s\le1/2$ y (2) en su sector para todos los pasos.
* En la zona de pérdida de (5), $6\le A\le15/2$, se tiene
$$
 U-F\ \ge\ \frac{460283}{38192000}>\frac3{250}. \tag{10}
$$
La cota indicada corresponde a la clausura de la región para $(10,15,1)$ en $(A,B)=(80/11,7/11)$.

Damos el procedimiento exacto para estas operaciones sobre rectas. Se corta el cuadrilátero de vértices $(0,0),(27/2,0),(13,1),(7,7)$ con cada mínimo y máximo siguiendo el orden de las fórmulas. Al cortar un lado $u,v$ con la recta de una función afín $L$ de signos opuestos en sus extremos, se inserta el vértice $(L(u)v-L(v)u)/(L(u)-L(v))$. Se obtienen 68 polígonos para $U$ y 14 para $F$, sin contar áreas nulas. Para cada uno, si falla una pendiente, se intersecta con los dos semiplanos de (3), y también con $B\le1$ cuando corresponde. Se usan los pasos (7), los neutros $14\le q\le25$, y para $F$ también las pérdidas $p+q+w<27,\ q\ge14$. Las 669 intersecciones necesarias para $U$ y 245 para $F$ tienen área cero o son vacías. La estricta desigualdad en (3) en el interior del paso justifica descartar las áreas nulas. Para (10) se intersectan ambos polígonos y los semiplanos de pérdida, tomando el mínimo en los vértices. Los puntos de las fronteras se tratan por continuidad desde la zona estricta. El control `controls47.py` usa `roof`, `bridge`, `inspect` y `gaps` y comprueba además las áreas totales.

## 7. Transporte interior por rectas de contacto

Damos una construcción que determina las pendientes interiores sin escoger un conjunto discreto de pendientes. El argumento general para la conservación de las pendientes precede a las dos comparaciones de valores con $F$ y $U$, que aquí se hacen con aritmética racional.

Para cada $14\le q\le25$, $1\le w\le p$, $k=27-p-q-w\ge0$, ponemos
$$
 \alpha=q-w,\quad \beta=q-p,\quad E=2q-27,\quad
 l=\frac{pE}{q-p-w},\qquad b=\frac{\beta/2-k}{\alpha}.
$$
Se tienen $\alpha,\beta>0$. Llamaremos admisible en una posición a esta dirección si satisface (3) con error cero. No se requiere que exista una ventana entera en ella. Definimos
$$
 C(A)=\min\big(\{1/13\}\cup\{b:A<l\}\big).
$$
La función es no decreciente. Por (4) toda dirección admisible cumple $C\le b$.

En el triángulo $0\le B\le A\le6$ cortamos por las dos rectas de igualdad en (3) para estas direcciones y por las verticales de salto de $C$. En una celda abierta resultante, con direcciones admisibles $\mathcal A$, la frontera de las pendientes es
$$
 s=f(c)=\max\big(\{0,c\}\cup\{(k+\alpha c)/\beta:(p,q,w)\in\mathcal A\}\big),
 \qquad c\le C .
$$
Se prolonga por la semirrecta vertical $c=C,\ s\ge f(C)$. Es una curva poligonal no decreciente en las dos coordenadas. En particular $f(C)\le1/2$. La condición para un gradiente $(-c,-s)$ de la función interior es $c\le C,\ s\ge f(c)$ y
$$
 \boxed{10c+4s\ge-3,\qquad s\le1/2.}\tag{11}
$$
De aquí se deducen $-1/2\le c\le1/13$ y $s\ge\max(0,c)$, y por tanto (6). La desigualdad de paso para los tipos admisibles está incluida en la fórmula de $f$. Si $w>p$, la estricta desigualdad para $A$ y $B\le A$ permite reemplazar $w$ por $p$. El margen aumenta en $(1+c)(w-p)$ al volver a $w$. Más generalmente, el margen es no decreciente en $p,w$ por $s\le1$ y $c\ge-1$, como en `Wave.dominates`.

### Regla de propagación

Iniciamos con valor cero en la diagonal. Recorremos las celdas al aumentar $A$ y disminuir $B$. Todos los lados interiores tienen ambas coordenadas crecientes al recorrerlos en la orientación adecuada, salvo las verticales, para las que solo crece $B$. La cadena de entrada de una celda consta de sus lados superiores e izquierdos y la de salida de los inferiores y derechos. El orden no tiene ciclos, pues cada recta se cruza siempre pasando al mismo semiplano y se cambia el signo de una de ellas en cada cruce. Si hay coincidencias de rectas se tratan como una sola frontera.

En la cadena de entrada se conoce una función continua $g$ lineal por tramos. Sea $\mathcal V$ el conjunto de vértices de la frontera de pendientes de la celda, incluido $(C,f(C))$. Para $x,y\ge0$ escribimos
$$
 H(x,y)=\min_{(c,s)\in\mathcal V}(-cx+sy).
$$
Para toda la celda y su frontera, definimos
$$
 R(A,B)=\max_{\substack{(a,b)\ \text{en la entrada}\\ a\le A,\ b\ge B}}
 \big(g(a,b)+H(A-a,b-B)\big). \tag{12}
$$
Hay siempre puntos de entrada factibles. El máximo existe por compacidad. Sobre la entrada se recupera $g$, ya que solo puede haber otro punto comparable si está en la misma vertical, y allí $g$ es no creciente con $B$ y $H(0,y)=0$. La afirmación sobre la pendiente vertical se obtiene por inducción a continuación. La expresión (12) es continua. En efecto, para puntos interiores los extremos del subintervalo admisible se obtienen cortando por la horizontal y la vertical del punto y varían continuamente, salvo la posible adición de un tramo vertical a la entrada. En ese caso su extremo inferior factible ya da el máximo sobre el tramo cuando $a=A$. En la propia vertical izquierda se puede aproximar el punto de entrada con la misma ordenada. En extremos de las cadenas se aplica el mismo argumento por un solo lado.

Explicamos cómo se calcula (12) sin optimización continua. En un tramo de la entrada con vector $(u,v)$ hacia coordenadas mayores, $u,v\ge0$, $u+v>0$, sea $-h$ el incremento de $g$. Buscamos la intersección
$$
 uc+vs=h
$$
con la frontera de pendientes, tomando el mayor $c$ en caso de empate. Para un lado vertical se tiene $h\ge0$. Para los otros lados $u,v>0$. Existe por las dos semirrectas extremas.

Sean $T_i=(a_i,b_i)$ los dos extremos del tramo. Si algún punto es factible, el máximo restringido al tramo es el mínimo, sobre los vértices y la intersección recién descrita, de
$$
 \max_{i=0,1}\{g(T_i)+ca_i+sb_i\}-cA-sB .
$$
En efecto, se maximiza una altura $z$ sobre el parámetro lineal del tramo, con $z$ acotada por las formas de $\mathcal V$ y por las dos condiciones de factibilidad del punto. La dualidad elemental de programación lineal da como pendientes duales las combinaciones convexas de $\mathcal V$ más los dos rayos $(-1,0),(0,1)$, estos últimos por las dos condiciones de factibilidad. La función a minimizar es el máximo de las dos formas escritas. En cada lado de la recta de empate el mínimo finito se alcanza en un vértice del semipolígono correspondiente. Si hay un tramo de empate sobre la semirrecta horizontal, su extremo derecho sirve porque $A\ge a_i$ para el tramo vertical factible. Esto demuestra la fórmula. Un tramo es factible cuando $a_0\le A,\ b_1\ge B$, pues la cadena de entrada está por encima o a la izquierda del punto de la celda. Así se obtienen expresiones afines por tramos para $R$. También $R\ge0$, tomando en la entrada un punto con $a=A$ y usando $H(0,y)=0$.

### Conservación de las pendientes

Comprobamos primero cada intersección proyectada desde un tramo de entrada. El argumento cubre los lados con muchos tramos de $g$.

* En la diagonal se tiene $c+s=0$. Como $s\le1/2$ siempre que $s=f(c)$, basta examinar la vertical $c=C$. Allí $s=-C\le9/26$. En ambos casos (11) se cumple.
* En cualquier celda $C\ge-9/26$. Si $C<-3/10$, la expresión de $b$ da necesariamente $q=14,w=1,p\le2$ en un tipo que fija $C$, por lo que $A<2/11$. Entonces $(3,14,3)$ es admisible y $s\ge c+7/11$. En particular todo punto con $c=C$ cumple $10c+4s\ge-3$. Estos cálculos vienen de $13(\beta-2k)+9\alpha\ge0$ y $5(\beta-2k)+3\alpha<0$ para el segundo caso, y se verifican en `Wave.lowStop`, `Wave.smallStop` y `Wave.stopEdge`.
* En un salto vertical de $C$ la pendiente $s$ queda fija. El nuevo $c$ es el mayor admisible con ese $s$, de modo que no disminuye. El único caso de una porción horizontal de la frontera de pendientes es $s=0$. Tomamos también allí el mayor $c$.
* En la frontera $(q-p)A=p(B+E)$ se retiran restricciones. Sea $(a,b)$ la pendiente entrante y $(c,s)$ la nueva. Se cumple $c\ge a$, $s\le b$ y $p(c-a)=(q-p)(b-s)$. Si el cambio es estricto, una restricción retirada estaba activa en $(a,b)$, pues los gradientes entrantes están en su propia frontera de pendientes. Si $2p\le5(q-p)$ entonces $10c+4s\ge10a+4b$. En el caso restante $10k\le3(q-w)$ por la integridad y las cotas sobre $p,q,w$. Como $\alpha a-\beta b=-k$ y $b\ge0$, se tiene $a\ge-3/10$. Esto también da (11). Véase `Wave.exitLeft`.
* En $(q-w)B=w(A+E)$ entran restricciones y se cumple $c\le a$, $s\ge b$ y $(q-w)(c-a)=w(b-s)$. Si hay cambio estricto, una restricción añadida es activa, por lo que $s\le1/2$ debido a $c\le C$. Su índice cumple $p>w$ en el interior del sector, pues con $p=w$ la primera desigualdad ya falla sobre la recta cuando $A>B$. Si $5w\le2(q-w)$ se conserva la desigualdad inferior de (11). En caso contrario $10k\le3(q-w)$, que implica $c\ge-3/10$. Véanse `Wave.angle`, `Wave.enterRight` y `Wave.edgeFromRight`.

Resta justificar que los demás vértices de $\mathcal V$ que realmente dan un gradiente en (12) satisfacen los mismos límites. En un punto interior genérico, si el máximo se obtiene dentro de un tramo de entrada, la condición de máximo da precisamente la intersección calculada arriba. Esto incluye el caso $a=A$ o $b=B$ mediante los rayos de la frontera dual. Si el máximo se obtiene en un extremo común de dos tramos de entrada y no hay empate de formas, la pendiente $(c,s)$ satisface
$$
 u_-c+v_-s\ge h_-,\qquad u_+c+v_+s\le h_+,
$$
por las derivadas laterales en el parámetro del punto de entrada. Para un punto interior genérico los extremos finales de la cadena no son factibles y no hay igualdad de coordenadas con un vértice fijo. Por monotonía de la frontera de pendientes, el vértice utilizado queda entre las dos intersecciones correspondientes en las dos coordenadas. En un empate sobre $s=0$ solo puede intervenir su extremo derecho, ya que $A-a>0$. Así se heredan (11) y $s\ge c$. Esta comparación está recogida en `Wave.vertex` y `Wave.interposed`. Los empates persistentes de formas afines tienen el mismo gradiente en cualquier abierto donde coincidan. Las derivadas tangenciales en los lados se obtienen por continuidad desde una pieza incidente. Esto termina la inducción y justifica la construcción en cualquier número de celdas.

### Comparaciones de valores

Ponemos $G(B)=R(6,B)$, prolongada por cero para $B>6$. Por integración horizontal, $R(A,B)\le G(B)+\int_A^6 C(u)\,du$. Las dos comparaciones que quedan son
$$
 \begin{aligned}
 U(A,B)&> G(B)+\int_A^6 C(u)\,du+3/250
       &&(B\le A\le6,\ 0\le B\le25/6),\\
 F(6,B)&>G(B)+3/10000 &&(0\le B\le6).
 \end{aligned}\tag{13}
$$
En el primer caso se cortan los polígonos de $U$ por los saltos de $C$ y los tramos de $G$. En cada región se toman los vértices. En el segundo se comparan los extremos de los tramos en $A=6$. El menor margen antes de las restas, multiplicado por $10^6$ y redondeado hacia abajo, es 18130 y 309 respectivamente. Estas son operaciones racionales finitas. La ejecución con `controls47.py` divide el triángulo en 2257 celdas y obtiene 83 tramos para $G$. El cálculo propaga únicamente valores sobre los lados mediante `fan`, `solve` y `propagate`. El número de regiones depende de las desigualdades de contacto y de los saltos de la función $C$, sin malla escogida ni datos almacenados de precios.

## 8. Precio completo

Para $A\ge B$, definimos $Q$ mediante
$$
 Q=\begin{cases}
 R(A,B),& A\le6,\\
 \min\{G(B)+(A-6)/4,\ F(A,B)\},&6\le A\le15/2,\\
 Q(15/2,B)+(A-15/2)/4,&A\ge15/2 .
 \end{cases}
$$
En la última fórmula el valor $Q(15/2,B)$ es el de la segunda línea. Está definido porque en esa región $B\le14-A\le6.5$. Para $B>6$ se prolonga $G$ por cero. Ahora ponemos
$$
 Z(A,B)=\min\{Q(A,B),U(A,B)-3/250\}.
$$
La función $Q$ es no negativa y continua por (13). En las pérdidas interiores $B\le25/6$ por (4) y la primera comparación de (13) da $Z=R$. Los gradientes de $R$ pagan toda dirección admisible y la dirección reflejada cuando haga falta. Una pérdida estricta en el interior no puede mantenerse sobre el nivel cero de $R$ durante un intervalo, pues la derivada tangencial sería a la vez cero y negativa. En las pérdidas del puente, (10) garantiza que $Z=Q$. El plano con término $(A-6)/4$ paga las siete pérdidas directamente por $\alpha\ge12,\ \beta>0$. Más allá de $A=15/2$ ya no hay pérdidas. Los tramos de crecimiento $1/4$ en $A$ pagan todo $m\ge0$ por la sección 4. En todo caso $Z$ satisface (2) en las piezas recorridas.

En las anchuras originales $\xi=1+NA,\ \eta=1+NB$, ponemos
$$
 \begin{aligned}
 D'&=\xi-\eta,\qquad M=M(\xi,\eta),\\
 P_0&=4\min(0,r[M-30]_+/11-D'),\\
 P(\xi,\eta)&=\max\{P_0,\,4(3r-1)NZ(A,B)\}.
 \end{aligned} \tag{14}
$$
Prolongamos por antisimetría. Como $R=0$ en la diagonal interior y $U\le0$ en la diagonal a partir de seis, $P=0$ sobre toda la diagonal. La rama que usa $Z$ puede tomar valores negativos. Esto permite cumplir la cota de reserva mucho antes de que el límite exterior alcance cero.

En efecto, $-4D'\le P_0\le r[M-30]_+-4D'$. Para la otra rama, sea $h=NZ$. Por la definición de $M$ se tiene $N\Delta\le M+134$. Si $M\le r$ entonces $\Delta\le6/5$. Por tanto
$$
 h\le(M+134)/19-3N/250,\qquad
 M\le r\ \Longrightarrow\ h\le(M+134)/22-3N/250.
$$
Como $2D'\le27r$, se deduce
$$
 4D'+4(3r-1)h\le r[M-30]_+.
$$
Para $M\le r$ basta examinar $M=30$ porque la pendiente de la cota en $M$ es positiva y menor que $r$. En ese punto $164/22-3N/250\le164/22-3012/250<-4.59$ y $54r-4(3r-1)\cdot4.59<0$. Para $M\ge r$ basta usar la primera cota y comprobar $M=r$, donde $54+12(r+134)/19\le r-30$ para $r\ge1000$. Así, $-4D'\le P\le r[M-30]_+-4D'$ y ambas orientaciones de la reserva se satisfacen. Véanse `Wave.scaling`, `Wave.safe` y `Wave.bank`.

En una transferencia de saldo $m\le0$ tenemos $A+B<13$, por lo que $M\ge N-134$ y $P_0=0$. Para una pérdida, $Z$ es no negativo y la segunda rama sirve. Para $m=0$ ambas ramas cumplen la cota de pendiente. Si $m\ge1$, la primera rama tiene pendiente cero o de la forma $4(W_0'-(p+w-2q))$, donde $W_0'$ es una de las tres cantidades
$$
 0,\quad 2r(p-w)/11,\quad r(q+p-2w)/11 .
$$
Como $2(p-w)\le28m$, $q+p-2w\le25m$ y $q\le25+m$, las tres opciones dan una pendiente a lo sumo $em$. Esta comparación está formalizada en `Wave.border`.

Se subdivide el segmento en los tramos afines de las fórmulas, cortando también por la diagonal. Todas las funciones usan un número finito de rectas. En una frontera seguida durante un intervalo cualquiera de las expresiones coincidentes tiene la misma pendiente tangencial. En un intervalo sobre la diagonal se tiene $p+w=2q$, imposible con $m\le0$ por $q\ge14$. Por tanto la tasa cero sirve también en ese caso. En el otro sector se intercambian $p,w$ y se invierte el sentido, con el cambio de signo del precio. La suma de las cotas de los incrementos, multiplicando las tasas por las longitudes de los subintervalos de $\lambda$, da (1). El criterio de la sección 2 concluye la prueba.

## 9. Auditoría y límites

Los ocho módulos nuevos de Lean verifican las posiciones de las ventanas, las siete pérdidas del exterior, las restricciones generales del gradiente, la conservación de (11) en las transiciones descritas, las comparaciones algebraicas que se usan en los vértices, la nueva reserva y la suma en cualquier cadena. `Wave.lower` exige `computed` y `divided`. El argumento geométrico de propagación, las comparaciones de (8) a (10) y (13), la identificación de (14) con esas hipótesis y el corte de cada segmento en tramos afines se justifican en papel y por operaciones racionales, fuera del núcleo de Lean. Se han comprobado 41 consultas de axiomas, con `propext`, `Classical.choice` y `Quot.sound`. El paquete incorpora 104 dependencias.

El resultado es uniforme desde $1000$. El cálculo de los coeficientes de una misma función evita consultar periodos o precios por rango. No se afirma haber eliminado la aritmética finita ni haber obtenido una demostración puramente analítica de la clasificación. Junto con XXX y XLII se cubren los signos positivos desde $1000$. La unión negativa de XL para todo $t\ge10$ sigue requiriendo $r\ge4600$. Las notas tienen además resultados específicos para otros dominios. La equivalencia con grafos se cita por separado.

Desde la carpeta extraída, con Lean 4.37.1 y Python 3 en la ruta, se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce47.sh
```

Para repetir únicamente las comparaciones de coeficientes basta `python3 controls47.py` con aserciones activas. La comprobación emplea fracciones exactas. Los redondeos a millonésimas en el informe no intervienen en ninguna decisión.
