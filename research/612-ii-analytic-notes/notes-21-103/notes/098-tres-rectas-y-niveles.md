# Erdős 612(ii) · Tres rectas y superniveles de los precios de transporte

**Ivaj · Nota XCVIII.** Asistencia de IA en investigación, experimentación, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 98`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 98 --export nota-98` y entre en `nota-98`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $t=9,r\ge10000$ se obtiene otra prueba global del teorema sobre palabras. Completa la cola que quedó en XCVII mediante una regla uniforme. Se eliminan la optimización en el corte interior y el barrido de cien intervalos de desplazamiento de XCIII. La fórmula nueva integra el máximo de dos precios para cada una de tres rectas. Sus superniveles se acotan por interpolación afín en ocho intervalos fijos y por una cota única en la semirrecta restante.

**Alcance de la comprobación.** Es una prueba híbrida. Los ocho intervalos no dependen de $r$, de una lista de grafos ni de los certificados de v30. La comparación de sumas finitas que acotan las integrales se verifica con dos programas aritméticos en un mismo archivo, ambos externos a Lean. Se da la prueba de por qué bastan esas sumas. `Headland.nineWords` es un teorema de Lean con una premisa, `Headland.scalar`. No se afirma una prueba puramente analítica sin cálculo finito ni una solución de todos los parámetros.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$ ponemos
$$
 \alpha=x-R=q-w,\quad\beta=z-L=q-p,\quad m=p+q+w-27,\quad
 x+y+z=27r-9+q.
$$
Se pide el contacto exacto del centro $y$, los dos contactos de sus vecinos con $y$ y las dos marcas. Es la hipótesis `Bank.Window`, necesaria en la palabra. En particular $qx+py\le2rpq$ y $qz+wy\le2rqw$. En adelante $D=x-L$, $s=\alpha+\beta=2q-p-w$ y $D'=R-z=D-s$. Un paso superior parte de $D\ge0$. Se usan $p+2q\ge29$ en pasos superiores y $q\ge7$, con $p+w\ge99,38,26,21,18,16,15$ para $q=7,8,9,10,11,12,13$ respectivamente.


## 2. Elección del máximo y de su precio

Usamos la reducción de XCIII, secciones 2 y 3. Al posible déficit le corresponde una entrada `Flint.openKey` de presupuesto doble $K$, un recorrido superior finito en la banda y una ventana de cruce. Reutilizamos $d$ para la diferencia dividida por $r$. Escribimos
$$
 U=17/2,\qquad d=(x-L)/r,\qquad H=(2x+13L+B_*)/r .
$$
$B_*$ es la corrección de XCIII y $0\le d\le U$. En el cruce se omite el coste no positivo si $m\ge0$. Si $m<0$, se toma la fracción $\xi=(x-L)/s$ hasta $d'=0$, con $H'=15(L+\xi\beta)/r$. Se tiene $s>0$ en este caso.

La nueva función convexa es
$$
 Q(d)=\max\{49-5d,\ 43-14d/5,\ 25\}.
$$
Sea $a$ el máximo de $Q(d)-H$ en los cortes, incluida la intersección si la hay. Para la función $P$ de XCVI y XCVII se cumple $P\le Q+1/5$. Basta comparar las rectas en los puntos de cambio de $Q$, que son $30/11$ y $45/7$, y en los extremos. Si $a<-5/4$, todos los cortes del camino tienen $P(d)-H\le-1$ y se aplica `Moor.below`. En Lean `Headland.choose` toma el máximo nuevo y `Headland.subroad` recupera el antiguo bajo la cota. Ambos usan la construcción por inducción de XCVII.

Para $a\ge-5/4$ escogemos
$$
 (\theta,C)=(51,40.1)\quad(-5/4\le a\le3),\qquad
 (\theta,C)=(37,35.6)\quad(3\le a).
$$
Ambas opciones son válidas en $a=3$. Escribimos $\lambda=\theta K/(2r)$ en la entrada, y $\tau=-\theta m/r$ en cada paso, multiplicando por $\xi$ en el cruce fraccionario.

## 3. Cobro de una sola recta

Se buscan dos precios $F,B$ de pendientes $-f,M$, respectivamente. Para cada paso se piden
$$
 \tau+H-H'\le F(d')-F(d),\qquad \tau\le B(d)-B(d').                 \tag{1}
$$
La entrada debe cumplir
$$
 C+F(U)\le H_{\rm ini}+\lambda+F(d_{\rm ini}).                      \tag{2}
$$
Sea $d_*$ un corte de máximo. Para una recta activa $Q(d_*)=c-kd_*$, basta la desigualdad
$$
 c-a+\int_0^U \max\{f(z),M(z)-k\}\,dz\le C.                          \tag{3}
$$
En efecto, al sumar la primera desigualdad de (1) hasta el máximo y la segunda desde él, con $M\ge0$, el coste total se acota por
$$
 H_*+F(d_*)+B(d_*)-B(0)-H_{\rm ini}-F(d_{\rm ini}).
$$
Como $H_*=c-kd_*-a$, se tiene
$$
 \begin{aligned}
 H_*+F(d_*)-F(U)+B(d_*)-B(0)
 &=c-a+\int_0^{d_*}(M-k)+\int_{d_*}^U f\\
 &\le c-a+\int_0^U \max(f,M-k).
 \end{aligned}
$$
Se deduce el cobro por (2) y (3). Los dos precios se aplican en orden temporal y telescopan incluso cuando la diferencia retrocede repetidamente. No se supone que el máximo sea interior. `Headland.peak` demuestra la desigualdad en el corte con una primitiva mayorante $W$ y `Headland.oneRule` realiza el empalme completo.

## 4. Las dos densidades

Se toman máximos separados para $M$ y $f$. Siempre se admite $(0,-3)$. Se admite además $(0,-2)$ para $d\ge3.751$ y $(0,-1)$ para $d\ge5.251$. Se añade $(0,0)$ si
$$
 11(Q(d)-a)\le37d-54+0.55 .                                          \tag{4}
$$
En el caso $a\ge35$ se admite $(0,0)$ en todo el intervalo.

Las demás opciones proceden de $p,w\ge1$, $11\le q\le28$, $m\le3$, con $m\ge2$ si $q=11$ y $m\ge1$ si $q\le13$. Entonces $0<s\le54$. A cada terna se asignan las alturas
$$
 M_i=\max(0,-\theta m/s),\qquad f_i=(-\theta m+2\alpha-13\beta)/s .
$$
Su soporte es el conjunto de $d\in[0,U]$ para los que existe $Y\ge0$ con
$$
\begin{aligned}
 (q-p)d+(q-2p)Y&\le p(2q-27)+\epsilon,\\
 -wd+(q-2w)Y&\le w(2q-27)+\epsilon,\\
 2d+15Y&\ge Q(d)-a .
\end{aligned}                                                        \tag{5}
$$
$\epsilon=0.002$ si $m\le0$, y $0.1$ en los demás casos. Para $a\ge35$ se suprime la última desigualdad, lo que aumenta los soportes. Se pueden descartar las opciones con $M_i=0,\ f_i\le-3$.

Las cotas $M\le16$, $f\le11$ se verifican en los dos cálculos para toda terna retenida de soporte posible, incluidos puntos aislados. Para $s>0$ y $m\le3$, si no hay corrección en los dos extremos, se usan las parejas (5) en todo el segmento como en XCVI. La última desigualdad resulta de la convexidad de $Q$. Para el cruce negativo se interpola hasta la intersección usando las dos parejas de los extremos completos. En ambos casos las alturas dan (1) al integrar en la longitud recorrida.

Si en un extremo se activa $B_*$ en un paso corto, `Flint.fronts` da $m\ge0$ y $37m+\Delta(rH)\ge0$. En el extremo activo $11H\le37d-54$. El cambio de $11Q(d)-37d$ es a lo sumo $92\cdot54/10000<0.55$, luego (4) vale en todo el paso. Para $s>0,m\ge4$ basta $37m+\Delta(rH)\ge5s$ y $f\ge-3$. En los retrocesos $s\le0$ se aplican $37m\ge-16s$ y $37m+\Delta(rH)\ge-11s$. En los tres argumentos $\theta\ge37$ favorece el pago. `Headland.between`, `move` y `sliceStep` prueban estas implicaciones en Lean.

En la entrada se usan conjuntamente las tres cotas de (5) de XCIII. Para $\theta=37$ y la primera alternativa se tiene
$$
 H+\lambda\ge35.6+J(d),\quad
 J(d)=[4.3-2.16d+0.6(Q(d)-a)]_+ .
$$
Donde $J>0$ se tiene $-J'\ge3$ hasta $45/7$ y $-J'\ge1$ a partir de ahí. Si $J=0$, vale (4). Por tanto $F(U)-F(d)\le J(d)$. Para $\theta=51$ la primera alternativa junto con $H+37K/(2r)\ge35.6$ da
$$
 H+\lambda\ge40.2+1.36(U-d).
$$
Basta para $d\ge5.251$. Para $d<5.251$ se usa
$$
 H+\lambda\ge(51/37)(39.9-2.16d)+(1-0.4\cdot51/37)(Q(d)-3).
$$
Al sustituir las rectas de $Q$ se obtiene $H+\lambda\ge40.1+3(U-d)$ en ese tramo. La alternativa de última entrada cubre $3(U-d)$ con los dos precios. `Headland.hinge` y `ticket` verifican (2), incluidos los cambios de tramo, con diferencias enteras.

## 5. Interpolación de los superniveles

Fijamos $[A,B]$ entre dos valores consecutivos de
$$
 -5/4,\quad1,\quad3,\quad6,\quad8,\quad12,\quad17,\quad24,\quad35 .
$$
Eliminamos $Y$ en (5). En una fila $u d+v Y\le w+t a$ con $v>0$ se obtiene una cota superior para $Y$ y con $v<0$ una inferior. Se comparan todas las parejas inferior y superior y se conservan las filas con $v=0$. El soporte se expresa como
$$
 I_i(a)=\left[\max_j \ell_{ij}(a),\ \min_j u_{ij}(a)\right].
$$
Las rectas $\ell$ son no crecientes y las $u$ no decrecientes. Se considera vacío el intervalo con extremos invertidos. Si es vacío en $B$ se descarta para todo el tramo. En caso contrario, se elige una recta izquierda máxima y una derecha mínima **en el punto medio** de $[A,B]$ y se prolongan en todo el tramo. Dan un intervalo afín exterior $(l_i,h_i)$, conservando el sentido de las desigualdades aun donde el soporte original está vacío.

Para una recta $(c,k)$ de $Q$, el integrando de (3) es el máximo de la base $z=-\min(3,k)$ y las constantes $v_i=\max(f_i,M_i-k)$ sobre sus soportes. Se incluyen (4) y las otras opciones artificiales. Si $v_1>\ldots>v_n>v_{n+1}=z$ son las alturas distintas mayores que la base, entonces
$$
 \int_0^U \max(f,M-k)
 =Uz+\sum_{j=1}^n(v_j-v_{j+1})
   \left|\bigcup_{i:\,\max(f_i,M_i-k)\ge v_j}I_i(a)\right|.           \tag{6}
$$
La identidad se obtiene sumando incrementos de altura en cada punto. La cota que sigue vale para **cualquier partición** de los intervalos de un supernivel. Para cada grupo $G$ se suma
$$
 L_G(a)=\left[\max_{i\in G} h_i(a)-\min_{i\in G}l_i(a)\right]_+ .
$$
Esta función es convexa por ser el máximo de cero y las rectas $h_i-l_j$. Si $a=(1-t)A+tB$,
$$
 |\cup I_i(a)|\le \sum_G L_G(a)\le(1-t)\sum_G L_G(A)+t\sum_G L_G(B).
$$
Como los incrementos de (6) son positivos, basta insertar estas anchuras en los extremos $A,B$ de cada tramo. La partición puede ser diferente para cada supernivel. No cambia dentro de $[A,B]$.

La regla empleada ordena por extremo izquierdo creciente en el punto medio, con desempate por extremo derecho decreciente. Si el siguiente intervalo empieza en el punto medio antes de que termine el último grupo, o justo donde termina, se incorpora a ese grupo. La comparación usa la media de los dos extremos derechos máximos del grupo en $A,B$. En otro caso se abre un grupo nuevo. Se conservan intervalos vacíos en el punto medio si podían ser activos en $B$. El argumento de convexidad evita tener que localizar los cambios del orden de extremos en el interior.

Para $a\ge35$ se usa el soporte sin la última fila de (5), con base $z=0$, y se toma $a=35$ en $c-a$. La misma fórmula basta para toda la semirrecta.

## 6. Comparaciones aritméticas y paso a Lean

`controls105.py` no recibe datos. La primera evaluación usa fracciones exactas y recorre $11\le q\le28$, $\max(q-25,m_0)\le m\le3$, $1\le w<27+m-q$, con $m_0=2,1,-11$ para $q=11$, $12\le q\le13$, $q\ge14$ respectivamente. Se recupera $p=27+m-q-w$. Los extremos de las rectas se escogen por sus medias, desempatando lexicográficamente con el valor en $A$. Se comprueba que las dos cotas de (6), sumadas a $c-a$, son menores que $C-0.01$ en todos los tramos. La menor holgura después de restar este margen supera $0.104$. La cota de la semirrecta es menor que $33$.

La segunda evaluación recorre $p,w\ge1$, $p+w\le19$, $11\le q\le30-p-w$ y filtra por $m$. Usa unidades de $10^{-4}$ para la posición y $10^{-3}$ para $v_i$. Redondea las cotas izquierdas hacia abajo y las derechas hacia arriba en ambos extremos del tramo antes de seleccionar las rectas. Redondea las alturas hacia arriba. Para la condición (4), con $a'=4a$, los numeradores de las tres cotas inferiores en la escala de posición son
$$
 5924500-27500a',\quad26322500-137500a',\quad3284500-27500a',
$$
con denominadores $92,339,37$. Se suman los incrementos de altura de abajo arriba. La menor holgura en esta evaluación es $1555862/10^7$. Los dos programas utilizan el mismo argumento geométrico. Sus cotas no tienen por qué coincidir numéricamente.

Para comprobar la correspondencia con `Headland.scalar`, sea $\rho\ge10^9$ un entero y $b=\rho a$ entero. La invocación usa $\rho=2945\cdot675ir$ con $i$ como en XCVII. En la malla $d=j/(1000\rho)$, $0\le j\le8500\rho$, definimos las diferencias de las tres primitivas enteras por
$$
 \Delta F_j=-\lceil1000 f(d)\rceil,\quad
 \Delta B_j=\lceil1000 M(d)\rceil,\quad
 \Delta W_j=\max(-\Delta F_j,\Delta B_j-1000k).
$$
Se empieza en cero y se puede prolongar constantemente fuera de los índices requeridos. `Rule.small` permite multiplicar todas las coordenadas por otro entero positivo para interpolar. Al dividir por esta escala y por $1000\rho$, `Fit` da exactamente las restricciones de la sección 4. La definición de las diferencias implica `Pay` porque $s>0$. `Rule.unit` es inmediata. En el extremo $j=8500\rho$ también se define la diferencia para `small`, aunque no se suma en `whole`.

Para `whole` se divide la suma de las diferencias de $W$ por $10^6\rho$. El redondeo añade como máximo $8.5/1000$. En cada supernivel hay menos de $4000$ intervalos, ya que $p+w\le19$ y hay a lo sumo 18 opciones de $q$. Cada grupo aporta a lo sumo una unidad adicional de malla sobre su longitud. La suma de los saltos de nivel es a lo sumo $19$. Por ello la discrepancia adicional es a lo sumo $4000\cdot19/(1000\rho)$ y el error total es menor que $0.01$. Esto demuestra la existencia pedida en `Headland.scalar` con las comparaciones de (6). `Headland.reduce` realiza la reducción cíclica sin hipótesis nuevas aparte de `scalar`.

## 7. Reproducción y límites

Desde una carpeta extraída con Lean 4.37.1 y Python 3, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls105.py
sh reproduce105.sh
~~~

El guion permite recompilar los 486 módulos. Se recompilaron los once nuevos en una carpeta temporal con las 475 dependencias ya verificadas de XCVII y sus huellas contrastadas. Las 33 consultas de axiomas dieron 32 con `propext`, `Classical.choice` y `Quot.sound` y una sin axiomas. Las secciones 5 y 6 justifican externamente la premisa de Lean. La comprobación de las alturas, las anchuras y las sumas sigue siendo un cálculo finito, sin certificados específicos para cada rango.

La conclusión solo afecta a $t=9,r\ge10000$. Para reducir el rango aún se necesitan mejores constantes de entrada, errores de pareja adecuados y una nueva comprobación de los soportes, o un argumento distinto. No se usa monotonía entre multiplicadores.
