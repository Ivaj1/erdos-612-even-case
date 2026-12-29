# Erdős 612(ii) · Ocho desde el rango mil

**Ivaj · Nota XLII.** Investigación, formalización y redacción asistidas por IA. Se usaron experimentos de optimización en el descubrimiento de las pendientes. El argumento siguiente es uniforme en el rango y se basa en una construcción por tramos con aritmética racional. El cálculo de los coeficientes se reproduce sin clasificación v30 ni datos de un solucionador. El grado de formalización se precisa al final.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 42`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 42 --export nota-42` y entre en `nota-42`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

Se reutilizan los perfiles de XXXVII. Se trasladan las dos anchuras, se reduce la escala y se toma el máximo de dos precios para aprovechar toda la reserva exterior. La prueba se incluye íntegra para facilitar la revisión.

## 1. Enunciado y estrategia

Sean $r\ge1000$, $d=24r-8$ y $a_i,u_i$ enteros positivos, de periodo común $n>0$. Entonces
$$
 \boxed{\quad u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le2r\ \ (\forall i)
 \quad\Longrightarrow\quad \sum_{i=0}^{n-1}a_i\ge8rn.\quad}
$$
La constante $a_i=8r$ alcanza la cota. La desigualdad de pareja se deduce de los contactos enteros. Si $k_i=\lceil a_i/u_i\rceil$ y $a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i$, se tiene $a_i/u_i+a_j/u_j\le k_i+(2r-k_i)$ cuando $a_j/u_j\le2r-k_i$. En el otro caso se usa la desigualdad de contacto en el extremo de **menor exceso** para acotar la suma, como se detalla a continuación.

En efecto, orientemos la pareja de modo que $u_i\le u_j$. Si $a_j/u_j>2r-k_i$, entonces
$$
 a_j/u_j-(2r-k_i)\le(k_i-a_i/u_i)u_i/u_j\le k_i-a_i/u_i .
$$
Por la equivalencia previa de Ivaj citada en XXX (`Scalar.width_iff`, `list_iff` y `Word.refute`), queda cubierto el signo positivo de la cota eventual de diámetro para este rango y $t=8$. La equivalencia de grafos se cita por separado. Esta nota no trata $t=9$ ni da una prueba uniforme para todos los rangos inferiores.

Se usa el reparto de XXV. El precio interior es el mínimo de una recta y ocho perfiles. Cada nuevo perfil solo tiene que pagar una pérdida donde puede mejorar a los anteriores. Esta observación reduce el problema a una evolución en una variable. El límite exterior se transporta siguiendo los pasos neutros más inclinados de cada región. El control se aplica a cualquier concatenación, incluso con cruces repetidos de la diagonal.

## 2. Geometría de un paso

Marcamos un corte $(x,L)=(a_{i+1},a_i)$ si $x+L<12r-4$. En las cinco anchuras $L,x,y,z,R$ sean $p,q,w$ los excesos de $x,y,z$ y
$$
 m=p+q+w-24,\qquad \alpha=q-w,\qquad \beta=q-p .
$$
Se cumple
$$
 R=x-\alpha,\quad z=L+\beta,\quad x+y+z=d+q,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y).
$$
Si ambos cortes extremos están marcados buscaremos un precio antisimétrico con
$$
 P(R,z)-P(x,L)\le rm+8-q,\qquad
 |P(x,L)|\le\frac r{11}[12r-24-x-L]_+. \tag{1}
$$

**Excesos centrales.** Escribamos $s=x+z$. Las marcas y la positividad dan
$$
 y\ge12r-3+\max(p,w),\quad
 s\le12r-5+q-\max(p,w),\quad
 0<2rq-y=s+(2q-24)r+8-q,
$$
$$
 qs\le(p+w)(s+(2q-24)r+8-q).
$$
Se deduce $q\ge7$, y
$$
 \begin{array}{c|ccccc}
 m\le &25&8&3&1&0\\ \hline
 q\ge &8&9&10&11&13 .
 \end{array} \tag{2}
$$
En efecto, si $q=6$ se tiene $p+w\le6$ y la suma de las parejas es imposible. Para $q=7,8,9,10$ se sustituyen como cotas superiores de $p+w$ respectivamente $42,24,18,15$. En cada caso, si hay igualdad se usa además $\max(p,w)\ge(p+w)/2$ y si no se disminuye la cota superior en uno. Para $m\le0$ quedan por excluir $q=11,12$, con $p+w\le13,12$ respectivamente. Estas eliminaciones están en `Octet.short`.

**Segmento.** Tomemos $N=r+3/2$ y, para $0\le\lambda\le1$,
$$
 A=(x-1-\lambda\alpha)/N,\qquad B=(L-1+\lambda\beta)/N .
$$
Se tiene $A,B\ge0$, $A+B\le12$. Usaremos $A\ge B$ y, en el otro sector, la ventana reflejada en sentido inverso. Escribamos $E=2q-24$. Para $m\le0$ se cumple en todo el segmento
$$
 qA<p(A+B+E),\qquad qB<w(A+B+E). \tag{3}
$$
La diferencia izquierda de la primera desigualdad, al restar el lado derecho y multiplicar por $N$, es a lo sumo
$$
 p(10-p-3E/2)-q-\lambda(q-p)(q+p-w)<0.
$$
Para $q\ge13$ se usa $p(7-p)-13\le -1$ por integridad. La segunda se obtiene reflejando y reemplazando $\lambda$ por $1-\lambda$. En las cuatro ternas especiales de la sección 5, el mismo cálculo da las desigualdades débiles con un término $+1/5$ en el lado derecho, pues el numerador no supera 125.

**Pérdida.** Si $K=-m>0$, la eliminación en (3) da
$$
 A<X(B)=\frac{p(E+B)}{q-p},\qquad B<Y=\frac{wE}{q-p-w}.
$$
También $A\le pE/(q-p-w)$. Valen las cotas
$$
 A+B\le36/5,\qquad A\le32/5,\qquad 3A\le16+4B . \tag{4}
$$
Para las dos primeras se usan $p+w\le23-q$ y $p\le22-q$. Al quitar denominadores quedan $2(q-14)(5q-69)\ge0$ y $2(q-14)(5q-68)\ge0$, por integridad. Para la tercera se sustituye $p=22-q$ en $X(B)$. Basta $(q-14)(6q-88+11B)\ge0$ si $q\ge14$. Si $q=13,p=9$, se tiene $B\le2/3$ y basta la misma desigualdad. Para $q=13,p\le8$ se usa directamente la fórmula de $X$ y $B\le18/5$. Véase `Octet.redBox`.

**Paso neutro.** Si $m=0$, se tiene $A+B\le p+w\le11$, $B<w$. Además
$$
 \frac{\alpha}{\beta}\le \rho(B)=
 \begin{cases}
 4&0\le B<1,\\
 11/4&1\le B<2,\\
 2&2\le B<3,\\
 3/2&3\le B .
 \end{cases} \tag{5}
$$
Se usa $\alpha/\beta=(q-w)/(2q+w-24)$, la integridad y $q\ge13$. Si $B<1$, se cumple al menos una de estas condiciones
$$
 3A<20+10B,\qquad
 (5A<36+9B\ \text{y}\ 5\alpha\le13\beta).
 \tag{6}
$$
Para $q=13$ se sustituye $p\le10$. Para $q\ge14$ se usa $p\le23-q$ y $(q-14)(10q-138+23B)\ge0$.

## 3. Precio interior

En el sector $A\ge B$, con $0\le B\le D=18/5$, usaremos
$$
 L_i(A,B)=h_i(B)-c_i A,\qquad
 (200c_i)_{i=0}^8=(-75,-40,-26,-16,-10,-5,-1,3,6).
$$
El primer plano es $L_0=3(A-B)/8$. Para $i\ge1$ se parte de $h_i(D)=c_iD$ y se construye hacia **abajo** en $B$. En un intervalo afín se denota por $d_i$ el aumento de $h_i$ al disminuir $B$ una unidad, de modo que $h_i'=-d_i$. Se impone siempre
$$
 d_i\ge d_*=\max(-c_i,\rho(B)c_i).
$$
Por (5), cada plano paga todo paso neutro. Para una pérdida $K>0$ la pendiente necesaria es
$$
 T=\frac{K+c_i(q-w)}{q-p}.
$$
Pero si el plano $i$ es mínimo al comienzo de un subintervalo, entonces, por (3) y $c_i>c_j$ para $j<i$,
$$
 h_i(B)\le\min_{j<i}\{h_j(B)+(c_i-c_j)A\}
 < O(B):=\min_{j<i}\{h_j(B)+(c_i-c_j)X(B)\}.
$$
Por tanto, solo se exige $d_i\ge T$ donde $B\le Y$, $B\le X(B)$ y $h_i(B)<O(B)$. En efecto, con $A,B$ variando a velocidades $(-\alpha,\beta)$, la derivada de $L_i$ es $c_i\alpha-d_i\beta\le-K$. Para $i=0$ basta $3(2q-p-w)\ge8K$, que se reduce a $9q-72\ge5K$ usando $K\le22-q$.

### Regla explícita de construcción

Se consideran las ternas de enteros positivos $q\ge13$, $p+q+w<24$. Para el plano en construcción se omiten las que tengan $T\le d_*$. La condición $B\le Y,\ B\le X(B)$ recorta cada obstáculo a un intervalo. Se divide en los extremos de esos intervalos, los saltos de $\rho$, los cambios de los perfiles anteriores y los cambios del mínimo que define cada $O$. Son operaciones sobre rectas. En un tramo resultante, $O(B)=f-gB$. Si estamos en $B=b$, con altura $h$, elegimos
$$
 d_i=\max\left(\{d_*\}\cup\{T:O(b)>h\}\cup
                   \{\min(T,g):O(b)=h\}\right). \tag{7}
$$
Se sigue con esa pendiente hasta el primer encuentro estrictamente posterior con otra recta de obstáculo o hasta el extremo del tramo. El posible encuentro con $f-gB$ está en
$$
 B=\frac{h+b d_i-f}{d_i-g},\qquad d_i\ne g .
$$
La igualdad en (7) da la pendiente necesaria si el obstáculo se separa hacia arriba y permite seguirlo si sube más despacio. Si una recta está por encima, el máximo ya contiene su requisito. La regla determina un perfil continuo. La ejecución racional termina, con $9,10,12,15,19,22,23,25$ intervalos afines una vez unidos los de igual pendiente consecutiva. No hay que escoger un perfil por rango.

### Aritmética de los perfiles

Las siguientes son las dos comprobaciones de coeficientes que usa el argumento. Para cada pendiente $d_i$, incluido el primer plano, se tiene $0\le d_i\le1$, $c_i+d_i\ge0$, $c_i\le2d_i$ y
$$
 (q_0-1)c_i+(23+m_0-2q_0)d_i\le m_0
 \quad\text{para }(q_0,m_0)\in\{(11,1),(10,2),(9,4),(8,9),(7,26)\}. \tag{8}
$$
En efecto, los máximos de $d_i$ para $i=0,\ldots,8$, obtenidos con (7), son
$$
 3/8,\quad 2/5,\quad43/100,\quad17/50,\quad2/5,\quad17/50,
 \quad97/250,\quad439/1400,\quad17/50.
$$
Y se verifica
$$
 h_8(B)\le H(B)=\frac{\max(700-260B,\ 610-158B,\ 430-92B,\ 270-45B)}{1000}. \tag{9}
$$
Se comparan los extremos de los 25 intervalos y los cambios del máximo de cuatro rectas. El archivo `controls48.py` implementa (7) con fracciones y comprueba estas cuentas. Una segunda comprobación independiente intersecta los intervalos abiertos $h_i<h_j+(c_i-c_j)X$ con el intervalo de cada dirección cuya pendiente no se alcanza. Todas las intersecciones son vacías. Se trata de cálculos racionales finitos de las constantes de la fórmula.

Por (8), si $m\ge1$,
$$
 c_i\alpha-d_i\beta
 \le (q-1)c_i+(23+m-2q)d_i\le m .
$$
Para la primera desigualdad se traslada $w-1$ a $p$ y se usa $c_i+d_i\ge0$. La segunda se sigue de (2), ya que al restar $m$ la expresión es decreciente en $q$ y en $m$. Esto cubre incluso excesos arbitrariamente grandes.

## 4. Límite exterior

Escribimos $[z]_+=\max(0,z)$. Desde el punto ordenado $(A,B)$ se calculan
$$
\begin{aligned}
 b_1&=\min(B,1),& I&=A+\tfrac{11}4(B-b_1)+4b_1,\\
 b_2&=\min(b_1,[(3I-20)/22]_+),& J&=I-\tfrac75 b_2,\\
 b_3&=\min(b_2,[(5J-36)/22]_+),& S&=J-\tfrac85 b_3,\\
 U(A,B)&=\max\{(12-S)/12,\ (12-S)/11-b_3/24\}.
\end{aligned} \tag{10}
$$
Cada operación disminuye la segunda coordenada y lleva la primera hacia arriba con razón $11/4,4,13/5$, respectivamente. Las dos últimas se detienen cuando se abandona la región de la dirección costosa en (6), o al llegar al eje. En particular $S\ge A+B$ y $U\le(12-A-B)/11$ para $A+B\le12$.

**Comparación central.** Bajo (4),
$$
 U(A,B)\ge H(B)-3A/100+41/5000 . \tag{11}
$$
Es una desigualdad lineal por tramos probada en `Octet.best`. Para comprobarla a mano, las pendientes parciales que se calculan a continuación dan $-\partial_A U\ge 1/12\cdot(9/5+1)/(22/5)\cdot(10/3+1)/(22/3)>3/100$. Para este producto se usa que en cada proyección intermedia la segunda pendiente es como mínimo la primera. Por tanto basta poner $A=\min(32/5,36/5-B,(16+4B)/3)$. Sustituyendo en (10), el mínimo de $U+3A/100-H$ se obtiene en $B=133/356$ y vale $1653/195800$. El cálculo unidimensional está en `assure_top`. En particular la resta de $1/125$ en la sección 6 no compromete el pago de ninguna pérdida.

**Pendientes.** En una región afín de (10), denotemos por $(-a,-d')$ las pendientes parciales en $A,B$. Inicialmente, en las coordenadas finales $(S-b_3,b_3)$, los módulos son $(1/12,1/12)$ o $(1/11,1/11+1/24)$. Para retroceder por una proyección de razón $t$, cuya frontera es $x=x_0+s b$, partimos de módulos $(u,v)$. Las tres opciones son
$$
 (u,v),\qquad (u,tu),\qquad
 \left(\frac{su+v}{t+s},\,t\frac{su+v}{t+s}\right)
$$
según que se conserve el punto, se llegue al eje o se llegue a la frontera. Para la primera operación, donde se recorta $B$ a uno, solo se usan las dos primeras opciones. Con $t=13/5,4,11/4$ en ese orden inverso se obtiene
$$
 0<a\le1/11,\qquad a\le d'\le4a .
$$
Para $B>1$ se tiene $d'/a=11/4$. Si $B<1$ y $3A<20+10B$, se tiene $d'/a=4$. Si $B<1$ y $5A<36+9B$, se tiene $d'/a\ge13/5$. Estas son las condiciones de `Octet.limits`. Por (5) y (6), $a\alpha-d'\beta\le0$ en los pasos neutros. El nivel $B=1$ solo se alcanza en un instante para estos pasos, pues $\beta>0$.

## 5. Cambios de dirección con saldo positivo

Para $m\ge1$ y cualquier $a\le1/11$, $a\ge0$, $a\le d'\le4a$, basta
$$
 \alpha-\beta\le11m,\qquad \alpha-4\beta\le11m
$$
para que $a\alpha-d'\beta\le m$. En efecto, se usa la primera si $\beta\ge0$ y la segunda si $\beta<0$. De (2) y $p+w=24+m-q$ se obtienen las dos cotas salvo en las cuatro ternas
$$
 (13,11,1),\quad (12,11,2),\quad (15,10,1),\quad (14,10,2).
$$
Para ver la segunda basta acotar $\alpha-4\beta\le91+4m-7q$ al sustituir $w=1$ y luego comprobar $q=10,m=2$ y $q=11,m=1$ por separado. Las condiciones de la sección 2 en estos casos son, en el mismo orden,
$$
\begin{array}{rlrl}
 2A+13B&\ge25.8,&A&\ge10B+1.8,\\
 A+12B&\ge23.8,&2A&\ge9B+3.8,\\
 5A+15B&\ge59.8,&A&\ge9B+3.8,\\
 4A+14B&\ge55.8,&2A&\ge8B+7.8 .
\end{array}
$$
Los decimales son racionales exactos. Para cada fila, $A+B\le12$. Al sustituir estas cotas en las tres operaciones de (10) se deduce respectivamente
$$
 10a+2d'\le1,\quad 9a+d'\le1,\quad 9a+5d'\le2,\quad 8a+4d'\le2 .
$$
Damos detalles de la separación.

* En la primera fila $B<1$, $I=A+4B>11.2$ y $b_3=b_2$. Si $b_2=B$ el plano final es el de denominador 12, pues $S+11b_3/2=A+13B/2>12$. Si $b_2<B$ se tiene $b_2=(3I-20)/22$ y también $S+11b_3/2>12$. En este caso $a=13/264$ y $d'=4a$.
* En la segunda fila $B>1$ y $I=A+11(B-1)/4+4>12.7$. De nuevo $b_3=b_2$, $S+11b_3/2>12$ y por tanto $a\le1/12$ con $d'=11a/4$.
* En la tercera fila $B<1$, $3A\ge20+10B$ y $5A\ge36+9B$. No hay proyección. Los dos posibles planos finales sirven.
* En la cuarta fila, si $B\ge1$ basta $a\le1/11$ y la razón $11/4$ para la rama que recorta $B$. Si $B\le1$ no se mueve el punto y ambos planos finales sirven.

Los cuatro cálculos con desigualdades débiles en las fronteras son `oneLeft`, `oneNext`, `twoLeft` y `twoNext`. Su aplicación a cualquier punto intermedio de una ventana está en `nearPaid`.

## 6. Precio total e integración a lo largo del paso

Para $A\ge B$ definimos
$$
 Q(A,B)=\begin{cases}
 \left[\min\{L_0,\ldots,L_8\}\right]_+,&B\le18/5,\\
 0,&B>18/5 .
 \end{cases}
$$
Al llegar a $B=18/5$ se tiene $L_8=3(18/5-A)/100\le0$. El valor de $Q$ es continuo y en la diagonal se anula por $L_0$. Ahora ponemos $Z=\min(Q,U-1/125)$, que puede ser negativo. En las pérdidas, $B\le18/5$ por (4) y $U-1/125>L_8$ por (9) y (11). El truncamiento inferior tampoco interfiere. Si $c_i\le0$, $h_i(B)\ge c_iB$ por $d_i\ge-c_i$. Si $c_i>0$,
$$
 h_i(B)\ge c_i(9-3B/2)\ge c_i(36/5-B)\ge c_i A ,
$$
por $\rho\ge3/2$ y (4). En el interior con $A>B$ y pérdida, las cotas dan positividad estricta. Por tanto en cada tramo afín, con velocidad $(-\alpha,\beta)$, el incremento por unidad de $Z$ es como máximo $m$. El plano constante cero puede actuar sin problema para $m\ge0$.

El precio en el corte de anchuras $(1+NA,1+NB)$ es
$$
\begin{aligned}
 W(A,B)&=\min\left\{\frac{N(A-B)}3,\frac r{16}[12r-26-N(A+B)]_+\right\},\\
 P(1+NA,1+NB)&=\max\{W(A,B),N(A-B)/3+(r-1/3)N Z(A,B)\}.
\end{aligned} \tag{12}
$$
Se prolonga por antisimetría. En la diagonal se tiene $W=0$ y $Z\le0$, de modo que no hay salto. En la región ordenada $P\ge W\ge0$. Para acotar $P$ por la reserva de (1), sea $b=[12r-26-N(A+B)]_+$. Es inmediato que $W\le rb/11$. Además
$$
 NZ\le \frac{12N-N(A+B)}{11}-\frac N{125}\le\frac{b+44}{11}-\frac N{125}.
$$
La segunda rama de $P$ queda acotada por
$$
 4r+(r-1/3)((b+44)/11-N/125)\le rb/11,
$$
porque $N(A-B)\le12r$, $b\ge0$ y $(r-1/3)N/125\ge8r$ para $r\ge1000$. Véanse `Octet.size` y `Octet.account`.

Si $m\le0$, entonces $A+B\le11$. Esto da $b\ge r-85/2\ge80$ y $W=N(A-B)/3$. En una pérdida estricta con $A>B$, la segunda rama de $P$ supera la primera por la positividad de $Z$. Para $m=0$ la primera rama tiene el coste exacto cuando se utiliza.

A lo largo del segmento de la sección 2 hay solo un número finito de intervalos de afinidad. Se divide en los encuentros de los planos, los extremos de sus tramos, la diagonal y los cambios de rama. En una frontera seguida durante un intervalo cualquiera de las expresiones coincidentes da el mismo incremento tangencial. Cuando manda la segunda rama de $P$ la pendiente es a lo sumo
$$
 (p+w-2q)/3+(r-1/3)m=rm+8-q .
$$
Con $m\ge1$, si manda $W$, las tres pendientes posibles son $(p+w-2q)/3$, cero y $r(p-w)/16$. Las tres son a lo sumo $rm+8-q$ por $p-w\le12m$, $q\le22+m$ y $r\ge1000$.

En el sector $A<B$ se recorre el tramo en sentido contrario y se intercambian $p,w$. El cambio de signo de $P$ cancela la inversión de sentido y se conserva el coste. Si se sigue la diagonal en un intervalo, $p+w=2q$ y necesariamente $m\ge1$ por (2), de modo que también sirve la pendiente cero. Sumando los productos de las pendientes por las longitudes de los intervalos, que en total miden uno, se obtiene (1). No se ha impuesto ninguna restricción al número, orden ni longitud de las excursiones.

## 7. Extremos y suma cíclica

Se incluyen los detalles del reparto para que quede clara la conexión con las palabras originales. Ponemos $e=1/r$, $X=ex$, $Y=ey$, $Z_0=ez$ y
$$
 g=1-X/p,\quad h=Y/q-1,\quad b=1-Z_0/w,\quad v=Y-12+4e .
$$
Definimos la contribución de una capa de anchura $x$ y exceso $p$ hacia su vecina $y$ por
$$
 T(x,p;y)=p g^2+(2(X+Y)-24+8e)g.
$$
La suma de las dos contribuciones de la capa es $M(x,p)=2(1+e)(p-X)$. La suma de las dos contribuciones que llegan al mismo corte se denota por $E(x,y)$, dejando implícitos los excesos. En un corte sin marca se tiene $E\ge0$, pues el coeficiente lineal es no negativo y la pareja da $g-h\ge0$.

En una entrada, solo $(R,z)$ está marcado. Se dispone de
$$
 J=E(x,y)/2+T(y,q;z)+M(z,w).
$$
Aquí $we\le v\le pe$, $q\ge6$, $-1\le h\le\min(g,b)\le1$ y $X+Y\le24+(q-9)e$. Por expansión
$$
 J=pg^2/2+(X+v)(g-h)+C+2w(1+e+h)(b-h),\quad
 C=(3q/2+2w)h^2-2(v-we)h .
$$
Si $\sigma=(p+w-q)(1-h)+2q-24-(q-8)e$, entonces $\sigma=p(g-h)+w(b-h)\ge0$ y por las mismas igualdades
$$
 J\ge C+\max\left(0,\,7p/32-X/4,\,ph^2/2+(1+h)\sigma/2\right).
$$
Para la segunda entrada del máximo se usa la tangente de $pg^2/2$ en $g=1/4$. La última se obtiene agrupando los términos con $g-h$ y $b-h$ como en `Octet.splitCost`.

Resulta $J\ge\max(0,(p-16)/5)$. Si $h\le-1/2$, se usa $C\ge3q/8$ y $X\le24+qe$. Si $h>-1/2$, $q\le2Y$ da $X\le12.03$. Para $h\le0$ sirve $C\ge0$. Para $h>0$ y $p\ge16$ se usa $C\ge-2pe$. Queda $h>0$, $p<16$, que fuerza $q\le12$ porque $v\le pe$. Si $q\le11$, $h\ge4e$ y $ph^2/2\ge2peh$. Si $q=12$ debe ser $p+w\ge13$, pues $X+Z_0=12(1-h)+4e\le(p+w)(1-h)$. En ese caso $h\le1/10$ y $\sigma\ge1/2$ pagan cualquier término negativo. Este último caso requiere la integridad de la suma lateral.

Puesto que $R+z=x+L+w-p$ y $x+L\ge12r-4$, la reserva de (1) da
$$
 2(1+e)e\,|P(R,z)|\le J .
$$
La salida sigue por reflexión. Si los dos cortes extremos tienen marca, el incremento de $2(1+e)eP$ se paga por (1) con $M(x,p)+M(y,q)+M(z,w)$. Si ninguno tiene marca no se gasta nada.

Asignamos el valor cero a los cortes sin marca y sumamos las comparaciones con el corte de tres posiciones después. Las marcas no pueden estar a distancia uno o dos porque cada suma de tres anchuras consecutivas supera $d$. Al sumar, un corte marcado aporta cada una de sus dos contribuciones una vez. Un corte sin marca vecino de una marca entrega su coste entero una vez, y en los demás se usa como máximo dos veces la mitad del coste no negativo. Esta contabilidad está formalizada en `Octet.allocation` y `Octet.all`. Los precios se cancelan y queda
$$
 0\le\sum_i E(a_i,a_{i+1})=2(1+e)(3-e)\left(\sum_i a_i-8rn\right).
$$
Se obtiene así la desigualdad anunciada.

## 8. Alcance de la verificación y reproducción

Es una prueba por tramos de la desigualdad escalar, con aritmética racional de las constantes. Los únicos datos de la construcción interior son las pendientes de la sección 3 y la regla (7). La construcción y el control adicional de los obstáculos se han ejecutado en Python con fracciones exactas. No hay bucle sobre rangos, periodos ni multiplicadores que fundamente la conclusión. Hay 165 tipos de pérdida ordenados en (7). Las 5970 intersecciones adicionales de intervalos de `assure_heights` son un control independiente de la regla. No hay que cargar una lista de certificados de la clasificación.

**Lean 4.37.1.** Hay 18 módulos de esta nota y dos dependencias. El paquete verifica el reparto cíclico, el tratamiento de los extremos, el paso de los contactos a las parejas, la geometría de los pasos, las pendientes de las proyecciones, la comparación (11), las excepciones y la suma de piezas en ambas orientaciones. `Octet.lower` tiene como hipótesis `limit` y `splitAll` para un precio, en la convención $f=-P$. La identificación de (12) con esas hipótesis, incluidos la construcción de los ocho perfiles, sus coeficientes y el argumento de subdivisión finita en tramos de afinidad, se da aquí en papel con la aritmética racional adjunta. **No se afirma haber formalizado en Lean el teorema incondicional completo.** Las 68 consultas de axiomas dan solamente `propext`, `Classical.choice` y `Quot.sound`.

Desde la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce48.sh
```

Para comprobar por separado las identidades numéricas basta `python3 controls48.py` con la biblioteca estándar y las aserciones activas. Los diez ejemplos finales son palabras de siete capas con contactos enteros. Las dos ventanas con $(p,q,w)=(10,13,1)$ y $(13,11,1)$ dan igualdad en (1). Las palabras son controles de los empalmes y no intervienen en la demostración.
