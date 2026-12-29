# Erdős 612(ii) · Punto medio, polígono exacto de transporte y caída del precio angular

**Ivaj · Nota XXVII.** Investigación y redacción asistidas por IA. Se utilizan la reducción a contactos de Ivaj y el reparto de las notas XI–XXI. La clasificación computacional v30 se mantiene separada. En esta nota se demuestran leyes locales, una obstrucción y el ensamblaje de un criterio suficiente. **No se ha construido un precio que satisfaga todas las hipótesis del criterio.**

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 27`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 27 --export nota-27` y entre en `nota-27`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Tres resultados

* Una transformación afín lleva simultáneamente las ventanas marcadas de suma a lo sumo $3t+1$ a dos desigualdades homogéneas, para $t=7,8,9$ y $r\ge16$. Para $t=9$ el mayor intervalo simétrico en torno al punto medio que permite un mismo desplazamiento de las dos anchuras y del rango tiene semilongitud $19/5554$. La suma 29 impide incluso el punto medio con este tipo de transformación.
* Para $t=9$, el conjunto de las direcciones de los pasos de suma al menos 29, divididas por su coste, tiene una envolvente convexa exacta de once vértices. Cada vértice se realiza en una palabra de siete capas con los contactos enteros completos. Esto sustituye una infinidad de direcciones por seis pruebas de pendiente y sus reflexiones.
* Para el criterio de transporte con la reserva de la nota XXI, el cociente de la parte antisimétrica del precio por la diferencia de anchuras **debe disminuir** entre dos cortes de la misma suma. La obstrucción se da en cada rango $r=10000k$, con $k\ge1$, y en todos los rangos $r\ge1730000$. Solo emplea sumas hasta 28, con doce series que se pueden empalmar y un paso central. En particular elimina una familia de cúbicas y funciones cuadráticas a trozos, aunque se elijan coeficientes distintos en cada rango.

## 2. Punto de partida

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sea $d=3tr-t$. Una palabra de periodo $n>0$ consta de enteros $a_i,u_i>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
El objetivo es probar $\sum_i a_i\ge rtn$. En una ventana $L,x,y,z,R$ sean $p,q,w$ los excesos de $x,y,z$. Denotamos por $X=(x,L)$ y $Y=(R,z)$ los cortes. Se tiene
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad z=L+\beta,\quad
 \alpha=q-w,\quad\beta=q-p,
$$
$$
 qx\le pG,\quad qz\le wG,\qquad G=2rq-y=x+z+(2q-3t)r+t-q>0. \tag{1}
$$
Las parejas en (1) se siguen del contacto. Usamos el saldo $m=p+q+w-3t$ y las dos coordenadas de caída
$$
 U=(x+L)-(R+z)=p-w,\qquad V=(x-L)-(R-z)=2q-p-w .
$$
Para $t=7,8$ se marca $(A,B)$ si $2(A+B)<d$. Para $t=9$ se exige
$$
 A+B+9<14r,\qquad A+B+\max(A,B)<27r-9. \tag{2}
$$
Salvo en las secciones 5 a 8, basta la primera condición de (2). Suponemos ambas marcas y $r\ge16$. En Lean `Window` usa la versión débil y `Jump` las dos condiciones de (2).

## 3. Transferencia homogénea de los pasos con $m\le1$

Escribimos $E=2q-3t$. Si $m\le1$ las parejas implican $q\ge9,11,12$ respectivamente para $t=7,8,9$. Con $m\le0$ se tiene $E>0$. Para comprobarlo, de $G>0$ y de la marca se deduce $q\ge5$. Cuando $q<14$ se sustituye sucesivamente $q=5,\ldots,13$ en
$$
 q(x+z)\le (3t+1-q)G,\qquad
 m\le0\ \Longrightarrow\ q(x+z)\le (3t-q)G,
$$
usando $x+z=x+L+q-p$ y la marca de $X$. Para $q\ge14$ basta $t\le9$. Estas condiciones, junto con $p,w\ge1$ y $m\le1$, se llaman `legal`.

Para $0\le\lambda\le1$, restamos $\eta$ a cada coordenada y $\sigma$ al rango. Ponemos
$$
 A=x-\lambda\alpha-\eta,\qquad B=L+\lambda\beta-\eta,\qquad N=r-\sigma .
$$
Queremos que se cumplan simultáneamente
$$
 A,B\ge0,\qquad qA\le p(A+B+EN),\qquad qB\le w(A+B+EN). \tag{3}
$$
La diferencia entre la holgura de la primera desigualdad de pareja en (3) y la primera de (1) vale
$$
 H=\lambda(q-p)(q-w+p)-p(t-p+\sigma E)+\eta(q-2p).
$$
Para la segunda se intercambian $p,w$ y se cambia $\lambda$ por $1-\lambda$.

**Tercio central.** Si $m\le0$, $\sigma=1$ y $\eta=0$, basta $1/3\le\lambda\le2/3$. Para $D=q-p-w>0$ el valor de $3H$ en $1/3$ es
$$
 (p-D)^2+wD+2p(-m)>0.
$$
El coeficiente de $\lambda$ es positivo. Esta identidad vale para todo $t$ bajo $p,w\ge1$, $m\le0$ y $3t<2q$.

**Punto medio.** Para $m\le1$ basta tomar
$$
 \lambda=1/2,\qquad\eta=3/2,\qquad\sigma=4/3.
$$
En efecto, podemos sustituir $w$ por $3t+1-q-p$ para minorar $H$. Si $p>q$ ya se tiene $m=1$. Después de la sustitución,
$$
 6H=p(27t-15-16q)+q(6q-9t+6).
$$
Si el coeficiente de $p$ es no negativo, basta $p=1$ y las posibilidades $9\le q\le14$ con las cotas anteriores. Si es negativo, basta $p=3t-q$. El valor de $88\cdot6H$ entonces es
$$
 (44q+21-84t)^2+72(t-7)(t+1)+63.
$$
Por último, $x$ y $R$ son enteros positivos. Si son distintos su media es al menos $3/2$. Si son iguales, $q=w$ y $2q\le3t$. La segunda pareja da $x\ge(3t-2q)r+q-t\ge2$. Vale el argumento reflejado para $L,z$.

## 4. Frontera óptima para $t=9$

La elección
$$
 \boxed{\eta=8312/5554,\qquad \sigma=7608/5554,\qquad
 2758/5554\le\lambda\le2796/5554}
$$
sirve para $p+q+w\le28$. La positividad sigue del argumento anterior y de $\eta\le1+\min(\lambda,1-\lambda)$. Para la primera pareja sustituimos $w=28-q-p$ como antes. Los valores de $5554H$ en los extremos son
$$
 38p^2+(216030-15216q)p+q(5516q-68912),
$$
$$
 -38p^2+(217094-15216q)p+q(5592q-69976).
$$
Para $q=12,13,14$ ambas son no negativas en $1\le p\le15$ por monotonía o concavidad. Si $q\ge15$ basta el extremo inferior de $\lambda$, y allí basta $p=27-q$ por monotonía en $p$. Queda
$$
 (q-17)(20770(q-17)+8354)\ge0 ,
$$
donde importa que $q$ sea entero. Por afinidad basta comprobar los extremos de $\lambda$.

Para ver la necesidad, tomamos $r=43$, $d=1152$ y las palabras $[L,x,y,z,R,d,d]$ siguientes.

| $L,x,y,z,R$ | $p,q,w$ |
|---|---|
| $484,33,636,495,36$ | $1,12,15$ |
| $1,2,1150,14,1$ | $1,14,13$ |
| $1,430,731,8,414$ | $10,17,1$ |
| $517,31,605,527,37$ | $1,11,17$ |

Todas cumplen los contactos completos y las dos marcas estrictas. Para cubrir $1/2\pm\delta$ con un mismo $\eta,\sigma$, las dos primeras filas en $1/2+\delta$ y la tercera en $1/2-\delta$ obligan a
$$
 3\sigma+10\eta\ge19+22\delta,\quad \eta\le3/2-\delta,\quad
 70\sigma+3\eta\le101-182\delta .
$$
Por eliminación, $\delta\le19/5554$. La igualdad determina los dos desplazamientos indicados. Al admitir suma 29, la cuarta fila en el punto medio exige $5\sigma+9\eta\ge33$, incompatible con la segunda y la tercera. El resultado se limita a desplazamientos comunes en (3). Los ejemplos no son palabras deficitarias.

## 5. El polígono de las sumas a partir de 29

En adelante $t=9$. Para $m\ge2$ la envolvente convexa de $(U/m,V/m)$, sobre todas las ventanas con (1) y (2) y todos los rangos $r\ge16$, coincide con la de los puntos siguientes y sus reflejos $U\mapsto-U$.
$$
 (0,26),\quad(8,2),\quad(19,-1)/4,\quad(25,-9)/9,\quad
 (35,-23)/20,\quad(32,-22)/19 . \tag{4}
$$
La misma envolvente se obtiene imponiendo que cada ventana aparezca en una palabra con los contactos enteros completos.

**Demostración de las caras.** Se tiene $q\ge7$ por $G>0$ y $x+L+9<14r$. Sea $C=(27-2q)r+q-9$, de modo que $x+z=G+C$. Si $7\le q\le10$ se usa
$$
 G<(2q-13)r-p,\qquad (p+w-q)G\ge qC.
$$
Para $q=7,8,9,10$ esto da, en ese orden, $p+w\ge99,38,26,21$. Usando también $2x+L<27r-9$ y $qz\le wG$ resulta
$$
 (2q-w)G<q\big((4q-27)r+9-q-p\big).
$$
Al combinar, para $(q,w)=(8,1),(8,2),(9,1)$ obtenemos $p+w\ge42,39,27$, respectivamente. La integridad da el salto de una unidad en los valores límite. Valen las cotas reflejadas.

Sustituyendo $U=p-w$, $V=2q-p-w$ en las seis inecuaciones siguientes, bastan esas restricciones, $p,w\ge1$ y $m\ge2$.
$$
\begin{aligned}
 3|U|+V&\le26m, &9|U|-13V&\le46m,\\
 27|U|-71V&\le146m, &27|U|-185V&\le260m,\\
 3|U|-25V&\le34m, &-19V&\le22m.
\end{aligned}\tag{5}
$$
Para ver la eliminación, por reflexión tomamos $p\ge w$. A $q$ y $p+w$ fijos todas las partes izquierdas se maximizan con el menor $w$ permitido. Tras pasar el lado derecho a la izquierda, los coeficientes de $p+w$ a $q,w$ fijos son negativos. Para $q=7$ se puede tomar $w=1$ y $p+w=99$. Para $q=8$ se usan $(w,p+w)=(1,42),(2,39),(3,38)$. Para $q=9$ bastan $(1,27),(2,26)$ y para $q=10$ basta $(1,21)$. Para $q\ge11$ se toma $w=1$ y $p+w=\max(2,29-q)$, con dos expresiones afines en $q$. Así se obtienen (5). En Lean `facets` y `polytope` efectúan la eliminación entera.

Las seis fronteras de (5) en el semiplano $U\ge0$ unen los puntos consecutivos de (4) y el reflejo del último. Para verificar la inclusión inversa, cada dirección se escribe en el sector comprendido entre dos vectores consecutivos $(u_i,v_i)$ de (4) antes de dividir por su coste $m_i$. Si $e=v_1u_2-u_1v_2>0$, se toma
$$
 X=u_2 V-v_2 U,\quad Y=v_1 U-u_1 V,\quad e(U,V)=X(u_1,v_1)+Y(u_2,v_2).
$$
En ese sector $X,Y\ge0$ y su cara da $Xm_1+Ym_2\le em$. El origen está dentro del polígono. Por tanto el precio de cualquier forma lineal $aU+bV$ está acotado por $Km$ en todos los pasos de suma al menos 29 si y solo si
$$
 26b\le K,\quad 8|a|+2b\le K,\quad 19|a|-b\le4K,\quad
 25|a|-9b\le9K,\quad35|a|-23b\le20K,\quad32|a|-22b\le19K. \tag{6}
$$
La necesidad se realiza en el rango común $r=10000$ con estas seis palabras $[L,x,y,z,R,269991,269991]$, y sus inversiones.

| $L,x,y,z,R$ | $p,q,w$ |
|---|---|
| $974,1000,268018,1000,974$ | $1,27,1$ |
| $7150,121448,141410,7144,121438$ | $17,11,1$ |
| $6374,127280,136357,6364,127271$ | $20,10,1$ |
| $5017,130000,135000,5000,129992$ | $26,9,1$ |
| $7127,131313,131588,7098,131307$ | $37,8,2$ |
| $11028,128345,130653,11001,128340$ | $35,8,3$ |

Los lemas `corners` y `actual` verifican los contactos y las ventanas, y `optimal` la equivalencia de pendientes. La envolvente exacta se refiere a direcciones sin información de posición. No todos los vértices están disponibles en cada corte.

## 6. Ensamblaje cíclico

Sea $K>0$ un factor de escala. En un corte marcado $X=(A,B)$ ponemos $X^*=(B,A)$ y usamos la reserva de la nota XXI
$$
 M=\min(28r-18-2A-2B,d-2A-B,d-A-2B),\qquad
 H(X)=\frac{\max(r[M-30]_+,11r-12B)-4(A-B)}{4(3r-1)} .
$$
Para obtener la cota de la palabra basta un precio $P$ que cumpla las tres condiciones siguientes.

1. En todo corte marcado $-KH(X^*)\le P(X)\le KH(X)$.
2. Para $m\le1$ entre marcas se tiene $P(Y)-P(X)\le Km$.
3. Para cada par de cortes marcados $X,Y$ con coordenadas positivas hay $a,b$ que satisfacen (6) y
$$
 P(Y)-P(X)\le a\big(S(X)-S(Y)\big)+b\big(D(X)-D(Y)\big),
 \qquad S(A,B)=A+B,\quad D(A,B)=A-B.
$$

La tercera condición paga todo $m\ge2$ por (6). Por ejemplo, para un precio continuo afín a trozos, basta comprobar que en cada pieza sus coeficientes negados en $S,D$ cumplen (6). La media de las pendientes sobre una cuerda sirve para esa cuerda. Esto es suficiente y puede perder información de posición.

El criterio vale con cualquier alternancia de los dos tipos de paso. En una cadena $X_0\to\cdots\to X_j$ se obtiene por suma
$$
 0\le H(X_0)+\sum_i m_i+H(X_j^*).
$$
Se utiliza ahora la extracción cíclica previa `Spine.fromChecks` y `Sweep.negative`. Si la palabra fuera deficitaria habría una cadena marcada donde esta misma expresión es negativa. El lema `criterion` incluye la extracción, el telescopado, las dos reservas y la contradicción. En la otra normalización, el precio $(3r-1)P+K D$ tiene incremento a lo sumo $3K(rm+9-q)$ porque $3(rm+9-q)=(3r-1)m+D(Y)-D(X)$.

### Una manera de probar la segunda condición

Definimos $P(x,L)=F(6x-9,6L-9)$ y ahora $(A,B)=(3(x+R)-9,3(L+z)-9)$. Se puede usar una función $g$ tal que
$$
 F(A-3\alpha,B+3\beta)-F(A+3\alpha,B-3\beta)\le g(A,B,p,q,w).
$$
Para cada tipo `legal` basta $g\le Km$ en (3) con $N=6r-8$ y las coordenadas $(A,B)$ ya multiplicadas por seis, imponiendo además $A+B+77<84r$, $2A+B+81<162r$ y $A+2B+81<162r$. Estas tres desigualdades son consecuencias de (2) y la integridad. El resultado es `byMidpoint`. El paso se puede probar también por un método directo, sin usar $g$.

Dos fórmulas para mayorar la diferencia de $F$ ayudan a entender el obstáculo. Escribimos $D=A-B$, $S=A+B$.

* Si $F=D(a+bS+cS^2+eD^2)$, la diferencia es
$$
 -6V(a+bS+cS^2+3eD^2)-6UD(b+2cS)-54V(cU^2+eV^2).
$$
Como $V\ge8$ en los pasos de suma hasta 28, se puede quitar el último término para $c,e\ge0$.
* Si $F=f([aA-bB+c]_+^2-[aB-bA+c]_+^2)$ con $f\ge0,\ 3a\le11b,\ 3b\le11a$, se puede tomar
$$
 g=-12f\big((a\alpha+b\beta)[aA-bB+c]_+
             +(a\beta+b\alpha)[aB-bA+c]_+\big).
$$
En efecto $11\alpha+3\beta,3\alpha+11\beta\ge0$ y $[x-u]_+^2-[x+u]_+^2\le-4u[x]_+$ para $u\ge0$.

Las dos fórmulas y su suma son válidas como cotas de la diferencia. La sección siguiente prueba que ninguna combinación de esta clase con los signos indicados puede resolver el problema de la reserva.

## 7. La caída angular es necesaria

Sean $O(A,B)=P(A,B)-P(B,A)$ y
$$
 \rho(S,D)=\frac{O((S+D)/2,(S-D)/2)}{2D}\quad(D>0).
$$
Solo consideramos cortes enteros. No se supone que $P$ sea antisimétrico. Bastan las condiciones 1 y 2 de la sección anterior para el siguiente teorema.

**Teorema.** Supongamos
$$
 k\ge1,\quad 10000k\le r,\quad 7r\le70407k-214,\quad
 c=\left\lfloor27(r-10000k)/25\right\rfloor.
$$
Entonces, para $S=59686k-8$ y $D_1=32282k-2$,
$$
 \boxed{\rho(S,D_1)\le K\frac{3068k+c}{32282k-2}
      <\frac K{10}\le\rho(S,10).} \tag{7}
$$
En particular sirve $k=\lfloor r/10000\rfloor$ desde $r=1730000$, ya que $7\cdot9999\le407\cdot173-214$.

**Prueba.** La inversión de cualquier paso conservado e intercambio de coordenadas produce un paso del mismo coste. La condición 2 implica $O(Y)-O(X)\le2Km$. En el corte $(29843k+1,29843k-9)$ la terna $(5,15,5)$ intercambia las coordenadas con $m=-2$. Esto prueba la última desigualdad.

Ahora se parte de
$$
 (x_0,L_0)=(131600k-5+12c,\ 6800k-3+c).
$$
Es una marca y $4\le d-2x_0-L_0\le28$. Así $H(x_0,L_0)\le0$ y $O(x_0,L_0)\le0$ por las cotas en el corte y en su reflejo. Se recorren en orden las series siguientes. Cada copia lleva $(x,L)$ a $(x-\alpha,L+\beta)$.

| $p,q,w$ | copias | $p,q,w$ | copias |
|---|---:|---|---:|
| $(14,13,1)$ | $3306k+c$ | $(11,15,1)$ | $203k$ |
| $(11,15,1)$ | $237k$ | $(10,15,2)$ | $64k$ |
| $(14,13,1)$ | $384k$ | $(11,14,2)$ | $398k$ |
| $(12,14,1)$ | $682k$ | $(9,15,2)$ | $658k$ |
| $(14,13,1)$ | $384k$ | $(8,16,2)$ | $16k$ |
| $(12,14,1)$ | $384k$ | $(7,16,2)$ | $166k$ |

Se lee primero la columna de la izquierda de arriba abajo y después la derecha. El número de pasos es $6882k+c$, el saldo es $3068k+c$ y el corte terminal es $(45984k-5,13702k-3)$. El telescopado da la primera desigualdad de (7). La intermedia se sigue de $25c\le27(r-10000k)$ y $7(r-10000k)\le407k-214$.

Detallamos una comprobación reproducible de la admisibilidad, importante porque la serie cambia de terna once veces. Para una fila de $n$ copias que comienza en $(X,B)$ se pone
$$
 x=X-i\alpha,\quad L=B+i\beta,\quad y=d+p-x-L,\quad z=L+\beta,\quad R=x-\alpha
 \quad (0\le i<n).
$$
Basta comprobar en $i=0,n-1$ la positividad, (2) en ambos cortes y
$$
 v(x+p-1)+p(L+v-1)\le2rvp,\quad
 q(x+p-1)+p(y+q-1)\le2rqp,\quad
 q(z+w-1)+w(y+q-1)\le2rqw . \tag{8}
$$
Se usa $v=1$ hasta la octava fila inclusive y $v=2$ a partir de la novena. Los dos extremos bastan por afinidad en $i$. El corte siguiente se obtiene sustituyendo $i=n$ en $(x,L)$. En `MidBlocks` se sustituyen exactamente los coeficientes anteriores en (8) y se prueban las desigualdades lineales para **todo** $i$ en el intervalo. Para el paso central separado se usa $v=5$. En los empalmes el exceso previo es al menos $v$.

Estas condiciones admiten una realización en una palabra. Se escribe $L_0$, luego $x,y,z$ por paso, la primera coordenada del último corte y dos letras $d$. En cada par consecutivo interior (8) garantiza que la suma de los dos techos es a lo sumo $2r$, pues $\lceil x/p\rceil\le(x+p-1)/p$. Los extremos y las dos letras $d$ tienen clase uno por la definición del exceso. Los techos vecinos de esas letras también respetan la suma, usando (8) para la primera $x$ y la última $z$. Lo mismo se hace para el paso central independiente. Esta comprobación de cierre de los ejemplos es en papel. El programa de control construye los dos primeros ejemplos numéricos, verifica todos los contactos y repite la comprobación en la inversión. El precio se usa solo en las ventanas interiores. No se asigna a los ejemplos un saldo físico negativo.

**Consecuencia.** Una condición de crecimiento débil de $\rho(S,D)$ en $D>0$ es imposible, incluso en los cortes concretos de (7). Esto excluye la linealidad en $D$ y también la convexidad en $D>0$ de la parte antisimétrica a suma fija cuando se prolonga con valor cero en $D=0$.

Para la cúbica anterior basta $e\ge0$ para que el cociente crezca en sentido débil. Para la segunda familia se usa, para $t\ge0$,
$$
 [x+t]_+^2-[x-t]_+^2=4t[x]_+ + [t-|x|]_+^2 .
$$
A suma fija, después del cambio de coordenadas de la sección 6, aquí $x=(a-b)(3S-9)+c$ y $t=3(a+b)D$. El cociente $[hD-l]_+^2/D$ crece en sentido débil para $h,l\ge0$. Para comparar $0<D_0\le D_1$ cuando las dos partes son positivas se reduce a $(D_1-D_0)(h^2D_0D_1-l^2)\ge0$. Se concluye también para sumas finitas con coeficientes no negativos. **Este resultado solo limita métodos de precio con esta reserva y con la propiedad de crecimiento indicada.** El criterio general admite perfiles que disminuyen en (7).

## 8. Auditoría y alcance

El paquete contiene 94 módulos de dependencia y 14 módulos nuevos de Lean 4.37.1 con `Std`. Los 76 teoremas de los módulos nuevos se consultan en `Audit31.lean`. Cuatro consultas no usan axiomas y las 72 restantes declaran `propext`, `Classical.choice` y `Quot.sound`. Los argumentos lineales sobre desplazamientos o precios se formalizan con interos y denominadores comunes positivos. Los argumentos de afinidad real entre extremos, el paso de pendientes a cuerdas para una función afín a trozos y la realización de las series como palabras se han explicado en papel.

* `MidStep`, `MidSlack`, `MidTransfer` y `MidSharp` contienen la transferencia de las sumas pequeñas, sus ejemplos y los límites de los desplazamientos.
* `MidHeavy`, `MidVertices` y `MidPolar` contienen la envolvente exacta y la equivalencia de formas lineales.
* `MidPrices`, `MidPath` y `MidChain` contienen el criterio condicional y su aplicación cíclica desde los contactos.
* `MidRun`, `MidBlocks`, `MidNo` y `MidShape` contienen las series, las condiciones de empalme, (7) y las familias excluidas.

En una extracción limpia, con Lean 4.37.1 y Python 3 en la ruta, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce31.sh
```

Los ejemplos de `controls31.py` son independientes de Lean. Se verifican las diez ventanas de siete capas, dos palabras completas de acceso de 20 650 y 20 737 capas con sus inversiones, los pasos centrales y los extremos de las series de dos rangos mayores. Ningún control numérico interviene en las demostraciones generales.

El problema que queda es construir un precio que permita la caída (7), o justificar otra amortización. En particular, la envolvente (5) es óptima para formas sin dependencia de la posición, pero la condición 3 de la sección 6 puede ser demasiado estricta para tratar toda cuerda. El ajuste natural consiste en conservar la posición de las caras extremas de (5), especialmente las de $q=11,10$, y explotar la curvatura de signo opuesto en la región interior. La prueba analítica uniforme de $t=9$, la de $t=8$ y la clasificación completa siguen abiertas en estas notas.
