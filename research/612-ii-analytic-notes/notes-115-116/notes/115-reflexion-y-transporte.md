# Erdős 612(ii) · Reflexión y transporte entre reservas compartidas

**Ivaj · Nota CXV.** Con asistencia de IA en investigación matemática, programación, comprobación y redacción. Se conservan las construcciones de CI y CXIV como controles. En la demostración general no se usa el inventario de v30.

## Qué se ha demostrado

Para $2\le r$ y $1\le t\le r$ se reduce la ausencia de déficit en **todas** las palabras a dos desigualdades de capacidad sobre recorridos. El reparto se determina por una regla de propagación que parte de cero. Una carga transmitida entre demandas sólo puede ser uno de los enteros de $0$ a $2t-2$. Las cadenas intermedias tienen longitud libre y pueden acumular saldos mucho mayores en valor absoluto. Las dos desigualdades, que figuran en (10), son necesarias y suficientes. Si se cumplen, la sección 5 da una fórmula para reconstruir un precio común a todas las mezclas. No se afirma unicidad.

Las cotas de carga son 16 para nueve y 18 para doce con diez. La nota aporta además una estimación conjunta de los dos flancos de toda demanda, y precisa por qué un reparto directo basado en ella puede reservar de más. Se prueba que en $(12,10)$ una sola reserva compartida está exactamente agotada por dos cadenas mixtas de treinta pasos y obliga a seis valores del precio. En dos rangos con signo negativo se identifican mecanismos distintos.

**Límite.** Sigue abierto demostrar (10) en los parámetros positivos deseados. La fórmula de reconstrucción depende de esas desigualdades. La nota no establece por sí sola la clasificación analítica ni el signo positivo buscado para $t=9$ desde $r=16$ y para $(12,10)$ mediante este método.

[Guía de esta entrega](../README.md) · [Auditoría y fuentes](../AUDIT.md)

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se eligen las constantes $C,N$ en función de $r,t$ antes de cuantificar sobre los grafos de orden al menos $N$. Se cita la equivalencia anterior, en particular `eventual_iff`, `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Cortes y reflejos

Una capa $X=(x,p,k)$ consta de anchura, exceso positivo y conteo. Ponemos $d=t(3r-1)$ y $m=rt$. Se exige $1\le x\le 2d$, $1\le k=\lceil x/p\rceil\le 2r$. Se escriben $a_X=x$, $u_X=p$, $k_X=k$ y
$$
  T_X(Y)=[a_Y-(2r-k_X)u_Y]_+.
$$
El centro $X$ pasa la prueba $C(A,X,Y)$ cuando satisface los límites anteriores y
$$
 a_A+x+a_Y=d+p,\qquad x+T_X(A)+T_X(Y)\le kp.
$$
Las palabras se leen periódicamente y se exige la prueba en cada centro. El fallo significa que $\sum(a_i-m)<0$ en una vuelta. La relajación de parejas $x/p+y/w\le 2r$ para capas vecinas $X,Y$ de excesos $p,w$ se sigue de los contactos. Si $p\le w$, se usan $x\le k_Xp$ y $x+y\le k_Xp+(2r-k_X)w$. El otro orden invierte las capas.

Un extremo orientado $I=(A,X)$ apunta desde una frontera $A$ hacia la primera capa interior $X$. Es **activo** si $A$ satisface los límites y existe una terna entera $Y$ con $C(A,X,Y)$. En `live`, este testigo auxiliar no necesita satisfacer por separado los límites de una capa. La prueba $C$ comprueba los límites de su centro. Lo llamamos **reflejable** si existe $V$ tal que
$$
 a_V=a_A,\qquad C(X,V,X),\qquad T_X(V)\le T_X(A).                    \tag{1}
$$
Sólo hay una posibilidad para el exceso de $V$, a saber $a_A+2x-d$. La última comparación conserva el contacto conjunto en $X$.

En un intervalo con extremos $A,B$ e interior no vacío $W$, el coste es
$$
 K(A,W,B)=a_A+a_B-2m+2\sum_{X\in W}(a_X-m).
$$
Si los dos extremos se reflejan hacia el interior, se obtiene una palabra de periodo $2(|W|+1)$ y coste de vuelta $K$. Se cambian ambos extremos como en (1) y se vuelve por $W$ en sentido inverso. El razonamiento sigue siendo válido si el interior es una sola capa. En ese caso los dos cobros en ella disminuyen o se mantienen. No se hace este paso con interior vacío.

Los costes se suman al concatenar en una frontera. En tres pasos de capa, de $A$ a $B$ pasando por $X,Y$, se obtiene
$$
   c=u_X+u_Y-2t.                                                      \tag{2}
$$
Bastan las ecuaciones de anchura de $X,Y$. Agrupando dos pasos de este tipo se recupera la diferencia de altura de seis capas de CXIV. En adelante la palabra «paso» designa (2).

### La alternativa de reflexión

Si $C(P,X,A),C(X,A,Z),C(A,Z,Q)$ y $t\le r$, al menos uno de $(A,X),(A,Z)$ es reflejable. Es `Ash.alternative`, con todas las condiciones enteras.

Sean $x\ge z$, $\delta=x-z$, $a=a_A$, $u=u_A$, $k=k_A$, $s=ku-a$ y $T_X=T_A(X)$, $T_Z=T_A(Z)$. Los conteos de cualquier pareja suman a lo sumo $2r+1$. Si la suma fuese al menos $2r+2$, entonces $T_X(A)>u_A$ y $T_A(X)>u_X$ para la pareja $X,A$. Las dos holguras son menores que sus respectivos excesos y no pueden cubrir ambos cobros. Si
$$
  2T_X\le s+k\delta,
$$
se refleja por $X$. El nuevo exceso es $u+\delta$, de modo que el conteo no sube. Si baja, ambos cobros del nuevo centro son nulos por la cota de conteos. Si no baja, sirve la desigualdad escrita. Cuando $\delta=0$ se puede elegir el lado con menor cobro.

Tras resolver aparte el empate de anchuras, si falla la desigualdad anterior se tiene $\delta>0$, $T_X-T_Z>k\delta$ y $s>k\delta$. Sea $D=2r-k$. Se tiene $k_X=D+1$. Si también $k_Z=D+1$, ambos cobros son positivos y $u_Z>u_X$, pues $T_X-T_Z=\delta+D(u_Z-u_X)$. En consecuencia $T_X>\max(k,D)=h$. Tanto $u_X$ como $u$ son mayores que $h$, por $T_X\le u_X$ y $T_X\le s<u$. Ahora
$$
 d=(k-1)u+2x-\delta-s>(k-1)u+2D u_X\ge(4r-k-1)h\ge r(3r-1).
$$
La primera desigualdad usa $2T_X>s+k\delta$. En la última, la diferencia es $(r-k)(5r-k-1)$ si $k\le r$ y $(k-r)(3r-1-k)$ si $k\ge r$. Se contradice $t\le r$. Así $k_Z+k\le 2r$. Reflejar por $Z$ con exceso $u-\delta$ conserva el conteo $k$ porque $(k-1)u<a<k(u-\delta)$. Los cobros con $Z$ se anulan.

### Del ciclo a un bloque mínimo

Existe una palabra deficitaria si y sólo si hay un intervalo de distancia $6(n+1)$ con ambos extremos reflejables hacia dentro y $K<0$. Esta equivalencia vale incluso para $t>r$. Para la ida se repite la palabra hasta obtener un interior de $6j+3$ capas con coste ordinario menor que $-6d$. Se incluyen sus dos vecinas, conservando sus anchuras, y se rodea todo por paredes de anchura $2d$. Una vecina de anchura $a$ junto a un interior de anchura $x$ pasa a tener exceso $d+a+x$ y conteo uno. Su exceso no baja. Al reflejar la pared por esa vecina, la pared tiene exceso $d+2a$ y conteo menor que $2r$. El contacto de la vecina con el interior cuesta a lo sumo $x$, cubierto por su holgura. El gasto añadido cabe en el margen elegido. La vuelta es el reflejo ya probado. Véanse `Ash.grow`, `pad`, `sixes` y `test`.

Para el resto de este apartado suponemos de nuevo $t\le r$. Se elige el menor número de pasos de tres entre todos los intervalos negativos reflejables y se escribe $b<0$ para su coste. En cada unión interior, con altura acumulada $H$, reflejar hacia el prefijo implica $H\ge0$, y reflejar hacia el sufijo implica $H\le b$. Se aplica la alternativa, luego ocurre exactamente una opción. En la primera caída a altura negativa, el coste del paso es a lo sumo $b$ y como mínimo $2-2t$. Por tanto
$$
 2-2t\le b\le-1 .
$$
La reflexión da una palabra simétrica de periodo múltiplo de seis con este coste de vuelta. No se acota aquí el periodo. Los enunciados `crossing`, `dropPoint` y `symmetric` incluyen la extracción de los pasos y los dos extremos del recorrido.

## 2. Un precio para los dos sentidos

En las secciones 2 a 6 presentaremos los precios en **unidades ordinarias**, que pueden ser semienteras. El código guarda los precios y costes de transporte multiplicados por dos. La excepción son `limit`, `pool` y `Load`, que ya usan enteros en unidades ordinarias. El coste $K$ y el paso (2) también se definen sin ese factor.

Dos extremos activos $I=(A,X)$ y $J=(B,Y)$ son **compatibles** si existe $Q$ con anchura común $a_A=a_B=a_Q$, prueba $C(X,Q,Y)$ y
$$
 T_X(Q)\le T_X(A),\qquad T_Y(Q)\le T_Y(B).
$$
Se escribe $I\sim J$. Se puede entonces unir cualquier tramo de un lado con cualquiera del otro. Esto incluye contactos con holgura compartida. El caso $I\sim I$ es exactamente (1). Al cambiar $A,B$ por $Q$ se conservan las pruebas en $X,Y$, y la alternativa da que al menos un lado es reflejable si $t\le r$.

Un paso con extremos $I=(A,X),J=(B,Y)$ exige $C(A,X,Y),C(X,Y,B)$ y los límites de $A,B$. Es distinto de una unión compatible. El paso gasta $c$ de (2), la unión no gasta nada.

**Criterio.** La ausencia de palabras deficitarias equivale a la existencia de un precio $P$ en los extremos activos con
$$
 \begin{array}{ll}
 P(I)+P(J)\ge0 & (I\sim J),\\
 P(I)+P(J)\le c & (\text{paso }I,J).
 \end{array}                                                          \tag{3}
$$
En particular $P(I)\ge0$ en un extremo reflejable. Para $t\le r$ se puede exigir $P(I)\le0$ en los demás. Para la suficiencia se suman los pasos. Cada unión interior tiene suma de precios no negativa, al igual que las dos fronteras reflejables. Se aplica la sección 1. En Lean se cambian primero las dos fronteras por sus testigos de reflexión para certificar que son activas.

Para la necesidad, en ausencia de déficit, pongamos
$$
 f(a)=[3t-2a]_+,\qquad C_a=a+d+f(a)-2m .
$$
Al lado de $X$ una frontera de anchura $a$ puede convertirse en una capa de exceso $a+x+f(a)$, de conteo uno, seguida por una pared reflejable de anchura $d+f(a)$. La prueba de la pared usa
$$
 d+f(a)\le(2r-1)(2a+f(a)).
$$
En el vecino $X$ el nuevo cobro se anula si $k_X<2r$, y vale $a$ con ambas fronteras si $k_X=2r$. El coste de extender la frontera hasta la pared es $C_a\ge0$.

Sea $D(I)$ el mínimo entre $C_{a_A}$ y los costes $K$ de todos los intervalos con interior no vacío que empiezan por $I$ y terminan en un extremo reflejable. Todos son al menos $-C_{a_A}$ por la pared. Sea $E(I)$ el mínimo entre $C_{a_A}$, el cero si $I$ es reflejable y los costes de dichos intervalos que empiezan en algún $J\sim I$. Los mínimos existen por integralidad y las cotas. Se tiene
$$
 E(I)\le D(J)\ (I\sim J),\qquad D(I)\le c+E(J)\ (\text{paso }I,J).
$$
En la segunda comparación se prolonga el paso con la pared, con un reflejo inmediato o con el intervalo de un vecino compatible. La simetría de las dos comparaciones prueba (3) con
$$
 P(I)=\tfrac12(D(I)-E(I)).                                             \tag{4}
$$
El valor absoluto es a lo sumo $C_{a_A}$. Para $X$ fijo y anchura $a_A$ fija, al crecer $T_X(A)$ se restringen las salidas y aumentan las opciones compatibles, de modo que el precio es no decreciente. Cuando $t\le r$ se puede sustituir $P$ por $\min(0,P)$ en extremos no reflejables. La alternativa impide que los dos lados de un empalme se trunquen a la vez, y el lado reflejable tiene precio no negativo. La monotonía se conserva porque (1) persiste al aumentar el presupuesto. Véanse `forward`, `orient`, `interval`, `criterion` y `signedCriterion`.

## 3. Tres clases de pasos

En lo sucesivo suponemos $t\le r$. Los vértices del transporte son sólo los extremos activos reflejables. Hablaremos de un vecino de un extremo no reflejable para indicar cualquier vértice compatible con él. Siempre hay alguno, pues la construcción de la pared y la alternativa dan uno en `partner`.

* Un paso con dos extremos reflejables $I,J$ da una **reserva** de cuantía $c$ compartida entre ellos.
* Con un extremo reflejable $I$ y otro que no lo es, se dibuja un **paso mixto** $I\to J$ de coste $c$ para cada vecino $J$ del segundo. El coste puede tener cualquier signo.
* Si ninguno es reflejable y $c<0$, se tiene una **demanda** $b=-c$ entre cualquier elección $I,J$ de vecinos de los dos extremos. Si $c\ge0$ en esta clase no hay que cobrar nada.

La ausencia de déficit equivale a que exista una función semientera $F\ge0$ sobre los vértices tal que
$$
 \begin{array}{rl}
 F(I)+F(J)\le c &\text{en cada reserva},\\
 F(I)\le c+F(J) &\text{en cada paso mixto},\\
 F(I)+F(J)\ge b &\text{en cada demanda}.
 \end{array}                                                        \tag{5}
$$
En efecto, basta restringir (3) a los vértices y usar la compatibilidad. A la inversa, en cada extremo no reflejable póngase el negativo del menor precio $F$ de sus vecinos. El mínimo existe y (5) vale para la elección simultánea de los minimizadores. Se recupera (3). Son `fund`, `recover`, `settle` y `bank`.

### Una reserva aislada nunca es negativa

Esto vale para todo $r\ge2$, incluso sin $t\le r$. Sean $X,Y$ las capas interiores de anchuras $x,y$ y excesos $p,w$, con $p\ge w$. Escribamos $\alpha=x/p$, $\beta=y/w$. Se tiene $\alpha+\beta\le2r$. Las reflexiones y las parejas de cada lado dan
$$
 \begin{aligned}
 d&\le y+(2r-1)p+(2r-\alpha)(x-y),\\
 d&\le x+(2r-1)w+(2r-\beta)(y-x).
 \end{aligned}
$$
Si $x\le y$, sumamos. El término adicional $(\beta-\alpha)(x-y)$ es no positivo. Además
$(x+y)(p+w)\le 2(xw+yp)\le4rpw$, de donde $x+y\le r(p+w)$. Por tanto $2d\le(3r-1)(p+w)$.

Si $x\ge y$, se tiene $2y\le r(p+w)$ por $y(p+w)\le xw+yp$. Para $x\ge p$, $2r-\beta\ge1$ y la segunda comparación da $d\le y+(2r-1)w$. Si $x<p$, da $d\le x+(2r-1)w$ y basta $2x\le r(p+w)$. En ambos casos $p+w\ge2t$. Esta prueba es `both` y `supplyOk`. En particular un bloque negativo reflejable de distancia múltiplo de tres necesita al menos dos pasos.

## 4. Transporte hasta una reserva

Una ruta mixta sigue cualquier número finito de pasos mixtos, incluido cero, sumando sus costes. Se dice que un vértice $I$ tiene **límite** $z$ en cada una de estas situaciones.

1. $z=2t-2$.
2. $z=0$ si $I$ no interviene en ninguna demanda.
3. Hay una ruta $I\to K$ de coste $u$ y $z=u+C_{a_K}$. Aquí $a_K$ designa la anchura de frontera del vértice $K$.

Un **fondo común** $W(I,J;z)$ se obtiene escogiendo dos rutas $I\to K$, $J\to M$ de costes $u,v$ y una reserva entre $K,M$ de cuantía $c$. Su importe es $z=u+v+c$. Se admiten rutas que se cortan, se repiten o regresan a su origen.

Es suficiente y necesario que haya valores semienteros $G\ge0$ en los orígenes con
$$
 G(I)\le z \ \text{para cada límite},\qquad
 G(I)+G(J)\le z \ \text{para cada fondo común},\qquad
 G(I)+G(J)\ge b \ \text{para cada demanda}.                            \tag{6}
$$
Desde (4) y (5) se toma $G(I)=\min(2t-2,F(I))$ en los vértices incidentes en una demanda y cero en el resto. Toda demanda satisface $1\le b\le 2t-2$ por (2). El recorte conserva su cobertura. Las cotas superiores salen sumando las rutas y usando (5) o el coste de la pared.

A la inversa se transporta por la fórmula
$$
 F(K)=\max\bigl(\{0\}\cup\{G(I)-u\mid I\to K\text{ por una ruta mixta de coste }u\}\bigr).
                                                                         \tag{7}
$$
Hay cota superior $C_{a_K}$ y los valores son semienteros, así que el máximo se alcanza. En todo vértice la ruta vacía da $F(K)\ge G(K)\ge0$ y permite realizar incluso un máximo cero. Alargar una ruta prueba la desigualdad mixta de (5). Escoger dos rutas que realicen sendos máximos y aplicar el fondo común demuestra la desigualdad de reserva. La demanda se hereda de $G$. Esto impide gastar dos veces el mismo fondo sin imponer disjunción artificial de rutas. Véanse `seed`, `carry` y `globalRule`.

## 5. Eliminar la elección del reparto

Se generan cargas **enteras** por las tres reglas siguientes. No se elige precio alguno.

* Se admite $0$ en todo vértice.
* Si hay una demanda $b$ entre $I,J$ y un límite $0\le z<b$ en $J$, se admite $b-z$ en $I$.
* Si hay una demanda $b$ entre $I,J$, un fondo $W(J,K;z)$ y una carga ya admitida $y$ en $K$ con $0\le z-y<b$, se admite en $I$ la carga
$$
             b-z+y.                                                     \tag{8}
$$

La tercera regla resta del fondo de $J$ lo que ya necesita $K$. Las cargas resultantes están en $[0,2t-2]$, aunque la prueba de admisión puede recorrer una cadena arbitrariamente larga. Escribimos $x\in\mathcal L(I)$ para indicar que $x$ se obtiene por una derivación finita. Definimos
$$
 \begin{aligned}
 L(I)&=\max \mathcal L(I),\\
 U(I)&=\min\bigl(\{z:z\text{ es límite en } I\}\cup
      \{z-y: W(I,J;z),\ y\in\mathcal L(J)\}\bigr).                       \tag{9}
 \end{aligned}
$$
En la fórmula de $U$ necesitamos las dos desigualdades del teorema para garantizar que el mínimo está bien definido.

**Teorema de transporte** (`Ash.transport`). Para $1\le t\le r$ y $r\ge2$, la ausencia de palabras deficitarias equivale exactamente a
$$
 \boxed{\begin{aligned}
 x&\le z &&(x\in\mathcal L(I),\ z\text{ límite en }I),\\
 x+y&\le z &&(x\in\mathcal L(I),\ y\in\mathcal L(J),\ W(I,J;z)).
 \end{aligned}}                                                       \tag{10}
$$

*Necesidad.* Si hay un reparto (6), toda carga en $I$ es a lo sumo $G(I)$ por inducción. En (8), $G(K)\ge y$ implica $G(J)\le z-y$ y por tanto $G(I)\ge b-z+y$. La segunda regla usa el límite directamente. Se aplican las cotas de (6).

*Suficiencia.* Por (10) los candidatos al mínimo en (9) son enteros mayores o iguales que $L(I)$. El límite constante asegura que el conjunto es no vacío. Así
$$
 0\le L(I)\le U(I)\le 2t-2 .
$$
Para una demanda $b$ entre $I,J$, si $U(J)<b$, el mínimo que lo realiza permite aplicar la segunda o tercera regla, luego $L(I)\ge b-U(J)$. Si $U(J)\ge b$, la desigualdad es inmediata. En un fondo compartido $W(I,J;z)$ se tiene $U(I)\le z-L(J)$. Intercambiando los dos vértices en ambas relaciones y promediando, se obtiene (6) para
$$
 \boxed{G(I)=\tfrac12\bigl(L(I)+U(I)\bigr).}                            \tag{11}
$$
Por (7) y (3) se cubre el ciclo entero. Las pruebas `bounded`, `compelled`, `envelope` y `midpoint` incluyen los casos de igualdad y las repeticiones. No se usa un teorema externo de programación lineal.

La prueba se aplica tanto si el eventual fallo es una ruta mixta demasiado barata, como si es una incompatibilidad entre cargas de orígenes diferentes. En particular, una vuelta mixta de coste negativo podría repetirse hasta violar la primera línea de (10) con carga cero. Acotar las cargas no permite truncar las rutas.

## 6. Una desigualdad de flancos y su límite

Supongamos además $4t-4\le 3r$. Consideremos un paso de coste negativo con ambos extremos no reflejables y cualquier elección de vecinos compatibles, es decir, una demanda. Sean $X,Y$ sus capas interiores de anchuras $x,y$ y excesos $p,w$. En los dos empalmes efectivos, los centros exteriores tienen anchuras $d+p-x-y,d+w-x-y$ y excesos $q,s$. Entonces
$$
                  q+s\ge 2t.                                          \tag{12}
$$
Esto vale para todo el rango de nueve desde 16 y para doce con diez.

**Prueba.** Podemos tomar $p\ge w$. La hipótesis es $S=p+w\le2t-1$. Tras sustituir los centros por los efectivos, sus dos contactos interiores siguen siendo admisibles y los extremos siguen sin reflejarse. Si $p+x-y\ge2q$, se puede reflejar el centro izquierdo por $X$. Su exceso al hacerlo es al menos el doble del actual y cubre los dos cobros por la comparación de la sección 1. Por tanto $p+x-y<2q$.

Si $q+s\le2t-1$, se sigue $x-y\le a=4t-5-p$ con $a\ge0$. Escribamos $H=xw+yp\le2rpw$ y $m_0=d+w-x-y$. Las parejas con los centros efectivos implican
$$
 m_0 p\le(2rp-x)q,\qquad m_0 w\le(2rw-y)s .
$$
Multiplicar respectivamente por $ws$ y $pq$, sumar y usar $4qs\le(q+s)^2$ da
$$
 4m_0pw\le (4rpw-H)(2t-1).
$$
Por otra parte,
$$
 2(x+y)pw-SH=(p-w)(xw-yp)\le a pw
$$
porque $xw-yp\le aw$. Sustituyendo $m_0$ y usando $0\le H\le2rpw$ resulta
$$
 4(d+w)\le 4r(2t-1)+2r[2S-(2t-1)]_++2a.
$$
Esta cota es imposible. En efecto, $[2S-(2t-1)]_+\le S\le2t-1$, de modo que el segundo sumando es a lo sumo $2r(2t-1)-2(2t-1-S)$. La diferencia entre el lado izquierdo y la cota así ampliada es $6r-8t+8+2w>0$. Son `small`, `harmonic`, `widthSum`, `slope` y `flanks`.

Para un vecino reflejable $I=(A,X')$ sea $M(I)=a_A+2a_{X'}-d$. Si $I,J$ reciben la demanda $b=2t-p-w$ se tiene $M(I)+M(J)=2(q+s)-p-w$. Por (12), los valores
$$
   G_0(I)=\min(2t-2,[M(I)-t]_+)
$$
en los vértices de demanda, y cero en el resto, cubren todas las demandas, como verifica `flankPay`. Esta regla no garantiza el ajuste a las reservas.

### Dos controles exactos

Las entradas son parejas (anchura, exceso). El conteo se obtiene por techo.

| $(r,t)$ | $X$ | $A$ | $Y$ | $Z$ | $B$ |
|---|---|---|---|---|---|
| $(16,9)$ | $(128,8)$ | $(175,12)$ | $(132,8)$ | $(124,16)$ | $(183,8)$ |
| $(12,10)$ | $(108,9)$ | $(143,13)$ | $(112,9)$ | $(104,17)$ | $(151,9)$ |

En cada fila $A,X,X,A$ tiene extremos no reflejables y crea una demanda en dos copias del mismo vértice $(A,Y)$. El paso $A,Y,Z,B$ tiene ambos extremos reflejables y sólo aporta seis. La asignación $G_0(A,Y)$ ya pide siete. Esto refuta esa asignación incluso con rutas vacías. Las pruebas `first` y `second` incluyen los contactos y la pertenencia del vértice al soporte de la asignación. El ejemplo no contradice (12) ni descarta el punto medio (11).

## 7. Tres comportamientos en diez

Los recorridos proceden de las palabras explícitas de CI con $t=10$. La nota actual separa su funcionamiento por reservas. En cada fila las dos rutas terminan en una reserva de importe diez. Se usa la numeración cíclica de `controls122.py` con origen cero y se cuentan los pasos mixtos de tres capas.

| $r$ | Primer origen y sentido | Segundo origen y sentido | Longitudes | Costes | Fondo |
|---|---|---|---|---|---|
| 11 | $62,+$ | $7,-$ | 27 y 27 | $-10,-3$ | $-3$ |
| 12 | $74,+$ | $13,-$ | 30 y 30 | $-1,-9$ | $0$ |
| 16 | $16,+$ | $54,-$ | 38 y 0 | $-8,0$ | $2$ |

En 11 el fondo ya falla para dos cargas cero. En 16 el primer origen $I=((377,18),(62,6))$ tiene una demanda de diez consigo mismo, por las dos capas interiores $(49,5)$. El fondo de dos junto con una carga inicial cero transmite $10-2=8$ a $I$. Esa carga y el cero inicial violan el mismo fondo. Por (10) hay palabras negativas, resultados ya conocidos por CI. Aquí se prueban de nuevo mediante `elevenFails` y `sixteenFails` sin usar su déficit como entrada.

En 12, para **cualquier** solución de (5), ambos precios iniciales son cero. En los dos vértices finales son respectivamente 1 y 9. Al sumar todas las desigualdades queda igualdad, por lo que cada paso es exacto. Los mínimos de los costes parciales de las dos rutas son $-85$ y $-96$. Los precios en $((87,10),(265,18))$ y $((48,8),(301,17))$ deben ser 85 y 96. `pinned` expresa los seis valores en unidades dobles. La condición es necesaria para cualquier solución y la prueba no presupone que exista una. El empate del periodo de 122 capas no excluye una palabra distinta de menor media.

## 8. Alcance y reproducción

El paquete incluye 39 módulos Lean, 29 nuevos en el espacio `E612.Ash`. Las pruebas principales de las secciones 1 a 7 parten de `Large.Counter` y están verificadas en Lean. La lectura de los trayectos concretos usa comprobaciones por reducción en el núcleo sobre las secuencias explícitas. Esos trayectos ilustran y restringen el criterio. Ninguna verificación de trayectos individuales interviene en la demostración de `transport`. Los ejemplos en Python permiten contrastar los datos. El mismo script genera los recorridos concretos de `AshPaths.lean`. Un [control separado](../checks/paths.py) los reconstruye desde los ficheros Lean de CI. La equivalencia previa entre grafos y palabras se cita y no se recompila en este paquete.

Con Lean 4.37.1, Python 3.10 o posterior, un intérprete POSIX y las utilidades de verificación, ejecutar desde `notes-115-116`

~~~sh
set -e
python3 verify.py --export 115 nota-115
cd nota-115
sha256sum --quiet -c SHA256SUMS
sh reproduce122.sh
~~~

El script `reproduce122.sh` compila desde las fuentes en un directorio temporal vacío, regenera los datos de `AshPaths.lean` a partir de CI, compara las 144 consultas con `audit122.txt` y coteja los controles con `examples122.txt`. En la auditoría limpia 129 consultas usan sólo `propext`, `Classical.choice` y `Quot.sound`, cuatro sólo `propext` y once no dependen de axiomas. Se comprueban además los ejemplos alternantes de CXIV, los precios rechazados y los recuentos de demandas y fondos en los siete periodos de CI. La recompilación conjunta de toda la serie anterior queda fuera del paquete de CXV.

**Qué falta.** Es preciso controlar por desigualdades uniformes los costes de las rutas mixtas al llegar a las paredes y a las reservas emparejadas, incluyendo la iteración de (8). En 12 cualquier estimación que pierda margen en las dos rutas de la sección 7 necesita recuperar exactamente esa pérdida. En nueve (12) garantiza el pago bruto de las demandas, pero los controles de la sección 6 impiden usarlo directamente para concluir (10). El criterio con cargas presupone $t\le r$. Para $t>r$ sigue disponible (3) sin la restricción de signo en las caras no reflejables. Se mantienen los rangos analíticos e híbridos anteriores, sin deducir nuevos umbrales generales ni monotonía en $t$.

La [nota CXVI](116-cadenas-y-reparto-interior.md) elimina las paredes del criterio final y refuerza la estimación de los flancos.
