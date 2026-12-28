# Erdős 612(ii) · Transporte cíclico entre ternas deficitarias

**Ivaj · Undécima nota analítica · Borrador para revisión.** Investigación, redacción y comprobación asistidas por IA. Se usan la equivalencia escalar y los trabajos previos de Ivaj, incluida la [rama analítica hasta la quinta nota](https://github.com/Ivaj1/erdos-612-even-case/tree/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes). El paquete incorpora las notas octava a décima y sus pruebas locales.

## Qué queda demostrado

Sea $t=9$ y $r\ge16$. Se conservan únicamente las ternas marcadas de suma estrictamente inferior a 27. Entre el final de una y el inicio de la siguiente puede haber una sucesión arbitraria de tramos marcados y huecos de cualquier longitud. Cuando hay al menos un hueco, el saldo de **todo ese enlace** es como mínimo
$$
 c(r)=\max\left(0,\min\left(\left\lfloor\frac{r-11}{7}\right\rfloor,
                          \left\lfloor\frac{2r-52}{7}\right\rfloor\right)\right).
$$
Se obtiene además una cota dependiente de las dos anchuras de cada extremo y su fase módulo tres. La pérdida fija de esta cota se paga una vez por extremo, con independencia del número de huecos intermedios. Se demuestra un procedimiento para recuperar también el crédito no usado en el interior.

Sean $Q$ el número de ternas conservadas, $L$ la suma de sus pérdidas enteras y $b$ el número de enlaces que contienen huecos. Sea $T$ el número de pasos marcados que queda al contar las $Q$ ternas y todos los pasos de los enlaces sin hueco. En una palabra deficitaria se tendría simultáneamente
$$
\boxed{\quad b\ge1,\quad c(r)b+3\le L\le11Q,\quad
31T+44Q-4L+27\le(75r-115-9c(r))b.\quad} \tag{1}
$$
Por ejemplo, si $r\ge88$ basta $Q\le b$ para excluir el déficit. Para $r\ge41$ basta, de manera más general, $11Q\le b\lfloor(r-11)/7\rfloor+2$. Los criterios son globales, de modo que puede haber muchos más pasos difíciles en un tramo que en otro. Se admiten todas las mezclas de etiquetas.

Se da la cantidad **mínima** de crédito que se tiene que poder transportar por cada corte de una sucesión de saldos garantizados. La fórmula contempla la vuelta completa y capacidades distintas en cada corte. Se comprueba en Lean desde las hipótesis escalares la suficiencia de esta circulación y las exclusiones (1).

**Límite.** Queda abierta la garantía universal de que los saldos disponibles bastan. La regla que usa solo los dos cortes de cada enlace paga las palabras de 982 y 1388 capas de las notas anteriores. Se exhiben palabras admisibles de 145 y 151 capas en las que pierde 18. La versión que conserva los pagos interiores resuelve ambos ejemplos. Para la primera regla hay familias de longitud arbitraria en que la vuelta queda pagada pero el crédito requerido en un corte crece sin límite, incluso en rango fijo. Los ejemplos distinguen fallos de una regla de pago de un fallo de la cota de diámetro.

## 1. Punto de partida

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

En adelante $d=27r-9$, $K=3r-1$. Las anchuras $a_i$ son enteras positivas, periódicas de periodo $n>0$. Se exige
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le2r,
 \qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,
$$
donde $[x]_+=\max(0,x)$. En particular $q x+p y\le2rpq$ para vecinos $x,y$ de excesos $p,q$. Se conservan los contactos completos. Algunas de las transferencias locales solo requieren las parejas.

En el corte $i$ escribimos $X_i=(a_{i+1},a_i)=(A,B)$, $X^*=(B,A)$, $D(X)=A-B$. Se marca si $A+B<14r-9$ y $A+B+\max(A,B)<d$. Las marcas consecutivas distan al menos tres. Una separación de tres da un paso marcado. Una separación mayor da un hueco. Los saldos y la variación son
$$
 J(i,s)=\sum_{j=1}^{s}(u_{i+j}-9),\qquad
 \delta(i,s)=D(X_{i+s})-D(X_i),\qquad
 J(i,s)=\delta(i,s)+3\sum_{j=1}^{s}(a_{i+j}-9r).\tag{2}
$$
La última igualdad telescopa. Los saldos se suman sin duplicar extremos y $J(i,n)=3(\sum_{j=0}^{n-1}a_j-9rn)$.

En un paso $(L,x,y,z,R)$, los excesos en $x,y,z$ son $p,q,w$. Se pasa de $X=(x,L)$ a $X'=(R,z)$, con
$$
 a=q-w,\quad b'=q-p,\quad R=x-a,\quad L=z-b',\quad
 m=p+q+w-27,\quad v=D(X)-D(X')=3(q-9)-m .
$$
Aquí $L$ local es una anchura y $a$ sin índice es un salto. El saldo del paso es $m$. Un paso **rojo** significa que ambos cortes están marcados y $m<0$. Las notas anteriores prueban que una palabra deficitaria tiene al menos uno. Los dos cortes de un rojo cumplen
$$
 \max(A,B)\le8r-14,\quad A+B\le10r-20,\qquad
 2\max(A,B)\le15r-21.\tag{3}
$$
La primera pareja de desigualdades define la banda.

Denotemos
$$
 M(X)=\min(28r-18-2A-2B,\ d-2A-B,\ d-A-2B),\quad
 R_0(X)=\max(r[M(X)-30]_+,11r-12B),\quad
 h(X)=\frac{R_0(X)-4D(X)}{4K}.
$$
Utilizamos tres hechos ya demostrados.

* Un hueco de $X$ a $Y$ cumple $J\ge h(X^*)+h(Y)$, por `Spacing.fallback`.
* Un tramo marcado de $X$ a $Y$ con $m\ge0$ en todos sus pasos cumple $J+h(X)+h(Y^*)\ge0$, por `Spine.plainPaid` y `Spine.moment`.
* Para ese tramo $J+h(X)\ge0$ si $Y$ está en la banda. Por reflexión $J+h(Y^*)\ge0$ si $X$ está en la banda. Se usa `Spine.anchor`, con los contactos laterales cuando se necesitan.

Las cargas $h$ pueden ser negativas. Solo cancelamos una carga cuando aparece con el signo contrario en la **misma** frontera.

## 2. Dos precios explícitos de transporte

Sean
$$
\begin{aligned}
 U(A,B)&=(d-2A-B)/25,& V(A,B)&=(14r-9-A-B)/14,\\
 W(A,B)&=(579r-428-28A-182B)/854,&
 T_0(A,B)&=[d-2A-26B]_+/140,\\
 Z&=\min(r+56,2r+15)/14 .
\end{aligned}
$$
Usaremos
$$
 F=\min(U,V,W)+T_0-11/2,\qquad
 P=\min(Z,V,U,U\circ *)-21/4,\qquad
 B_0=\max(0,F,P). \tag{4}
$$
El precio $B_0$ se utilizará en los extremos próximos a los rojos. El término $T_0$ da más crédito cuando la segunda anchura es pequeña. Lean multiplica todos estos precios por $42700$.

**Lema.** En toda marca, $F\le h$ y $P\le h$. Para cada paso marcado con $m\ge0$,
$$
 F(X')-F(X)\le m,\qquad P(X')-P(X)\le m. \tag{5}
$$
Valen también las versiones reflejadas. En ambos cortes de cada rojo, en la orientación correspondiente y en la opuesta, $P=Z-21/4$.

### Comparación con la reserva

Pongamos $M=M(X)\ge1$. Se tiene $\min(U,V,W)\le M/25$ por las condiciones de marca, incluyendo $W\le(d-A-2B)/25$. También $140T_0\le[M-25]_+$, pues $B\ge1$. Para $P+21/4$ basta $M/25$. Usamos
$$
 2D\le d-M-3B,\qquad R_0\ge r[M-30]_+,\qquad R_0\ge11r-12B .
$$
Para $P$ se toma la semisuma de ambas cotas de $R_0$ y se sustituye $[M-30]_+\ge0$ si $M\le30$ o $[M-30]_+=M-30$ si $M\ge30$. Se obtiene $4K(M/25-21/4)\le R_0-4D$. Para $F$, si $M\le25$, basta $D/K\le9/2$. En otro caso se usa la media ponderada con pesos $4/7,3/7$ en el orden anterior. Se obtiene
$$
 4K(33M/700-5/28-11/2)\le R_0-4D .
$$
Véanse `support` y `coverage`. Estas comparaciones no autorizan sustituir $h$ por su parte positiva en una marca arbitraria.

### Zona de las ternas de suma a lo sumo 27

Por los pares, con $H=x+z+(2q-27)r+9-q=2rq-y$,
$$
 H>0,\quad qx\le pH,\quad qz\le wH,\quad q(x+z)\le(p+w)H.
$$
En pasos marcados $q\ge7$. Si $m\le0$, $q\ge14$ y $p+w\le27-q$. Por ello
$$
 (2q-27)(x+z)\le(27-q)((2q-27)r+9-q).
$$
Para $q=14$ resulta $x+z\le13r-65$ y $x,z\le12r-60$ por los dos pares individuales. Para $q=15$ resulta $x+z\le12r-24$ y $x,z\le11r-22$. Para $16\le q\le18$ se tiene $q-9\ge2q-27$, y para $q\ge19$ basta $27-q\le8$. En ambos casos $x+z\le11r-11$. Como $a,b'>0$, sustituyendo estas cotas en (4) se obtiene $P=Z-21/4$ en ambos cortes.

Para $F$ se necesita el recorte oblicuo
$$
 3x-11L\le25r-11.\tag{6}
$$
En efecto, $qx\le p(x+L+(2q-27)r+9-p)$. Se puede aumentar $p$ hasta $26-q$, pues la diferencia es el producto de $26-q-p$ por un factor no negativo. Así
$$
 (2q-26)x\le(26-q)(L+(2q-27)r+q-17).
$$
Para $q=14$ se toma además $x+L\le13r-67$. Para $q=15,16$ basta $L\ge1$. Para $q\ge17$, la diferencia entre $(2q-26)(25r-11+11L)$ y tres veces el segundo miembro de la última desigualdad es
$$
 (q-16)(6q-91)r+(25q-364)L-11(2q-26)-3(26-q)(q-17)\ge0 .
$$
Para verificar el signo puede reemplazarse $r$ por 16 y $L$ por uno y expandir en $q-17$. En (6) se tiene $W\le U,V$. Es aquí donde conviene emplear simultáneamente $A$ y $B$.

### Incrementos

En el caso $m=0$, $2a\le13b'$ y $a\le13b'$. Por tanto $W$ y $T_0$ no aumentan. Como $W$ realiza el mínimo inicial, esto paga $F$. Ya se ha probado que $P$ es constante en ese paso.

Para $m\ge1$ los cambios de $U,V,W$ son respectivamente
$$
 (2a-b')/25,\qquad (a-b')/14,\qquad(2a-13b')/61.
$$
Se suma a cada uno una cantidad a lo sumo $[a-13b']_+/70$ para tratar $T_0$. La variación de un mínimo está acotada usando el término que lo realiza al inicio. Sin la corrección, los tres cambios son a lo sumo $m$. Para $P$ se incluye el reflejo con cambio $(a-2b')/25$ y sus cotas inferiores donde se invierte la orientación.

Damos detalles del control de la corrección. Para $7\le q\le12$, los límites inferiores de $p+w$ son, por orden, $40,38,26,21,18,16$. Se deducen de $q(x+z)\le(p+w)H$ y $x+z\le14r+q-11$ como en `Spine.lowSum`. Desde $q=13$ bastan $p,w\ge1$ y $m\ge1$. Si alguna de las tres cotas con corrección excede $m$, las desigualdades lineales anteriores implican una de estas alternativas.

* $q=12,p\le15$, o $(p,q,w)$ es $(13,13,2)$ o $(14,13,1)$, o $q=11,p\le17$, o $q=10,p\le20$. En todos estos casos $T_0(R,z)=0$. Se usa $qx\le pH$ con la cota superior de $p$ y $R=x+w-q$. En los dos casos de $q=13$ se usa además $qz\le wH$.
* Solo falla la tercera estimación, con $(p,q)=(16,12)$ o $(18,11)$. Los pares implican $T_0(R,z)=0$ o $V(x,L)<W(x,L)$. En esta última alternativa el tercer término no puede ser mínimo al inicio.

Las disyunciones son consecuencias de desigualdades sobre enteros. En `Lips.lean`, dentro de `E612.Loop`, se usan las cotas de $p+w$ y aritmética lineal, y `restricted` prueba las exclusiones geométricas. La separación no requiere consultar una lista de ventanas. Así se obtienen (5) y la misma afirmación para $B_0$ cuando $m\ge0$.

## 3. Suma sobre cualquier número de huecos

Sean $i,i+3+k$ inicios consecutivos de rojos en el orden físico y $X=X_{i+3}$, $Y=X_{i+3+k}$. El enlace objeto de estudio es el intervalo de longitud $k$ entre esos dos cortes. Puede tener longitud cero. Todo paso marcado contenido en él tiene $m\ge0$.

**Caso con al menos un hueco.** El enlace empieza con un tramo marcado de $X$ a $U$ y termina con uno de $V$ a $Y$. Se admiten tramos de cero pasos. En el primero, (5) reflejada y la comparación en el extremo $U^*$ dan $J_1+h(U^*)\ge\max(F(X^*),P(X^*))$. El anclaje de la sección 1 da además $J_1+h(U^*)\ge0$ por (3). En el último se obtiene $J_f+h(V)\ge B_0(Y)$. Por cada tramo intermedio de $C$ a $E$ se tiene $J+h(C)+h(E^*)\ge0$. En cada hueco se deducen las mismas dos cargas que se han sumado en los tramos. El orden de las coordenadas en cada corte es esencial. Por tanto
$$
 \boxed{J(i+3,k)\ge B_0(X^*)+B_0(Y)\ge 2[Z-21/4]_+.} \tag{7}
$$
La inducción `openHole` extrae el primer tramo y su hueco. `pass` financia el resto desde la entrada, por inducción sobre la longitud física restante. `across` cierra por el otro lado. Esto trata también los huecos cuya longitud es múltiplo de tres, pues se comprueba la presencia de **todas** las marcas de la progresión.

**Caso sin hueco.** La longitud es $k=3s$ con todas las marcas. Para todo paso, incluido uno rojo, vale
$$
 5v+9m=15(q-9)+4m\ge31 .\tag{8}
$$
Para $q\le12$ se usan los límites de la sección 2. Con $q=13$ se tiene $m\ge1$. Con $q\ge14$ basta $m\ge q-25$. En consecuencia, con $\delta=D(Y)-D(X)$,
$$
 J(i+3,k)\ge\max\left(0,B_0(Y)-B_0(X),B_0(X^*)-B_0(Y^*),
                         \left\lceil\frac{31s+5\delta}{9}\right\rceil\right). \tag{9}
$$

En ambos casos sea $z$ el primer miembro inferior explícito, es decir, la suma de los dos precios de (7) o el máximo de (9). Usamos
$$
 G=\delta+3\left\lceil\frac{z-\delta}{3}\right\rceil,\qquad
 \omega=m_i+G.
$$
Así $G\le J(i+3,k)$ por (2). Si hay hueco, $G\ge\lceil2[Z-21/4]_+\rceil=c(r)$, incluso en los umbrales. Los lemas `rounds` y `model` verifican la aritmética.

### Cierre de la vuelta

Sean $W_\circ=\sum\omega$, $L=\sum(-m_i)$ sobre los $Q$ rojos. Por construcción
$$
 c(r)b-L\le W_\circ\le3\left(\sum_i a_i-9rn\right),\qquad W_\circ\equiv0\pmod3 .
$$
En los rojos se puede reemplazar 31 en (8) por $75+4m_i$ porque $q\ge14$. En todo enlace con hueco, (3) da $D(Y)-D(X)\le15r-23$. En los restantes se usa (9). Como las variaciones de $D$ de los rojos y todos los enlaces se cancelan en una vuelta,
$$
 31T+44Q-4L+\big(9c(r)-5(15r-23)\big)b\le9W_\circ .\tag{10}
$$
El sentido de la desigualdad usa el crédito **garantizado** $G$ de cada enlace. Si la palabra es deficitaria, $W_\circ\le-3$. Como $L\le11Q$ y $T\ge Q$, (10) fuerza $b>0$ y da (1). La extracción, la rotación y el empalme final están en `Stops`, `Tariffs`, `Lap` y `AuditTrail`. El teorema `circuit` parte de los contactos. No se requiere que el periodo sea coprimo con tres.

## 4. Transporte con capacidades en todos los cortes

Sea $w$ la lista cíclica de los saldos $\omega$ o de otros saldos inferiores certificados en el mismo orden. Para cualquier lista lineal $s$, definimos
$$
 N(s)=\max_{t\text{ prefijo de }s}(-\sum t).
$$
El prefijo vacío está permitido. De forma equivalente $N([])=0$ y $N(x::s)=[N(s)-x]_+$. Para concatenación $uv$,
$$
 N(uv)=\max(N(u),N(v)-\sum u).
$$
La cantidad necesaria al entrar en un intervalo $s$ si se quiere salir con al menos $y\ge0$ es $\max(N(s),y-\sum s)$. Cada paso exige disponibilidad no negativa y permite descartar sobrantes. Se sigue por inducción, o por `possible`.

Si el corte se sitúa entre $u$ y $v$, con $w=uv$, la cantidad mínima para una vuelta es $N(vu)$. Dada una capacidad $C(u,v)$ en cada corte, existe un reparto periódico si y solo si
$$
 \boxed{\sum w\ge0,\qquad N(vu)\le C(u,v)\quad\text{para todos los cortes }w=uv.} \tag{11}
$$
Para la necesidad se recorre la cola y luego la cabeza. Para la suficiencia se toma como crédito precisamente $N(vu)$. Si $w=uxv$, la fórmula de concatenación y $\sum w\ge0$ dan $N(vux)\le N(xvu)+x$. Es la condición local de entrega. Ambos extremos de la representación lineal reciben $N(w)$, así que la última arista tampoco introduce crédito. Si $\sum w<0$, para $s\ge1$ vueltas el requisito es $N(w)-(s-1)\sum w$, que diverge. Véanse `capacity`, `joint` y `repeatLoss`.

El criterio (11) resuelve la distribución para unos saldos dados. La cuestión matemática para (ii) es asegurar la suficiencia de los saldos en toda palabra admisible.

## 5. Cómo recuperar pagos dentro de los enlaces

Para un subintervalo con saldo real $J$, elijamos dos valores de frontera $e,f$. Un asiento de importe $p$ certifica
$$
 p\le J+e-f .
$$
Al concatenar se exige que el valor final de un subintervalo sea exactamente el inicial del siguiente. Se suman entonces los importes. Con ambos extremos exteriores nulos, el total es una cota del saldo físico. Para los mismos dos valores de frontera se puede tomar el máximo de dos cotas.

En la prueba de (7) se toman las fronteras en orden $0,-h(U^*),h(C),\ldots,h(V),0$. Los tramos de los extremos acreditan los dos precios de (7). Los huecos y los tramos intermedios garantizan cada uno cero en la escala con fronteras. Se permite mejorar cada una de esas cantidades. En un tramo sin rojo ni hueco se dispone de (9), con el redondeo y el ajuste $e-f$. En cada hueco se dispone de las cotas de la décima nota. En particular para un hueco de variación $\delta$ y suma de reservas $\mathcal R$ se puede usar cualquier entero $g$ con
$$
 g\equiv\delta\pmod3,\qquad 4(K(g-3)+\delta)<\mathcal R .
$$
El asiento es $g+e-f$. Los huecos de separadores estrechos admiten además la estimación de `Spacing.cash`. Se puede redondear de nuevo al ensamblar subintervalos, respetando la congruencia del saldo **antes** de sumar la corrección de frontera.

El tipo `Receipt` usa valores de frontera multiplicados por $4K$ e importes multiplicados por $42700\cdot4K$. `legal` comprueba todas las reglas. `Service` enlaza los pagos mejorados con los rojos y `paid` y `assembled` los acoplan a la circulación. No se suman dos copias de la reserva de un corte. La opción de usar (7) completa sigue disponible con `basicService`.

## 6. Cuatro pruebas de esfuerzo y una familia sin límite de crédito fijo

Todas las palabras de esta sección tienen $r=200,d=5391$. La condición de contacto se cumple incluso por la desigualdad suficiente $k_i+k_{i+1}\le400$ en todos los pares.

### Dos recorridos con el mismo precio en los extremos

En la palabra $a$ de 982 capas de la novena nota hay 111 rojos de pérdida total 115. Entre ellos hay un solo enlace con hueco. Tiene longitud 583 y variación 2608. Los dos extremos, en la orientación de (7), son $(1429,125)$. Se obtiene
$$
 z=\frac{4791300}{42700}>112,\qquad
 2608+3\left\lceil\frac{z-2608}{3}\right\rceil=115.
$$
Los enlaces restantes tienen saldo cero. La regla da $W_\circ=0$ frente al saldo real 39. El crédito inicial mínimo para el orden desde el primer rojo de la lista es 114.

En la palabra de 1388 capas de la décima nota hay dos enlaces de este tipo, de longitudes 583 y 7, ahora con 222 rojos y pérdida 230. Los extremos garantizan 115 en cada uno. Se recupera así la media sin utilizar la magnitud del hueco rico. La división anterior por tramos y huecos tenía saldos $-35,-6,-35,4765$. Aquí los pasos de los dos flancos se integran en el enlace de 583 capas. El segundo enlace, de longitud siete, paga mucho más de lo necesario.

### El precio de ignorar el interior

Con índices desde cero en $a$ se toman
$$
 E=(a_{420},\ldots,a_{562},2d,2d),\qquad
 Z'=(392,875,4132,a_{420},\ldots,a_{562},4132,875,392,2d,2d).
$$
Son palabras de 145 y 151 capas, de superávit de anchuras 15455 y 15453. La parte común consta de 47 rojos consecutivos con pérdida 51. En una orientación empieza en $(864,399)$ y termina en el corte permutado. En $Z'$ se ha añadido un paso de suma 27 a cada lado. En ambos casos la regla de (7) usa
$$
 z=1386500/42700,\qquad \delta=930,\qquad G=33,
$$
y da $W_\circ=-18$. En $E$ el enlace tiene cuatro capas y saldo 46416. En $Z'$ el enlace tiene diez capas y saldo 46410. El contraejemplo se mantiene incluso cuando los extremos del enlace están separados del hueco.

En el primer caso el hueco tiene $\delta=930$, $R_0=605200$ por extremo. En el segundo tiene $\delta=966$, $R_0=603600$ por extremo. En ambos se verifica $4(599\cdot501+\delta)<2R_0$ y $504\equiv\delta\bmod3$, por lo que se garantizan 504 unidades. Los dos pasos añadidos de $Z'$ permiten cobrar cero independientemente. Así, solo con los pagos de la sección 5 se alcanza un saldo de al menos 453 en cada palabra. Esto impide descartar sistemáticamente el interior de un enlace.

### Transporte de varias vueltas parciales dentro del mismo periodo

Sea $P'=(1,14,5379,14,1,2d,2d)$. Para cada entero $s\ge1$ se concatena
$$
 E^{18s}(P')^s .
$$
Se obtienen $2617s$ capas y superávit de anchuras $292563s$. Las dos anchuras $2d$ de cada final separan los recorridos. En los cuatro tipos de unión, las dos anchuras exteriores contiguas a ese par conservan sus excesos propios. Los excesos en las dos posiciones de anchura $2d$ son $3d+B$ y $3d+C$, donde $B,C$ son las anchuras inmediatamente anterior y posterior al par. Cada una tiene conteo uno. Los escaneos `Convoy.chambers` y `Convoy.joins` verifican los interiores y las cuatro uniones, con su orientación y sus marcas. Cada $P'$ aporta un rojo de pérdida cinco. Los enlaces entre partes aportan 33 si ambas son $E$, 335 si ambas son $P'$ y 184 si son distintas. Salen del mismo redondeo de (7), con $(864,399)$ o $(14,1)$ en cada extremo. En particular $b=19s$, $Q=847s$, $L=923s$.

Los primeros $18s-1$ ejemplares de $E$ tienen saldo comprimido $-18$ cada uno. El último tiene $133$, el paso de $P'$ que cierra hacia $E$ aporta $179$ y cada otro $P'$ aporta $330$. En el orden físico son primero los $s-1$ saldos de $330$ y al final el de $179$. La suma es $6s$. La mayor pérdida parcial dentro de un ejemplar de $E$, antes de cobrar el enlace, es 50. Por tanto el crédito mínimo justo al comenzar la lista es
$$
 18(18s-1)+50=324s+32 .
$$
Este es un ejemplo de deuda arbitrariamente larga **para los saldos comprimidos**. Los huecos físicos reales tienen grandes excedentes. La familia no refuta un límite para un método que los conserve. La prueba del cálculo de la lista se encuentra en `Convoy.unlimited`. El argumento que identifica esa lista con la concatenación de las palabras está en esta sección. `controls12.py` comprueba además el orden físico directamente.

## 7. Auditoría y alcance pendiente

Con Lean 4.37.1, Python 3 y una terminal POSIX, desde el directorio descomprimido, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce12.sh
```

La reproducción compila 88 módulos locales, incluidos 14 nuevos. Usa únicamente `Std`, las fuentes incluidas y la biblioteca estándar de Python. Las 59 consultas de `Audit12.lean` devuelven cuatro comprobaciones sin axiomas y 55 que solo usan `propext`, `Classical.choice` y `Quot.sound`. Las palabras de prueba son controles independientes. Los resultados generales no se deducen de ellas. La conexión de las definiciones con el grafo y la interpretación de las listas de los ejemplos se explican en papel, con las dependencias indicadas. La comprobación sobre la palabra de multiplicador diez y rango 16 de Ivaj se mantiene como control negativo por medio de `controls10.py`.

La parte pendiente de este método se puede formular con precisión. De un ciclo deficitario se obtiene la lista negativa de (10). Para la misma palabra, todo reparto mejorado legal de la sección 5 sigue teniendo saldo negativo. Bastaría garantizar, para cada palabra con rojos, una única vuelta en la que se pudiesen elegir esos pagos con suma no negativa. La sección 4 determina entonces el transporte de manera explícita. El ejemplo de 145 capas impide demostrarlo con (7) y (9) solas. Queda por cubrir el caso de cadenas densas de rojos, muchos pasos alineados y huecos que apenas pagan sus extremos. La cota (1) restringe la pérdida y la longitud **en promedio por enlace con huecos**, sin garantizar la suficiencia de pagos.

No se deduce aquí la fórmula general para los demás multiplicadores ni para los rangos inferiores. Continúan vigentes los resultados parciales de la octava nota y las limitaciones de la [clasificación de referencia de Ivaj](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md) respecto del objetivo de dar una demostración puramente analítica. No se supone monotonía en el multiplicador. En particular, esta nota no prueba la excepción de rango doce para diez.
