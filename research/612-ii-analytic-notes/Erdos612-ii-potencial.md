# Erdős 612(ii) · Reserva en los extremos y un potencial fijo para el multiplicador nueve

**Ivaj · Quinta nota analítica · Contribución parcial.** Investigación, comprobaciones, formalización y redacción asistidas por IA. Continúa las [cuatro notas y la adenda](https://github.com/Ivaj1/erdos-612-even-case/tree/428e1f426ff650e8be3659a7e3df556b97e457a9/research/612-ii-analytic-notes). Se usan la reducción escalar y el criterio de contacto de Ivaj y las fuentes previas del repositorio. La construcción geométrica se inspira en las superficies de [v17](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V17.md) y [v18](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V18.md).

## Resultados

Para $t=9$ y $d=27r-9$ se obtienen dos resultados de alcance distinto.

* **Desde $r=700$ se pagan los caminos completos**, con ambos flancos y cualquier orden de ventanas. Se prueba así la cota de media $9r$ y, por la reducción escalar previa, la respuesta positiva en ese dominio. Es una demostración híbrida. Un único potencial racional de **150 vértices y 274 triángulos** sirve para el intervalo infinito. La comprobación externa de los coeficientes sigue siendo necesaria. La superficie general de v18 usaba 1333 vértices y 2608 caras desde $r=1600$ con otra reserva. La clasificación positiva en sí ya figura en el trabajo previo.
* **Desde $r=71$ se paga todo intervalo que empiece y termine con sumas a lo sumo 27**, con cualquier mezcla intermedia. Se elimina la pérdida interior del resultado desde 500 de la adenda y se amplía el tramo que aquella pagaba desde 71. Para un camino cualquiera se da una desigualdad con las reservas efectivas de ambos extremos. En particular, si falla el pago, al menos uno de los extremos, orientado hacia el centro, empieza un flanco positivo no vacío y satisface $A>9r$, $B<2r$. La comparación usa 286 etiquetas y 62 intervalos racionales independientes de $r$.

El criterio de transporte paga la palabra de 8524 capas de la adenda. Una palabra nueva de 2446 capas muestra por qué el criterio por sí solo no termina la prueba. Siguen fuera del cierre uniforme aquí propuesto los rangos $16\le r<700$ de $t=9$. El resultado no proporciona una prueba analítica completa del apartado (ii).

## 1. Reducción utilizada

Sean $a_i$ anchuras positivas periódicas, $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $k_i=\lceil a_i/u_i\rceil$. El contacto de cinco capas exige $k_i\le2r$ y
$$
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+ +[a_{i+1}-(2r-k_i)u_{i+1}]_+ \le k_i u_i .
$$
Usamos $[z]_+=\max(0,z)$. En una ventana $(L,x,y,z,R)$ de excesos interiores $(p,q,w)$ escribimos $(A,B)=(x,L)$ y $(A',B')=(R,z)$. Por la ecuación de las ternas y las desigualdades de pares de `Ledger.pair`,
$$
x+y+z=27r-9+q,\quad A'=A-a,\quad B'=B+b,\quad
a=q-w,\quad b=q-p,
$$
$$
qx+py\le2rpq,\qquad qz+wy\le2rqw. \tag{1}
$$
Con $S=A+B$, $D=A-B$, $m=p+q+w-27$, $K=3r-1$, el coste es
$$
c=m+(9-q)/r,\qquad \Delta D=-(a+b)=m-3(q-9),\qquad 3rc=Km+\Delta D .
$$
La reflexión invierte el paso y permuta las coordenadas de cada corte, así como $p,w$. Conserva $m,c$.

Un corte está marcado si
$$
\ell=\min(14r-9-S,(27r-9-S-A)/2,(27r-9-S-B)/2)>0.
$$
Tomamos $\rho=[\ell-15]_+/6$. En caminos entre cortes marcados basta probar
$$
\rho_{\rm inicial}+\sum c+\rho_{\rm final}\ge0. \tag{2}
$$
Esta es la reducción de `Ledger` y `Cycle` de la tercera nota. El precio orientado disponible puede ser mayor. De forma equivalente para el uso que sigue, basta exhibir una función $F$ con $|F|\le\rho$ y $\Delta F\le c$ en cada paso marcado. Se usa el precio $-12rF$ en `Ledger.Covered`. Las órbitas cerradas se pagan por telescopado. La aplicación de esta reducción al grafo usa el criterio escalar del repositorio, que no se reconstruye aquí.

## 2. Prueba uniforme desde 700

### Geometría y soporte

Pongamos $N=r-2$ y $H=698$. En el sector $A\ge B$ usamos
$$
d_0=(A-B)/N,\qquad z_0=B/N.
$$
El polígono $Q$ está dado por
$$
d_0,z_0\ge0,\quad d_0+2z_0\le14,\quad 2d_0+3z_0\le27 .
$$
Sus vértices son $(0,0),(27/2,0),(12,1),(0,7)$. En `compact700.json` cada fila $(X,Y,T,v)$ da el punto $(X/T,Y/T)$ y la altura $v/10^{11}$. Las ternas de índices empiezan en cero. Sea $P$ la interpolación afín por triángulos. Definimos
$$
F(A,B)=N P(d_0,z_0)
$$
dentro de este sector y de $Q$, cero fuera del polígono en ese sector y $F(A,B)=-F(B,A)$ en el otro.

En todos los vértices se comprueba
$$
0\le P\le\min\left(\frac{14-d_0-2z_0}{6},
\frac{27-2d_0-3z_0}{12}\right),\qquad P(0,z_0)=0.
$$
Por afinidad se mantienen las desigualdades. La función es continua, incluida la diagonal y los dos lados externos. Al deshacer el cambio de escala las constantes restadas a $14r$ y $27r$ son 28 y 54. Para $\rho$ bastan 24 y 39. Así $|F|\le\rho$.

El verificador comprueba que cada triángulo tiene determinante positivo, cada arista interior aparece una vez en cada sentido y la cadena exterior recorre los cuatro lados una vez en sentido positivo. Esto prueba la cobertura. En efecto, la suma de los índices de las fronteras alrededor de un punto fuera de las aristas es el número de interiores que lo contienen, y por cancelación coincide con el índice de la frontera de $Q$. El cierre da las aristas. La positividad y el apareamiento exacto impiden solapamientos, cruces internos y aristas colgantes. Las alturas coinciden en los vértices comunes y, por interpolación, en las aristas comunes.

### De un paso entero a dos semiplanos estrictos

Sea $h=2q-27$ y recorramos $(A_s,B_s)=(x-sa,L+sb)$, $0\le s\le1$. Eliminando $y$ en (1) se obtiene
$$
b x\le p(L+hr+9-p),\qquad a z\le w(R+hr+9-w).
$$
La forma $p(B_s+hN)-bA_s$ tiene incremento $b(p+a)$. En el extremo inicial es al menos $-p(2h+9-p)$. Por ello, si
$$
G(p,q,w)=1+\max\{0,\ p(2h+9-p),\ p(2h+9-p)-b(p+a)\},
$$
la forma es estrictamente mayor que $-G(p,q,w)$ en todo el segmento. Se procede igual desde el otro extremo. Como $N\ge H$, en la parte del segmento con $A_s\ge B_s$ son necesarias las dos condiciones estrictas
$$
\begin{aligned}
U&=H[-b d_0+(2p-q)z_0+ph]+G(p,q,w)>0,\\
W&=H[w d_0+(2w-q)z_0+wh]+G(w,q,p)>0.
\end{aligned} \tag{3}
$$
El uno adicional en $G$ permite separar incluso contactos en las rectas de apoyo. En la otra mitad se usa el paso reflejado. `Rays.lean` prueba las condiciones en los extremos. `Separation.lean` recoge la interpolación de desigualdades estrictas.

### Desigualdad del gradiente

En cada triángulo sean $P_d,P_z$ las derivadas en las dos coordenadas, $\alpha=P_d$ y $\beta=P_d-P_z$. La derivada respecto de $s$ del precio físico es $-a\alpha-b\beta$. Se pide, cuando (3) corta el triángulo,
$$
H(a\alpha+b\beta+m)\ge[q-9]_+. \tag{4}
$$
Esto implica que la derivada es a lo sumo $c$ para todo $r\ge700$. Para el paso reflejado se invierten el tiempo y el signo del precio, conservándose la cota. Si $m\le0$, se tiene $q\ge14$, $x+z\le(p+w)r\le13r$, $L<z$, $R<x$. De ahí que los dos extremos y todo el segmento estén dentro de la unión convexa de los sectores físicos, pues $13r\le14N$ y $26r\le27N$. En el exterior basta $m\ge1$ y $q\le m+25$, que dan $c\ge0$.

Cortando el segmento por las aristas y la diagonal se obtiene una partición finita. En una arista común sirve cualquiera de los dos precios afines que coinciden allí, puesto que (3) vale en el punto de contacto. Cada subintervalo de longitud $\lambda$ aporta como máximo $\lambda c$. Sumando, $\Delta F\le c$, como se requería. Esto incluye pasos de cualquier orden y ambos flancos, sin escoger a posteriori un perfil para cada camino.

### Por qué los controles son finitos

Por `Seams.sum_pair`, $q\ge7$. El mínimo permitido de $m$ para $q=7,8,9,10,11,12,13$ es al menos $79,19,8,4,2,1,1$, respectivamente, por `Center.low` y `Seams.minimum_cap`. Con $q\ge14$ basta $m\ge-11$. En todos los triángulos, $\alpha,\beta\in[-19/100,49/100]$. Si $m\ge15$, se tiene
$$
H\left(100m+\min(-19a,49a)+\min(-19b,49b)\right)\ge100[q-9]_+
$$
ya para $H\ge498$. La desigualdad entera se prueba por casos lineales en `Planar.tail`. Así, en el control fino basta $-11\le m\le14$. Se recorre $9\le q\le25+m$ y $p,w\ge1$ con suma $27+m-q$.

`check_field.py` elimina por el intervalo de gradientes todos los controles automáticos salvo 1144. Para cada incumplimiento de (4) comprueba que el triángulo no contiene ningún punto de (3). Las dos formas se evalúan en coordenadas homogéneas, sin redondear. Si ambas tienen máximo positivo, basta revisar las esquinas y los cortes de $U=0$ con las aristas, maximizando $W$ en $U\ge0$. Un máximo estrictamente positivo incluso en la recta da un punto con ambas desigualdades estrictas, por interpolación hacia un vértice con $U>0$.

`dual.py` rehace el cálculo en las coordenadas $A/N,B/N$, sin el filtro de gradientes para el conjunto finito. Recorre 4634 etiquetas. Para cada separación obtiene $\mu,\nu\ge0$, $\mu+\nu>0$ con $\mu U+\nu W\le0$ en los tres vértices. Si ninguna forma tiene máximo no positivo, se toma $\mu=1$ y $\nu$ igual al máximo de $U_i/(-W_i)$ entre vértices con $U_i>0$, verificando los signos y las tres desigualdades. El certificado local es una combinación de dos semiplanos. Ambos controles cuentan **48 563 separaciones** y el doble del área es $195/2$. La prueba usa los 150 valores y su geometría. No se incluye una lista de separaciones ni de rangos.

La búsqueda usó las rectas de contacto como posibles aristas, resolvió desigualdades lineales para las alturas, subdividió las caras con coste crítico y eliminó vértices cuando el polígono vecino admitía una nueva triangulación válida. Para la demostración se usan exclusivamente las coordenadas finales racionales y las comprobaciones exactas. Las tolerancias del optimizador carecen de función probatoria.

## 3. Un argumento distinto desde 71

El objetivo de esta sección es explicar qué deben pagar los extremos, incluso cuando no se dispone de una superficie. Se usan funciones de una sola variable en el transporte y una corrección de la primera anchura que solo actúa lejos de los déficits.

### Corrección de la coordenada orientada

Definimos
$$
\begin{aligned}
f_r(B)&=\min(13B/2,4B+5r/2,11B/4+5r,2B+29r/4),\\
\phi_r(A)&=\min(A,A/2+21r/4,12r-A/10,66r/5-A/5),\\
J(A,B)&=\phi_r(A)+f_r(B),\qquad
d(D)=\max(-7r,\min(7r,D)).
\end{aligned}
$$
En particular $\phi_r$ tiene pendientes $1,1/2,-1/10,-1/5$ y cambia en $10.5r,11.25r,12r$. Escribimos $X=[J(A,B)-J(A',B')]_+$ e $Y=[J(B',A')-J(B,A)]_+$. Para **todo** paso marcado,
$$
X+Y+8[\Delta d]_+\le\frac{37}2[m]_+. \tag{5}
$$
Es el teorema `Sector.localCharge` con los precios multiplicados por 20. Para $m\le0$ se usa la monotonía de $A+f_r(B)$ de la cuarta nota y que al disminuir $A$ la corrección $\phi_r(A)-A$ no disminuye. Para $m>0$ se acota $20X$ por
$$
T(a,b)=[\max(20a,-4a)-\min(40b,130b)]_+
$$
y $20Y$ por $T(b,a)$. Usando primero $[\Delta D]_+$ en lugar de $[\Delta d]_+$ y los límites de $m$ del apartado anterior, las únicas excepciones posibles, reflejando hasta que $w$ sea el menor lateral, son

| $q$ | $m$ | $w$ |
|---|---|---|
|12|1|$\le2$|
|11|2|$\le2$|
|10|4 a 5|$\le2$|
|9|8 a 14|$\le4$|
|8|19 a 23|$\le3$|

En todas ellas, (1) da $D,D'\ge9r-12$, por `Sector.away`, y $\Delta d=0$. Para $q\le10$ esto basta. Las otras cuatro posibilidades explican los cambios de pendiente. Cuando $q=12,m=1$, se tiene $x+z\ge12r+12$. Si $w=1$ se obtiene $R\ge45r/4$, y si $w=2$, $R\ge21r/2$. Para $q=11,m=2$ los respectivos límites son $12r$ y $45r/4$. Se deducen de
$$
q(x+z)\le(p+w)(x+z+hr+9-q),\qquad qz\le w(x+z+hr+9-q).
$$
En esos intervalos la pendiente máxima de $\phi_r$ da la mejora que faltaba. Por ejemplo, en $(15,12,1)$, $X\le-11/10+3\cdot13/2=18.4$, $Y=0$. El cálculo completo está en `Sector.stressed`.

### Cuánto se puede cargar al semieje positivo

Para $m=-e<0$ ponemos $h=2q-27$, $\theta=h/(h+e)$, $k=e/(a+b)$ y $\kappa=11/26$. Hay $14\le q\le24$, $1\le e\le25-q$, $p+w=27-q-e$, $a,b>0$ y $k\le\kappa$. Sumando (1) y sustituyendo de nuevo se obtiene $x\le p\theta r$, $z\le w\theta r$. Las dos cotas son a lo sumo $15r/2$.

En un punto de la cuerda donde $D\ge0$ usamos ahora $s=D/r$ y $Z=B/r$, con $A/r=s+Z$. A lo largo de la cuerda $A\le x$, $B\le z$. Por (1), la primera desigualdad siguiente es consecuencia del extremo inicial y la segunda del final, pues $a,b>0$.
$$
b s+(q-2p)Z\le P_0,\qquad
(q-2w)Z\le W_0+w s,\qquad
P_0=p\left(h+\frac{[9-p]_+}{71}\right),\quad
W_0=w\left(h+\frac{[9-w]_+}{71}\right).
\tag{6}
$$
Se tiene
$$
Z\le Z_*=\min(p\theta,w\theta,P_0/(q-2p)),\qquad Z\le p\theta-s,
$$
omitiendo el cociente si $q\le2p$. Si $\tau$ es la menor pendiente de $f_1$ hasta $Z_*$, se verifica
$$
b\tau-a\ \ge\ \gamma e,\qquad \gamma=32/5 .
$$
La comprobación racional de `sector.py` recorre las 286 etiquetas. En este dominio $\phi_r(A)=A$, luego en el sentido del paso $J$ aumenta al menos $\gamma k$ por unidad de descenso de $D$ en su parte positiva. En la parte restante sigue siendo no decreciente por las pendientes de $f_r$ y $B\le z\le wr$ como en `Drift.advance`.

Para cada etiqueta y umbral $v$ necesitamos un intervalo que contenga todos los $s$ posibles con $J/r\ge v$. Se impone $v\le p\theta+f_1(Z_*)$. Partimos de $0\le s\le p\theta$. Si $q>2p$ añadimos $s\le P_0/b$, y en caso contrario $s\le(P_0+(2p-q)p\theta)/p$. Para cada forma $\tau Z+c_0$ del mínimo que define $f_1$, sea $g=1+\tau$. Sustituyendo en $v\le s+g Z+c_0$ los distintos límites superiores de $Z$ da
$$
\begin{aligned}
s&\ge v-c_0-g Z_*,&
s&\le(c_0+g p\theta-v)/\tau,\\
s&\ge\frac{(q-2w)(v-c_0)-g W_0}{q-2w+g w}&& (q>2w),\\
s&\le\frac{g P_0+(q-2p)(c_0-v)}{g b-(q-2p)}&& (q>2p).
\end{aligned} \tag{7}
$$
La novedad frente a los rectángulos anteriores es el límite inferior de $s$ que viene del segundo par. La mayor abscisa permitida es $27/4<7$. Por reflexión, todo paso negativo se encuentra en $|D|\le7r$. Sea $g_v(s)$ el máximo de las alturas $k$ de los intervalos que contienen $s$, con valor cero si no hay ninguno. Es no creciente en el umbral $v$.

### Comparación móvil

En cualquier tramo, denotemos $I=\sum X$, $u_0=(J_i-I)/r$ con $J_i$ evaluado al inicio, y $d_+=[d(D)]_+$. Partiendo de cero llevamos una cuenta $A_+$ con aportaciones
$$
k(d_+-d'_+)\quad(m<0),\qquad -\kappa[d'_+-d_+]_+\quad(m\ge0).
$$
Durante un paso negativo se interpola la cuenta con la misma regla. En los cortes y a lo largo de esos pasos $J\ge ru_0+\gamma A_+$, pues ya se han descontado **todas** las pérdidas $X$ del tramo y las ganancias de los pasos negativos se miden por (6) y la cota de pendiente.

Para $0\le u\le u_0$ defínase $P_u(7)=0$. Se recorren hacia cero 35 intervalos de longitud $1/5$. Si $[l,h_1]$ es el siguiente, para $l\le s\le h_1$ se pone
$$
P_u(s)=P_u(h_1)+\int_s^{h_1}g_{u+\gamma P_u(h_1)}(t)\,dt.
$$
Se conserva
$$
A_+\le rP_u(d_+/r). \tag{8}
$$
En pasos no negativos vale por monotonía y por la cota de pendiente $\kappa$. En una parte de paso negativo donde la diferencia entre el miembro izquierdo y el derecho de (8) fuese positiva, tendríamos
$$
J/r\ge u+\gamma A_+/r>u+\gamma P_u(d_+/r)\ge u+\gamma P_u(h_1).
$$
Por (7) la densidad allí sería al menos $k$. La diferencia sería no creciente a lo largo de esa parte. Es imposible pasar de cero a un valor positivo en una componente de positividad de una función continua afín por trozos con esa propiedad. En $D\le0$ la cuenta se mantiene fija durante un paso negativo. Así queda probado (8). Esta comparación usa la cuerda entera, sin atribuir a su primer punto la ganancia del último.

La comprobación exacta `sector.py` da
$$
\frac{37}{2}\int_0^7 g_0(t)\,dt\le\frac{203}{10}
$$
y cubre $[0,203/10]$ por 62 intervalos $[l,h_1]$ con
$$
h_1+\frac{37}2 P_l(0)\le\frac{203}{10}.
$$
La integración ordena los extremos racionales de los intervalos de cada etiqueta y acumula la máxima altura activa. Se prueba la cobertura por bisección. Para $0\le u_0\le203/10$ se toma el extremo izquierdo del intervalo que lo contiene. Para $u_0<0$ basta la densidad fija $g_0$ porque $J\ge0$ en el soporte de los déficits. Si $u_0>203/10$ no hay aportaciones positivas, pues $\max(p\theta+f_1(Z_*))=79/4$ y $J\ge J_i-I$. Finalmente, si el tramo empieza con $D\le0$, la cuenta $A_+$ es no positiva por la cota $\kappa$ y telescopado desde $d_+=0$.

Por tanto, con
$$
V(A,B)=\begin{cases} [406r-20J(A,B)]_+/370 & A>B,\\ 0&A\le B,\end{cases}
$$
tenemos $A_+\le V(A_i,B_i)+2I/37$. Aplicamos lo mismo al tramo reflejado para la otra mitad. En un paso negativo las dos aportaciones suman $e$ porque $d=D$ en él. El incremento positivo de $d$ se reparte entre las dos mitades. Como $37\kappa/2\le8$, (5) absorbe tanto los retrocesos como las dos sumas de pérdidas. Para **cualquier** tramo queda
$$
\boxed{\sum m\ge -V(A_i,B_i)-V(B_f,A_f).} \tag{9}
$$

### Los dos flancos y las reservas efectivas

Elegimos un tramo central. Orientamos cada extremo exterior $(A,B)$ hacia dentro, llamamos $(U,V_1)$ a su corte con el centro y $M$ a la suma de $m$ hasta ese corte, sin incluir el centro. Por (9) y la identidad de $3rc$, una cota inferior del lado izquierdo de (2) es la suma de las dos cantidades
$$
\boxed{\mathcal R=\rho(A,B)+\frac{K}{3r}\big(M-V(U,V_1)\big)-\frac{A-B}{3r}.} \tag{10}
$$
Los dos extremos pueden compensarse. También se pueden usar los cortes exteriores directamente, con $M=0$.

Si el primer paso desde un corte tiene $m\le0$ y $r\ge71$, ese corte ya cumple $3r\rho\ge KV+D$. Para $D\le0$ es inmediato. Para $D>0$, `Sector.gate` usa $S\le13r-67$. En efecto, si $p+w\le12$ basta $S\le12r$. Si $p+w=13$, entonces $q=14$, $x+z\le13(r-5)$ y $z-L\ge2$. Con la cota de la cuarta nota
$$
B\ge\max\left(0,\min\left(\frac{S-6r}{7},\frac{4S-33r}{15},\frac{3S-25r}{8}\right)\right)
$$
se obtiene por desigualdades lineales, para $G=[406r-20J]_+$ y $\sigma=12\rho$,

| Rango | Cota sobre $D$ | Cota inferior de $370\sigma-12G$ |
|---|---|---|
|$71\le r\le79$|$52r/5$|15392|
|$r\ge80$|$11r$|16280|

Esto da $r(370\sigma-12G)\ge1480D$, suficiente porque $K\le3r$. Así (2) paga el intervalo entre el primer y el último paso con $m\le0$, sin restricciones internas.

Para cuantificar el fallo posible en un extremo exterior elijamos justamente ese centro y definamos
$$
\mathcal B=r\big(370\sigma-12(406r-20J)\big)-1480D+4(406r-20J).
$$
Si $\mathcal B\ge0$, entonces $\mathcal R\ge0$. En efecto, por (5) el precio $20J$ baja a lo sumo $370M$. Si $406r-20J(U,V_1)\ge0$ se sustituye en (10) y basta $\mathcal B\ge0$. En otro caso $V(U,V_1)=0$. Cada paso positivo cumple $S-S'\le14m$, luego $S\le13r-67+14M$. Para $M\ge5$ ya $KM\ge D$. Para $M\le4$ queda $\sigma\ge54$, que también basta. Es `Sector.available`.

Por `Sector.narrow`, $\mathcal B<0$ exige $A>9r$ y $B<2r$. Para comprobarlo directamente, si $A\le9r$ o $B\ge2r$, se tienen $D\le10r$, $406r-20J\ge-325r$ y $370\sigma-12(406r-20J)\ge16100$ por las formas de $J$ y la marca. Un extremo sin flanco ya se paga por `Sector.gate`. Por tanto, para fallar (2) hace falta al menos uno de estos extremos estrechos con flanco positivo no vacío. Un camino sin pasos negativos se paga por el resultado anterior `Mixed.compensation` usando la reserva orientada si es necesario.

## 4. Pruebas de contraste

* En el ejemplo de 8524 capas de `junction.py`, $r=4000$. Usando los extremos $(42800,3200)$ y $(16524,8488)$ orientados hacia dentro y $M=0$ en ambos, (10) da $459213/740$ y $222383167/55500$. Los dos son positivos. Esto usa las reservas reales de los dos cortes y ninguna hipótesis sobre el orden de las pérdidas.
* En `examples6.py` tomamos $r=500$, inicio $(6663,50)$, 240 pasos $(13,14,1)$ y un centro que empieza en $(3543,290)$ con $(10,15,1)$. La segunda mitad del camino es la reflexión de la primera. El archivo da los bloques completos y verifica los 2446 contactos cíclicos, las marcas y los excesos. En cada extremo (10), cortando en el primer paso no positivo, vale $-174248/13875$. Como $D$ decrece estrictamente, los intervalos de los pasos deficitarios tienen interiores disjuntos y suman 324 unidades de déficit. La palabra tiene excedente de masa **40526**. La desigualdad suficiente con esos cortes falla, aunque el camino se puede pagar directamente.
* El periodo negativo de $t=10,r=16$ de la segunda nota sigue teniendo coste $-5$ en su tramo de 24 pasos. Sus tramos $(15,15,1)$ y reflejos cuestan en conjunto $77/8$ frente a $-117/8$ del centro. La fórmula del coste y los semiplanos (3) son específicos de $t=9$. En particular, en el caso de anchura pequeña constante la holgura entera de $(14,14,1)$ sobre 27 es dos, y la de $(15,15,1)$ sobre 30 es uno. La prueba no presupone monotonía en $t$.

## 5. Alcance y reproducción

La reducción por divisibilidad permite deducir también la cota de media para $t=1,3$ desde 700. Si $t$ divide 9, multiplicar todas las anchuras y excesos por $9/t$ mantiene los cocientes redondeados y multiplica por el mismo entero ambos miembros de cada contacto. La media de referencia cambia de $rt$ a $9r$. Esto no prueba por sí solo $t=2,4,5,6,7,8$. La superficie de $t=8$ desde 193 es anterior, de v17. Para el resto de la clasificación siguen siendo necesarios aquí los resultados y certificados previos. Esta nota no recompila la clasificación global ni verifica su integración.

**Qué se ha formalizado.** `Sector`, `Payment`, `Gate` y `Fringe` comprueban (5), los extremos y la restricción nueva de los flancos. `Rays`, `Planar` y `Separation` verifican la reducción de semiplanos, el descarte de la cola, las reglas de interpolación, la separación local, la suma de subsegmentos y la implicación de `Field` a la cota cíclica. La construcción del `Field` concreto, incluida la triangulación, utiliza el argumento de esta nota y los verificadores externos. La derivación de (9) también combina papel y aritmética racional externa. No hay aquí una prueba Lean integral de ninguno de los dos resultados.

**Reproducción.** Desde la carpeta de la nota, Python 3.10 o posterior basta para `python3 check_field.py`, `python3 dual.py`, `python3 sector.py` y `python3 examples6.py`. Para las fuentes Lean se usa Lean 4.37.1 con `Std`. El comando `sh reproduce6.sh` incluye las dependencias de las notas previas y los ejemplos. Las 19 consultas de axiomas nuevas aparecen en `audit6.txt`. Las comprobaciones no requieren un solucionador lineal ni los datos masivos de la clasificación.

El obstáculo siguiente es controlar la diferencia entre el coste del flanco y el crédito de (9) en $16\le r<700$. El ejemplo de 2446 capas muestra que el precio basado solo en $J$ y el presupuesto $M$ puede perder demasiado en ambos lados. Una vía concreta consiste en incorporar cómo varía $J$ en las ventanas de transición antes de entrar al soporte de (7). Habría que justificar cualquier corrección también en los pasos enteros que cruzan dos regiones contiguas.
