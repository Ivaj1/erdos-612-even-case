# Erdős 612(ii) · Extremos de caminos y contactos enteros

**Segunda nota de investigación para Ivaj. Resultados parciales sobre la versión erdos-612-v29.**

Se usa $t=9$, $d=27r-9$. Todos los rangos son enteros. Las pruebas locales principales se han verificado con Lean 4.37.1 y `Std`. La aplicación de la contabilidad cíclica del repositorio se explica aquí en el papel. **Aún falta una demostración analítica para todas las palabras**, incluso con $t=9$.

## Qué se obtiene

- Para $r\ge16$ se puede reservar en cada extremo $[\ell-15]_+/6$ en unidades de coste normalizado, sin clasificar los excesos por tablas. Esta cota mejora la reserva de v18. La de Keel v29 usa el desplazamiento 13 en un intervalo menor y es más fuerte allí.
- Para $r\ge28$ queda resuelto cualquier camino cuyos pasos tengan $p+q+w\ge27$, incluso si los costes individuales son negativos. Por tanto, **cualquier palabra deficitaria con $r\ge28$ necesitaría una anchura $y$ con $3y\ge56r+56$**. La cota de altura es óptima como consecuencia de una sola ventana deficitaria.
- Para $r\ge16$ se resuelve una segunda familia que admite cualquier déficit de paso entre 1 y 11. Basta separar dos tramos exteriores con $p+q+w\ge29$ de un tramo central que satisfaga dos desigualdades explícitas en sus cortes. Estas desigualdades son automáticas cuando el máximo déficit aparece en el primer y último paso centrales. Se permiten todos los patrones intermedios de menor o igual déficit.
- En tramos con $p+q+w\le27$, los contactos de cinco capas se reducen exactamente a dos desigualdades enteras por triple, con los extremos exteriores tratados aparte. Se obtiene una pérdida cuantificable al cambiar de un patrón a otro.

El contraste con el periodo negativo real de $t=10,r=16$ localiza una diferencia importante. Los tramos exteriores finos de ese periodo cuestan bastante menos de lo que costaría su desplazamiento con $t=9$.

## 1. De la palabra a las reservas

La [reducción exacta](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/ScalarWord.lean) caracteriza un contraejemplo mediante una palabra cíclica de anchuras enteras positivas $a_i$ de media menor que $9r$. Los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d$ son positivos. El [criterio de contacto](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/Contacts.lean) exige, con $m_i=\lceil a_i/u_i\rceil$,

$$
m_i\le2r,\qquad
a_i+[a_{i-1}-(2r-m_i)u_{i-1}]_+
+[a_{i+1}-(2r-m_i)u_{i+1}]_+\le m_i u_i .
$$

En una ventana $(L,x,y,z,R)$, los excesos de $x,y,z$ son $p,q,w$. Usaremos

$$
x+y+z=d+q,\quad L+q=z+p,\quad R+q=x+w,
\qquad qx+py\le2rpq,\quad qz+wy\le2rqw. \tag{1}
$$

El paso entre cortes orientados es $(x,L)\to(R,z)$. Una marca en $(A,B)$ significa $\ell(A,B)>0$, con

$$
\ell(A,B)=\min\left(14r-9-A-B,\frac{d-2A-B}2,\frac{d-A-2B}2\right).
$$

Es la marca de [Strip](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripEnd.lean). Sean $S=A+B$, $D=A-B$, $m=p+q+w-27$. El coste normalizado entre dos marcas es

$$
c=m+(9-q)/r=\Delta D+(3-1/r)(q-9),\qquad
\Delta S=w-p,\quad \Delta D=m-3(q-9). \tag{2}
$$

La primera nota demostró, para esas ventanas y con $P(A,B)=7A/20-AB/(45r)$, que $P_i-P_f\le q-9$. La reflexión también es válida. Si $J(A,B)=P(A,B)+P(B,A)$, sumando el máximo de las dos cotas **paso a paso** resulta

$$
\sum c\ge -\left(1-\frac7{40}(3-1/r)\right)(D_i-D_f)
+\frac{3-1/r}{2}\sum|\Delta J|. \tag{3}
$$

Aquí $i,f$ son los cortes inicial y final del camino. La variación total refuerza la cota por $|J_i-J_f|$ de la primera nota. En particular los ciclos interiores tienen coste no negativo. Para caminos abiertos basta probar

$$
\rho_i+\sum c+\rho_f\ge0,\qquad \rho(A,B)=[\ell(A,B)-15]_+/6. \tag{4}
$$

La razón es la siguiente. Se usa la [identidad cuadrática](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/CrossBond.lean). Sea $g_x=r-x/p$ y análogamente para las otras anchuras. Se asigna la mitad orientada $H(x,p;y)=p g_x^2+(2(x+y)-d)g_x$ y se suman las dos mitades de una arista en $E(x,p;y,q)=H(x,p;y)+H(y,q;x)$. Las dos mitades de un vértice suman $U(x,p)=2(r+1)(rp-x)$. La suma de todas las aristas es $2(r+1)(3r-1)\sum_i(a_i-9r)$.

Por (1), $g_x+g_y\ge0$. Toda arista sin marca tiene suma de anchuras al menos $d/2$, luego su carga es no negativa. Dos marcas consecutivas distan al menos tres posiciones. En efecto, dos aristas contiguas marcadas darían $2A+B<d$ y $B+2C<d$, incompatibles con $A+B+C>d$. Dos marcas a distancia dos obligarían a que cada una de las dos anchuras interiores fuese mayor que la otra, por las ecuaciones de sus triples y las desigualdades dobles de las marcas.

En el [reparto de v18](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripCycle.lean), una marca entrega a cada lado la mitad orientada del vértice interior. En una ventana con dos marcas se toman completas las dos aristas interiores. Con una sola marca se toma completa la arista interior próxima y la mitad de la lejana. Sin marcas la ventana no recibe nada. Cada arista marcada se reparte exactamente en sus dos mitades. La separación de marcas permite que una arista sin marca se use a lo sumo una vez completa o dos veces por mitades.

Las ventanas interiores reciben $2r(r+1)c$. El apartado 2 garantiza al menos $2r(r+1)\rho$ en cada extremo. Al agrupar marcas enlazadas por saltos de tres, quedan caminos abiertos y ciclos. Si todos los caminos cumplen (4), la suma de las aristas es no negativa, y la palabra no puede ser deficitaria. Esta deducción usa el argumento de v18 con las nuevas cotas de rango. La declaración `Valid` del repositorio incluye $r\ge193$ y no se invoca fuera de sus hipótesis.

## 2. Una cota de extremo desde rango 16

**Teorema.** Si solo el corte de salida está marcado, entonces

$$
\mathcal E=\tfrac12 E(x,p;y,q)+H(y,q;z)+U(z,w)\ge 2r(r+1)\rho(R,z).
$$

El otro extremo se trata por reflexión. La prueba formal se encuentra en `Endpoint.lean`, en particular `geometry`, `caps`, `identity` y `bound`. El paso que aporta holgura frente a [v18](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V18.md) es conservar el sumando de la pareja exterior.

Por las tres formas en que puede fallar la marca entrante y por (1),

$$
13r+w+1\le y,\quad 2y\le d+2p,\quad 2(x+y)\ge d,\quad
x\le14r+q-11,\quad z\le14r-10,
$$
$$
\ell(R,z)\le\max(p,(p+q)/2)-1. \tag{5}
$$

En la última desigualdad los tres límites iniciales son $p-w,(p+q-2w)/2,(2p-q-w)/2$. Normalizamos $e=1/r$, $X=x/r$, $Y=y/r$, $Z=z/r$, $G=1-X/p$, $h=Y/q-1$, $B=1-Z/w$, $v=Y-d/(2r)$. Se tiene $q\ge7$, $-1<h\le1$, $G,B\ge h$, $X+v\ge0$ y $-1/2\le v\le pe$. Expandiendo las cargas,

$$
\frac{\mathcal E}{r^2}=
\frac p2G^2+(X+v)(G-h)+
\left(\frac{3q}2+2w\right)h^2-2(v-we)h+
2w(1+e+h)(B-h). \tag{6}
$$

Los dos términos con diferencias de huecos son no negativos. Se probará que (6) es no negativa y que vale al menos $\tfrac{17}{48}(\ell-15)$. Como $(1+e)/3\le17/48$ esto basta.

### Caso $q\ge14$, $h\le0$

El lado derecho de (6) es al menos

$$
pG^2/2+qh^2/2+(X+v)(G-h). \tag{7}
$$

En efecto, sustituyendo $1+e+h$ por $e$, el resto vale
$-(q+Y-27+9e)h+2wh^2+2weB$.
Se tiene $q+Y-27+9e\ge q-14+(w+10)e$. Si $B\ge0$ o el coeficiente de $-h$ es al menos $2we$, basta usar $B\ge h$. En otro caso $w\le13$, pues $z<14r$ y $z>rw$. Así $q=14$. Si $y=14r$ es inmediato. Si $y=14r-1$, la pareja $14z\le w(14r+1)$ implica $z\le rw$ por integridad. Si $y\le14r-2$, se tiene $-h\ge e/7$, y $2w(-h)\ge(w-10)e$. Esto prueba (7).

Para $p\ge q$, basta tratar $p\ge17$. Entonces $X\le14+p/16$, $G\ge0$ y (7) es al menos
$(p+X-1)G/2\ge8(p-X)/17\ge15(p-16)/34$.
Si $p<q$, basta tratar $s=p+q\ge32$. Las tangentes a los dos cuadrados en $G=2/9$ y $-h=2/9$ dan
$$
(7)\ge16s/81-2(X+Y)/9\ge119s/648-211/36\ge17(s-32)/96 .
$$
Aquí $X+Y\le27+(s-10)/16$. Se concluye por (5).

### Caso $q\ge14$, $h>0$

Como $y\ge rq+1$ y $2y\le d+2p$ se tiene $p\ge q$. Además $X\le53/4$. Usamos $pG^2/2+XG=(p+X)G/2$, $X+2v\le Y+qe$ y $q h\le(p-25/2)/16$. Resulta
$$
(6)\ge(p-X)/2-(1+e)qh
\ge(p-53/4)/2-17(p-25/2)/256.
$$
Esta expresión es no negativa y mayor que $17(p-16)/48$ para $p\ge14$.

### Caso $7\le q\le13$

Aquí $h\ge0$, $v\le qh+q-13$ y $X+v\le14$. Sumando las parejas se obtiene $q\le p+w$, pues $x+z>2rq-y>0$. Por tanto (6) es al menos $(p/2+2w-q/2)h^2\ge0$. Solo queda $p\ge17$.

Sean $\sigma=6/13$, $c_0=17/48$. Se tiene $\sigma-\sigma^2/2=60/169>c_0$. La tangente al primer cuadrado, conservando $17(G-\sigma)^2/2$, reduce la prueba a
$$
Q=16c_0-\sigma X+\frac{17}2(G-\sigma)^2+(X+v)(G-h)+
(3q/2+2)h^2-2vh\ge0 .
$$

Si $X\ge9$, la suma del cuadrado y el producto es al menos $17(h-\sigma)^2/2$, ya que $X+v\ge17\sigma$. Usando $X+v\le14$, queda el término $(\sigma-2h)v$. Si $h\le\sigma/2$, usamos $v\ge-1/2$ y obtenemos
$$
Q\ge16c_0-14\sigma-\sigma/2+h+17(h-\sigma)^2/2+25h^2/2>0
$$
por el cuadrado de $546h-89$. Si $h\ge\sigma/2$, usamos $v\le qh$ y queda
$$
Q\ge16c_0-14\sigma+(17-q)(h-\sigma)^2/2+2h^2+q\sigma^2/2
\ge16c_0-14\sigma+4\sigma^2>0 .
$$

Si $X\le9$, se descartan el cuadrado y el producto. Para $h\le1/2$ el resto cuadrático está acotado inferiormente por $-9/8$. Para $q\le23/2$ está acotado por $3h-15h^2/4\ge-3/4$. En ambos casos basta $16c_0-9\sigma>9/8$. Finalmente, si $h\ge1/2$ y $q\ge23/2$, se usan $X+v\le14$ y $v\le qh$ para obtener
$$
Q\ge16c_0-14\sigma+\tfrac{23}2\sigma h-\tfrac92h^2>0
$$
por concavidad en $[1/2,1]$. Esto cierra la estimación.

## 3. Altura forzada y un precio truncado

En este apartado y el siguiente, `Seams.lean` formaliza los resultados. Un paso tiene dos marcas. Escribamos $T=x+z$, $s=p+w$, $K=2rq-y$ y $C=(2q-27)r+9-q$. Por (1),

$$
K=T+C>0,\quad qT\le sK,\quad T\le14r+q-11,\quad q\ge7. \tag{8}
$$

Se deduce
$$
m\le0\Rightarrow q\ge14,\quad
m\le1\Rightarrow q\ge12,\quad
m=2\Rightarrow q\ge11,\quad
q\le8\Rightarrow m\ge6.
$$
Para las tres primeras implicaciones se sustituye $s$ en (8) por $27-q,28-q,29-q$ respectivamente y se usa la cota superior de $T$ bajo la hipótesis contraria. Por ejemplo, si $m\le1,q\le11$, entonces $T\le14r$ y
$$
0\le-[(11-q)(33-2q)+1]r+(28-q)(9-q)<0.
$$
Para la última bastaría $7T\le25(T-11r+2)$ si $m\le5$, imposible. Los detalles algebraicos están en `minimum_cap`, `shoulder_cap` y `lowCap`.

### Altura

Si $m<0$, se tiene $14\le q\le24$ y
$$
(2q-26)T\le(26-q)C,\qquad
(2q-26)x\le(25-q)C.
$$
Para la segunda se usa $qx\le pK\le(25-q)K$ y la primera. Resulta
$$
3T\le25r-35,\qquad 2x,2z\le15r-21,\qquad 3y\ge56r+56. \tag{9}
$$
En efecto, al comparar los numeradores de las dos primeras cotas aparecen
$$
(q-16)[(6q-91)r-(3q+13)],\qquad
2(q-16)[2(q-15)r-(q+3)].
$$
Ambos son no negativos para $q$ entero en el rango indicado. Para $y$ basta la primera cota si $q\ge16$. En $q=14,15$ se sustituye directamente en el límite de $T$. La distinción entera en torno a $q=15,16$ es importante.

### Compensación sin pasos de suma inferior a 27

**Teorema.** Si $r\ge28$ y $m\ge0$ en cada paso, se cumple (4).

Sea $T_0=27r/2-19$. Para anchuras positivas $\ell-15\ge T_0-S$. Definimos
$$
b(A,B)=[T_0-S]_+/16,\qquad
G(A,B)=\max(-b,\min(b,D/(3r))).
$$
Se tiene $|G|\le b\le\rho$. Se probará $\Delta G\le c$.

Si $m\ge1$,
$$
|\Delta b|\le |p-w|/16\le(m+25-q)/16\le c.
$$
La última desigualdad se sigue de $q\ge12$ para $m=1$, de $q\ge7$ para $m\ge2$ y de $r\ge24$. Además $\Delta D/(3r)=c-(1-1/(3r))m\le c$. El mínimo y el máximo de funciones con el mismo límite superior de incremento conservan dicho límite.

Si $m=0$, basta $D_i/(3r)\le b_i$ y $D_f/(3r)\ge-b_f$. En efecto, el truncado solo puede subir el valor inicial y bajar el final. Por reflexión basta la primera desigualdad. Las tres estimaciones siguientes se deducen de (8).

| $q$ | Cota en la entrada |
|---|---|
| $14$ | $S\le13r-67$ |
| $15$ | $S\le12r-28$, $D\le10r-16$ |
| $\ge16$ | $S\le11r-12$ |

En general $T\le s(r-(q-9)/(2q-27))$ y $S=T+p-q$. Para $q=15,p\le10$ se usa $x\le p(r-2)$. Para $p=11$ se usa $15x\le11(T+3r-6)$ y $D=2x-T+4$. La tabla implica $16D\le3r(T_0-S)$ para $r\ge28$. Queda demostrado el teorema al sumar sobre el camino. El código utiliza $96rG$ para trabajar solo con enteros. Véanse `zero_fit`, `paid`, `transfer` y `compensate`.

Por (3), (4) y (9), **una palabra con todas las anchuras menores que $(56r+56)/3$ tiene media al menos $9r$ para $r\ge28$**. El umbral 28 de esta prueba procede de la comparación para $q=15$. No se afirma que sea necesario.

## 4. Compensación con déficits, desde rango 16

El precio de la sección anterior no alcanza a pagar los pasos $m<0$. Ahora se pueden incluir todos los grados de déficit, a cambio de condiciones sobre las dos transiciones del tramo central.

Sea $\gamma=7/60$. Para un entero $1\le e\le11$, sea

$$
\kappa_e=\begin{cases}
1/12 &e=1,\\
7/50 &e=2,\\
\min(e,7)/16 &e\ge3.
\end{cases}
$$

**Teorema de compensación.** Un camino se divide en un tramo izquierdo, un tramo central y uno derecho. Los tramos exteriores pueden ser vacíos. En ellos se requiere $m\ge2$. En el centro basta $m\ge-e$. Sean $U,V$ los cortes inicial y final del centro. Si

$$
\gamma S_U+\kappa_e D_U\le \gamma T_0,\qquad
\gamma S_V-\kappa_e D_V\le \gamma T_0, \tag{10}
$$
se cumple (4). Si el primer y el último paso del centro tienen $m=-e$, las dos condiciones son automáticas.

Por tanto, un solo grupo de pasos de déficit máximo rodeado exteriormente por pasos de suma al menos 29 se puede pagar, con libertad en el interior. Entre los pasos extremos del centro se permiten secuencias arbitrarias de excesos, sujetas a (1), a las dos marcas y a $m\ge-e$.

### Demostración del empalme

En el tramo izquierdo,
$$
c\ge\gamma(p-w)=-\gamma\Delta S .
$$
En efecto $p-w\le m+25-q$. Para $m=2$ se usa $q\ge11$. Para $m\ge3$ basta $q\ge7$. Al reflejar el tramo derecho se dispone de la misma desigualdad. Sumando y usando $\rho\ge\gamma(T_0-S)$, los dos extremos con sus tramos exteriores pagan al menos $\gamma(T_0-S_U)$ y $\gamma(T_0-S_V)$, respectivamente.

En el tramo central se usa $c\ge\kappa_e\Delta D$, equivalente a
$$
(1-\kappa_e)m+(3\kappa_e-1/r)(q-9)\ge0.
$$
Si $m<0$ tenemos $q\ge14$. Basta $(15+e)\kappa_e\ge e+5/16$. Si $m\ge0$ y $q\ge9$, ambos términos son no negativos. Si $q\le8$, usamos $m\ge6$ y $\kappa_e\le7/16$. Al sumar, el coste central es al menos $\kappa_e(D_V-D_U)$, que queda pagado por (10). Las pruebas están en `shoulder`, `pay_middle`, `middleWalk` y `compensateAll`.

También se puede aplicar este argumento si solo se conocen las cotas **acumuladas** de cada tramo. Por ejemplo, en el centro se puede usar el máximo entre (3) y cualquier otra cota demostrada para ese camino. Esta libertad permite mover la partición sin imponer a priori los tres tipos paso a paso.

### Por qué las transiciones de déficit máximo satisfacen (10)

Supongamos $m=-e$. Entonces $q\ge14$ y $e\le11$. Basta el lado izquierdo de (10). Por (8),

$$
(2q-27+e)x\le (26-e-q)C. \tag{11}
$$

Para $e=1$, (9) da $x\le(15r-21)/2$ y $S\le T\le(25r-35)/3$. De aquí $2(7S+5D)\le7(27r-38)$, puesto que $7S+5D=2S+10x$.

Para $e=2$, (11) implica $7x\le40r-56$. La diferencia tras eliminar el denominador tiene el factor
$(q-16)[(14q-221)r-7(q-1)]\ge0$.
Como $\kappa_2>\gamma$, se tiene
$\gamma S+\kappa_2D\le(\gamma+\kappa_2)x\le\gamma T_0$.

Para $e\ge3$ hay una cota de producto que evita enumerar déficits,
$$
\boxed{2ex\le27r.} \tag{12}
$$
En efecto, poniendo $h=2q-27>0$ y $C\le hr$, por (11) basta $eh(25-2e-h)\le27(e+h)$. Para $a=2e+h$ se tiene $4a(25-a)\le625$ y
$$
108(e+h)a-625eh=
2(10e-7h)^2+(4e-3h)^2+3eh+h^2\ge0.
$$
Las dos desigualdades prueban (12). Por tanto,
$$
\gamma S+\kappa_eD\le(\gamma+e/16)x
\le(\gamma/3+1/16)\,\frac{27r}2\le\gamma T_0.
$$
Por reflexión se obtiene la segunda condición de (10). Véanse `coordinate`, `coordinate25`, `envelope`, `product_bound` y `turn_all`.

### Caso de ancho exterior constante y pequeño

Si un paso tiene $L=z\le r$, entonces $p=q$, luego $x+y\le2rq$ y $z\ge(27-2q)r+q-9$. Esto excluye $q\le13$. Así $p+q+w\ge29$ automáticamente. Lo mismo ocurre en el otro sentido si $R=x\le r$. Es `thin` en el código.

Esta observación permite aplicar el teorema a un patrón frecuente de los periodos publicados. Un tramo largo donde se conserva la anchura pequeña puede cubrir la deuda de un tramo central, siempre que se cumpla (10). El caso $t=10$ cambia precisamente el coste de esos pasos exteriores.

## 5. Criterio exacto para tramos de suma pequeña

Esta parte funciona con cualquier $t$. Escribimos $d=(3r-1)t$ y ahora
$$
C=(2q-3t)r+t-q,\qquad K=2rq-y=x+z+C.
$$
Supongamos $q>p+w$. Sean $i=\lceil x/p\rceil$, $j=\lceil z/w\rceil$, $k=\lceil y/q\rceil$. Las dos desigualdades son

$$
\boxed{(q-p)i\le z+C,\qquad(q-w)j\le x+C.} \tag{13}
$$

Son necesarias por los contactos de $x,z$, al descartar la demanda exterior. Equivalentemente, para $u=z-L=q-p$ y $v=x-R=q-w$, se tiene $u(i-1)\le L+C$ y $v(j-1)\le R+C$. Así cada desigualdad usa solamente el corte del lado correspondiente y la etiqueta $q$ junto con su desplazamiento.

### Redondeo común

Sea $b=q-p-w>0$. Entonces (13) implica
$$
bi,bj\le C,\qquad
x\le pH,\quad z\le wH,\qquad H=\lfloor C/b\rfloor. \tag{14}
$$
En efecto, $(q-p)i-C\le z\le jw$ y $(q-w)j\le pi+C$. Al combinar se obtiene $qb i\le qC$. Se intercambian los lados para $j$. El redondeo en (14) se hace **antes** de multiplicar por $p,w$. La relajación de parejas solo da $x\le pC/b$, $z\le wC/b$.

### El centro y los empalmes

Si (13) se cumple, $K>0$ y $k\le2r$. Sea $n=2r-k$. Entonces $bn\le C$. En caso contrario, (14) daría $i,j<n$ y $K=x+z+C<nq$, frente a $K\ge nq$.

Hay que probar $[x-np]_++[z-nw]_+\le kq-y=K-nq$. Si ambos sumandos son positivos, esto equivale a $bn\le C$. Si solo el primero es positivo, $i>n$ y $(q-p)n\le z+C$ bastan. El otro es simétrico.

Si además $C<br$, (14) da $i,j<r$. Cuando los excesos exteriores $P,W$ de $L,R$ cumplen $L\le rP$ y $R\le rW$, las demandas exteriores sobre $x,z$ se anulan. Así, **(13) es equivalente a los tres contactos de la ventana** bajo esas hipótesis. En un empalme entre dos triples de este tipo, las dos cotas exteriores se cumplen automáticamente por (14) del triple vecino. En los dos extremos libres de una cadena hay que comprobar las condiciones exteriores.

Para $t=9$, $m\le0$ y dos marcas, se tiene $q\ge14$, $q>p+w$ y $C-br=mr+9-q<0$. Por tanto (13) describe exactamente los contactos internos de cualquier sucesión de tales pasos. El código `ContactRuns.lean` demuestra `necessary`, `round_caps`, `middle`, `criterion` y `eligible` con los conteos definidos por sus intervalos enteros.

### Pérdida al cambiar de patrón

Para dos triples consecutivos se escriben $(p,q,w,x,z,H)$ y $(P,Q,W,X,Z,H')$, donde las letras mayúsculas indican el segundo triple. Sea $\sigma=(p+w)H-x-z$ la distancia a la cota redondeada total y $\sigma'$ su análoga. Como $X+q=x+w$ y $z+Q=Z+P$,

$$
\sigma+\sigma'\ \ge\
|PH'-pH+q-w|+|wH-WH'+Q-P| . \tag{15}
$$

Cada valor absoluto es el módulo de la diferencia entre dos holguras no negativas. Para $Q=q$, $P+W=p+w=s$, queda
$$
\sigma+\sigma'\ge |2q-s+(2H-1)(P-p)|.
$$
La pérdida aumenta en la misma cantidad la cota inferior conjunta sobre $y+y'$. Por ejemplo, dos pasos seguidos con $q=16$, $p+w=10$ y $r=29$ tienen $H=23$. Su pérdida conjunta es al menos 22 porque $|22+45n|\ge22$ para $n$ entero. Así dos centros individualmente admisibles a altura 560 no pueden sucederse a esa altura. Véanse `seam` y `same`.

Para una lista fijada de triples de excesos, las dos traslaciones de anchuras determinan todas las $x,z$ a partir de dos enteros iniciales. Las restricciones (13) son entonces dos cotas monótonas recíprocas por posición. El punto abierto es combinar estas restricciones con los pasos de suma 28 y con condiciones en los dos extremos, sin fijar la lista de antemano.

## 6. Comprobaciones y límites

### El periodo negativo de rango 16 para $t=10$

Se utiliza el periodo publicado en [ribbons.txt](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/tools/odd/ribbons.txt), ya decodificado en la primera entrega. Tiene 79 posiciones y déficit total de masa 1. Siguiendo 24 triples disjuntos desde $(219,5)$ hasta $(5,219)$ se obtiene $\sum(q-10)=144$ y $\Delta D=-428$. En consecuencia,
$$
\sum c=-428+(3-1/16)\,144=-5.
$$
Aquí $c=p+q+w-30+(10-q)/16$. Los siete pasos iniciales son $(15,15,1)$ y los siete finales son sus reflejos. Los diez centrales tienen suma 29, con seis valores $q=17$ y cuatro $q=18$.

| Tramo | Pasos | Coste total |
|---|---:|---:|
| Dos exteriores | 14 | $77/8$ |
| Central | 10 | $-117/8$ |
| Los tres | 24 | $-5$ |

Cada paso exterior mueve la suma de anchuras en 14 y cuesta $11/16$. No alcanza a pagar $14\gamma$. Para $t=9$, una anchura constante 5 en el mismo rango exige $q\ge14$ y suma al menos 29. El caso $(14,14,1)$ mueve 13 y cuesta $27/16$, que sí paga $13\gamma$. La diferencia se debe a que con $p=q$, $w=1$, el menor valor de $2q+1-3t$ permitido por una anchura pequeña es 2 para $t=9$ y 1 para $t=10$. Esta es una explicación local del cambio. No demuestra por sí sola toda la clasificación.

### Dos palabras de contraste con $t=9$

Se construyeron dos palabras cíclicas positivas, con una anchura de cierre $2d$ como en [PortFrame](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/PortFrame.lean). El programa `verify_seams.py` comprueba todos sus contactos, incluidas las uniones cíclicas.

1. Para $r=29$, la palabra $(1548,104,115,560,115,104)$ tiene la ventana $(104,115,560,115,104)$, con excesos $(5,16,5)$ y ambas marcas. Alcanza la igualdad $3y=56r+56$. Su superávit global es 980.
2. Para $r=16$, la palabra
$$
(846,1,152,283,2,139,295,3,126,307,4,113,319,5,100,328,10,86)
$$
tiene cuatro pasos $(13,14,1)$ y después $(10,15,1)$. El camino comienza en $(152,1)$ y termina en $(86,10)$. En el primer corte se tiene $2(7S+5D)=3652>2758=7(27r-38)$, y el primer paso tampoco tiene suma 29. En consecuencia, el criterio con $e=1$ y tramos exteriores de suma al menos 29 no admite una partición de este camino. Su coste real es $22/16>0$ y la palabra tiene superávit 527. Es un contraejemplo a la pretensión de que la partición sea automática, sin contradecir el teorema buscado.

### Próximo problema concreto

Falta controlar los caminos que alternan pasos de suma 27 o 28 con los de suma menor, y los que alcanzan su mayor déficit lejos de las dos transiciones. En $16\le r<28$ también falta una cota uniforme para ciertos caminos sin déficit entero de paso.

Para continuar se puede usar una desigualdad exacta que cuantifica lo perdido en una partición cualquiera. Fijados $\gamma,\kappa_e$ y unos cortes centrales $U,V$, sean $a,b$ las sumas sobre los dos tramos exteriores, cada uno orientado desde el exterior, de $c+\gamma\Delta S$. Sea $g$ la suma en el centro de $c-\kappa_e\Delta D$. Sean $E_i=\rho_i-\gamma(T_0-S_i)$ y $E_f=\rho_f-\gamma(T_0-S_f)$. Entonces el miembro izquierdo de (4) es
$$
E_i+E_f+a+b+g+
[\gamma(T_0-S_U)-\kappa_e D_U]+
[\gamma(T_0-S_V)+\kappa_e D_V].
$$
La sección 4 garantiza los signos por separado en su dominio. Fuera de él, se puede comparar la pérdida de pasos de suma 28 con las holguras de (15) y emplear (3) para acotar $g$. **No se ha demostrado que esa compensación baste siempre.**

## 7. Alcance formal y reproducción

Los módulos autónomos verifican las desigualdades de ventanas, las estimaciones de tramos por inducción y el criterio local con conteos enteros. La derivación del enunciado para la palabra cíclica usa la contabilidad expuesta en la sección 1. No se han importado ni reconstruido los módulos del proyecto de Ivaj. La prueba bilineal citada se conserva separada en la primera entrega.

Con Lean 4.37.1 y Python 3, desde la carpeta del paquete,

```sh
lean -o Endpoint.olean Endpoint.lean
lean -o Seams.olean Seams.lean
lean -o ContactRuns.olean ContactRuns.lean
LEAN_PATH=. lean Audit.lean
python3 verify_seams.py
```

En `audit.txt` consta la salida de `#print axioms`. Las declaraciones consultadas dependen únicamente de `propext`, `Classical.choice` y `Quot.sound`. El control Python de $t=10$ usa solo las etiquetas ya extraídas del periodo. No repite la verificación histórica de los certificados.

Fuentes adicionales de Ivaj1 en la [publicación v29](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v29)

- [Ventanas y reparto local](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/CrossLocal.lean) y [transferencia Strip](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripLocal.lean).
- [Extremos de Rime](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/RimeEnd.lean), [extremos de Keel](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/KeelEnd.lean) e [informe de v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md).

