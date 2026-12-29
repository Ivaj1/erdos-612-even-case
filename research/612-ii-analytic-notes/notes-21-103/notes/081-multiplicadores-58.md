# Erdős 612(ii) · Una construcción uniforme desde 58

**Ivaj · Nota LXXXI.** Asistencia de IA en investigación, experimentación, programación, verificación y redacción.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 81`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 81 --export nota-81` y entre en `nota-81`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultado

Para todo par de enteros $r\ge3$, $t\ge58$ se construye una palabra cíclica deficitaria que cumple todos los contactos. Para $r=3$ la construcción sirve ya desde $t=57$. El teorema conjunto `E612.Delta.global58` mejora el umbral suficiente 103 de LXX. En concreto, cubre de una vez los 45 multiplicadores de 58 a 102 en todos los rangos $r\ge3$. Algunas de estas familias ya estaban cubiertas por otras vías.

La prueba utiliza fórmulas con redondeos y aritmética entera. Separa rangos pequeños y ajusta dos parámetros excepcionales en la construcción. No usa el inventario de v30. El 58 es una cota suficiente. La frontera exacta, en particular el lado positivo para $t=9$, sigue requiriendo trabajo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $d=t(3r-1)$, $N$ el periodo y $a_i$ sus anchuras. Se pide
$$
 1\le a_i\le 2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 m_i=\lceil a_i/u_i\rceil\le 2r,
$$
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i.
$$
Basta que $S=\sum (u_i-t)=3(\sum a_i-rtN)$ sea negativo.

## 1. Modificar el reparto sin cambiar el saldo

Recordemos las dos reglas de composición de LXX. Un paso $(p,q,w)$ desde $(x,L)$ escribe
$$
 x,\qquad y=d+p-x-L,\qquad z=L+q-p
$$
y entrega $(x+w-q,z)$. Si $1\le K\le r$, $x\le Kp$, $z\le Kw$, $y\le(2r-K)q$, las sumas de recuentos en los contactos internos no exceden $2r$. Los laterales de pasos consecutivos tienen recuentos a lo sumo $r$ y por tanto pueden tocarse. También se exige que los excesos sean positivos y las anchuras estén en $[1,2d]$.

Un enlace de $X$ a $Z$ empieza y termina en altura $H$. Sea $J=d+1-H$. Se escribe $H$ y luego, con $V$ inicialmente igual a $X$, se repite $k$ veces
$$
 (J-V,V+P-1,H),\qquad V\gets V+P-1 .
$$
Se impone $1\le H\le r$, $P\ge2$, $k\ge0$, $J\le 2d$ y
$$
 X+Z+k(P-1)=J,\quad J+P-1\le2rP,\quad J-X,J-Z\le(2r-H)P.
$$
Los excesos son $1$ y después $k$ copias de $(P,P,1)$. Las parejas de exceso $P$ tienen suma a lo sumo $2rP$, suficiente incluso si su suma de techos excede $2r$. Para ambos miembros se usa $a+[a'-(2r-m)P]_+\le mP$. El saldo es $1-t+k(2P+1-3t)$. Los contactos con el centro se comprueban al unir las piezas.

La idea nueva consiste en mantener fijos $p+w=2b$ y $q=b+v$, dejando libre $p$. El paso tiene saldo $3b-3t+v$. Si $(x',L')$ es el corte siguiente, se obtiene
$$
 x'-L'=x-L-2v,\qquad x'+L'=x+L-2(p-b).
$$
Así, $v$ determina la aproximación a la diagonal. El parámetro $p$ ajusta la suma de las anchuras para hacer caber el lateral más ancho. El saldo es independiente de este ajuste.

## 2. Un tramo de longitud variable para $r\ge16$

Tomamos $n=\lfloor(r+6)/10\rfloor$ para $r<60$ y $n=\lfloor r/10\rfloor$ en adelante. Usamos $K=5n$ salvo $K=11$ en $19\le r\le23$ y $K=14$ en $24\le r\le25$. Definimos
$$
\begin{aligned}
 P&=\lceil d/(2r-1)\rceil,\quad e=(2r-1)P-d,\quad k=2r-1-4n,\\
 H&=1+(3(2r-4n-e-3)\bmod 4),\quad C=(2r-4n-e-3H)/2,\\
 F&=\lfloor(2r+e-H)/(4n)\rfloor,\quad b=P-t-F,\quad j=\lfloor C/(2n)\rfloor,\\
 D&=nP+C/2,\quad X=H+2D,\quad M=\max(b,\lceil X/K\rceil).
\end{aligned}
$$
La elección de $H$ hace par a $C$. Empezamos en $(X,H)$ y hacemos $n$ pasos. Usamos $v=P+j+1$ en los primeros $D-n(P+j)$ y $v=P+j$ en los restantes. En cada paso tomamos
$$
 p=\max(b,\lceil x/K\rceil),\qquad q=b+v,\qquad w=2b-p.
$$
La suma de los $v$ es $D$ y se llega a la diagonal. Se refleja el tramo y se añade el enlace de $X$ a $X$, posible porque $2X+k(P-1)=d+1-H$. La longitud es $6r-2-6n$. El saldo total satisface
$$
 \frac{2S}{3}=2r+e-H-4n(F+1)<0.
$$
En particular, $S$ es negativo incluso cuando $4n$ divide a $2r+e-H$.

### Control de los laterales y del centro

Las dos desigualdades principales son
$$
 2H+2nP+C+P+j+K\le2Kb,\qquad
 d+M-2H-2nP-C+2(n-1)(M-b)\le(2r-K)(b+P+j). \tag{1}
$$
Se tienen $1\le b\le M<2b$, $M-b\le P+j$ y $2H+2nP+C+P\le d$. En efecto, $M$ es el mayor pago lateral permitido y la primera desigualdad de (1) implica $M<2b$. Los demás límites se deducen de las estimaciones de abajo y de $8n\le r$, $H\le4$.

Por inducción, tras $i$ pasos con $0\le i<n$ se tiene
$$
 H\le L,\qquad 2H+2D-2i(M-b)\le x+L\le2H+2D,\qquad x-L\ge2v .
$$
En efecto, $p\le M$ y $L'=L+v-(p-b)\ge L$. La diferencia es dos veces lo que queda por descontar. Cuando $p=b$, se tiene $2z\le x'+L'\le2H+2D\le2Kb$. Cuando $p>b$, se usa $Kp<x+K$ y $x+z\le2H+2D+P+j+1$. Por integridad, $Kp+z\le2Kb$ en este caso también. La segunda desigualdad de (1) domina $y$ en cada paso. Esto justifica el paso, la inducción y la reflexión, con todas las cotas de tamaño. Los detalles de la unión están en `Delta.enter`, `Delta.arm`, `Delta.cycle` y `Delta.finish`.

### Cómo se prueba (1) sin enumerar pares

Al trasladar el segundo miembro izquierdo al derecho de la segunda desigualdad se obtiene
$$
 Q=P+e+C+2H+(2r-K)(b+j)+(2n-K)P-(2n-1)M+2(n-1)b .
$$
Por las definiciones, con $\delta=2P-3t$,
$$
\begin{gathered}
 (2r-1)\delta=t+2e,\quad 1\le\delta,\quad 88\le P\le5t/3,\quad
 0\le F\le11,\quad -3\le j\le4,\quad 18\le b\le P+j,\\
 -2n-5\le C\le r-2n,\qquad C+2H\le2r-2n-2nF,\qquad e+C+2H\ge 2nF-2n .
\end{gathered}
$$
Por ejemplo, las dos últimas cotas se obtienen sustituyendo $2C=2r-4n-e-3H$ y $4nF\le2r+e-H$.

Para $r\ge60$ se tiene $n\ge6$, $10n\le r\le 10n+9$, $K=5n$. El margen lateral de (1) es al menos $nU-P-j$ y $Q\ge nV$, donde
$$
 U=8P-10t-8F-26,\qquad V=-3P-2M-2+2F+17b+15j.
$$
Basta probar $U\ge0$, $6U\ge P+j$ y $V\ge0$. Se usa $5M\le2P+14$, que sale de $X\le2nP+r-2n+H$ y la definición de $M$. Para $t\ge100$ bastan los límites anteriores. Si $t<100$, la identidad de $\delta$ fuerza $\delta\le2$ y $e\le2r-30$, luego $j\ge-1$. Para $\delta=1$ se usa $F\le9$. Para $\delta=2$ se usa $F\le10$ y $5M\le2P+8$ porque $2e=4r-2-t$. En cada caso las tres desigualdades restantes son lineales, como se comprueba en `Delta.tailNumbers` y `Delta.wide`.

Para $16\le r<60$ se mantienen $r,t$ como variables. Se separan los intervalos en que $(n,K)$ es constante con extremos izquierdos $l=16,19,24,26,34,44,54$. Como $b+j\ge15$, se acota $(2r-K)(b+j)$ por debajo mediante $(2l-K)(b+j)+30(r-l)$. Para $\delta=1,2,3$ se sustituye $(2r-1)\delta=t+2e$. Para $\delta\ge4$ basta $4(2r-1)\le t+2e$. Las desigualdades resultantes se demuestran en aritmética lineal entera en los módulos `DeltaLow`, `DeltaMid` y `DeltaHigh`. En $19\le r\le23$ con $\delta=3$ se distingue además $F\le9$, y cuando $F>9$ se usa $t=59$ o $t\ge61$.

## 3. Dos pasos de ida para $11\le r\le15$

Se conservan las fórmulas de $P,e,H,C,b,j,D,X,k$ con $n=2$. Se reemplazan los dos incrementos por $v_1=P+j+a$, $v_2=D-v_1$. Se usa $p_i=\lceil x_i/K_i\rceil$ sin tomar el máximo con $b$. Los otros excesos siguen siendo $q_i=b+v_i$, $w_i=2b-p_i$. El saldo y la condición de reflexión se conservan.

Tomamos $K_1=8$ para $r=11$ y $9$ para el resto. Usamos $K_2=8$ para $r\le13$ y $9$ para $r\ge14$. El ajuste $a$ es $-2$ para $r=11$, $1$ para $r=12$ y cero en los demás casos. Se comprueban directamente las tres desigualdades de capacidad de cada paso y el enlace usando $J-X\le(2r-4)P$. Al fijar $r$, los divisores son constantes y las pruebas dejan libre $t\ge58$. Las verificaciones de estos cinco casos se componen en `Delta.doubles`.

## 4. Dos centros distintos para $4\le r\le10$

Tomamos $k=2r-h$, con $h=3$ para $r=4$ y $h=4$ en los demás casos. Sea $H=2$ en los rangos $5,6,10$ y en $(r,t)=(7,58)$, y $H=1$ en los demás. Elegimos los recuentos $(K,I)$ según el rango.

| $r$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| $K$ | 2 | 4 | 5 | 4 | 5 | 6 | 5 |
| $I$ | 2 | 4 | 4 | 5 | 5 | 5 | 6 |

Sea $a=-1$ para $r=9,10$, $a=2$ para $(5,60)$ y cero en los demás casos. Definimos
$$
\begin{aligned}
 P&=\lceil(d-H)/(2r-1)\rceil,\quad J=d+1-H,\\
 X&=K\left\lceil\frac{d+(2r-K-1)H}{K(2r-K)+2r-1}\right\rceil+a,\quad Z=J-k(P-1)-X,\\
 p&=\max\left(\left\lceil X/K\right\rceil,
 \left\lceil\frac{d+(2r-K-1)H-(2r-K+1)X}{2r-K-1}\right\rceil\right),\\
 u&=\lceil Z/I\rceil,\quad v=\max\left(\left\lceil\frac{d+u-Z-H}{2r-I}\right\rceil,
 \left\lceil\frac{IZ+(I-1)(u-H)}{2I-1}\right\rceil\right),\\
 z&=H+v-u,\qquad w=v+z-Z .
\end{aligned}
$$
El primer centro es $(X,d+p-X-H,X)$ y el segundo se obtiene escribiendo $(Z,d+u-Z-H,z)$ y su reflejo. Los dos centros se unen con enlaces de $X$ a $Z$ y de $Z$ a $X$. El segundo máximo de la fórmula de $v$ impone simultáneamente $d+u-Z-H\le(2r-I)v$ y $z\le Iw$. El saldo es
$$
 S=2(1-t+k(2P+1-3t))+3p+X-H-3t+2(u+v+w-3t).
$$
La prueba en `Delta.islands` usa las condiciones del apartado 1 y $S<0$. Para cada rango se verifican por sustitución como desigualdades lineales con cocientes y máximos. Las dos excepciones en los parámetros se demuestran por reducción del núcleo de Lean. En ambas $S=-3$. Esos ajustes son propios de la construcción.

## 5. El contacto compartido en $r=3$

Aquí $d=8t$ y basta $t\ge57$. Adaptamos la palabra de 29 letras de XXIX. Elegimos
$$
\begin{aligned}
 P&=\lfloor(8t+2)/5\rfloor,\quad H=1+[8t-5P=2],\\
 u&=\lfloor(24t+H)/23\rfloor,\quad B=2u,\quad A=8t+3H-3P-B,\\
 p&=\max(\lceil A/2\rceil,\lceil(8t+3H-4A)/5\rceil),\quad q=p+A-H,\\
 v&=\max(\lceil(8t-H-u)/4\rceil,\lceil(5u-H)/3\rceil),\quad
 z=H+v-u,\quad w=v+z-B .
\end{aligned}
$$
La altura $H$ ahora tiene exceso $H$ y una clase. El enlace empieza por $H$ y repite tres veces $(d-V,V+P-H,H)$ con $V$ inicialmente $A$ y después aumentado en $P-H$ cada vez. Termina junto a $B$ pues $A+B+3(P-H)=d$. Se escribe el centro $(A,Y,A)$ con $Y=d-H+p-A$, el enlace, el tramo $(B,d-H+u-B,z)$ y su reflejo, y finalmente el enlace reflejado.

En los pares exteriores se tiene $d-H\le5P$ y cada componente mide a lo sumo $5P$. En el segundo centro los tres recuentos están acotados por $2,4,2$. El primer centro requiere una mejora. Los recuentos de $A,Y$ están acotados por 2 y 5. Si su suma excede 6, necesariamente son 2 y 5. Se usan **a la vez** las desigualdades
$$
 A+Y\le2p+4q,\qquad Y+2(A-p)\le5q .
$$
La primera equivale a $8t+3H\le5p+4A$, incluida en la elección de $p$. La segunda se deduce sumando $H\le p$. Junto con los límites de los recuentos dan el contacto de cada $A$ con $Y$ y el de $Y$ con ambos vecinos. La contabilidad doble en $Y$ es esencial. El argumento está en `Delta.shared`.

La suma de los excesos menos $29t$ es $S=3(H+6P+p+A+2v-15t)$. Para verificar su signo basta sustituir las fórmulas separando $8t-5P=2$ y $-2\le8t-5P\le1$. Se usa aritmética lineal entera con divisores fijos en `Delta.third`. Por ejemplo, con $t=57$ el balance en anchuras es $-4$ y hay ocho pares cuya suma de recuentos excede seis. Este último dato se calcula directamente a partir de las 29 anchuras.

## 6. Reproducción y alcance

En una carpeta limpia con Lean 4.37.1 en el PATH y Python 3, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce88.sh
```

El guion recompila 49 módulos, 29 de ellos nuevos, y compara las 51 consultas de axiomas y los controles con los resultados incluidos. Dos consultas se resuelven sin axiomas. En las otras 49 aparecen únicamente `propext`, `Classical.choice`, `Quot.sound`. Los ejemplos de `controls88.py` reconstruyen cada palabra y comprueban de nuevo el exceso, las anchuras, los techos, los dos contactos de cada letra y el saldo. No intervienen en la demostración universal.

El teorema Lean entrega `Large.Counter r t`, con periodicidad, ecuación de excesos, contactos y desigualdad estricta de la suma de anchuras. La deducción para grafos usa la equivalencia previa citada al principio. Aquí no se recompila ese desarrollo global. Siguen abiertos en la búsqueda de una prueba analítica completa los demás rangos no cubiertos por las familias anteriores, las mezclas arbitrarias en $t=9$ y la justificación conjunta de las excepciones en $t=10$. No se supone monotonía en $t$.
