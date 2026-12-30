# Erdős 612(ii) · Ocho y el reparto de reserva por tramos

**Ivaj · Nota CXXIII.** Con asistencia de IA en investigación matemática, elección experimental de coeficientes, formalización, controles y exposición. Se reutilizan la identidad de LVII y la contabilidad cíclica de CXXII. El argumento se refiere a $t=8$, $r\ge200$. No se usa el inventario de la clasificación global ni la geometría externa de XLIX.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Una desigualdad sobre toda la vuelta

Sean $d=24r-8$, $N>0$, $a$ una palabra escalar admisible de periodo $N$ y $E=\sum_{i=0}^{N-1}a_i-8rN$. Para $u_i=a_{i-1}+a_i+a_{i+1}-d$ suponemos $1\le a_i\le2d$, $u_i\ge1$, $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
La parte interior de la prueba sólo usa las parejas $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ que se deducen de los contactos enteros. Se cuentan los vecinos con multiplicidad.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Un corte $i$ está marcado si $2(a_i+a_{i+1})<d$. Siguiendo la permutación $i\mapsto i+3\bmod N$, se toman los tramos maximales de cortes marcados. Un tramo es abierto si tiene un corte sin marcar antes y después. Una órbita íntegramente marcada se llama cerrada. Un paso es un enlace entre dos cortes marcados consecutivos en esa permutación. Escribimos
$$
 (L,x,y,z,R)=(a_i,\ldots,a_{i+4}),\quad(p,q,w)=(u_{i+1},u_{i+2},u_{i+3}),\quad
 m=p+q+w-24,\qquad c=rm+8-q.
$$
Llamemos $M$ al número de tramos **abiertos** que contienen al menos un paso $m\le0$. Sea $K$ el número de pasos en tramos abiertos que, en un sentido o en el reflejado $(R,z,y,x,L;w,q,p)$, satisfacen
$$
 w=1,\quad 13\le q\le18,\quad 5\le p,\quad p+q\le23,\quad
 L\le r-6,\quad x>4r+L+2 .                                          \tag{1}
$$
En (1) se tiene necesariamente $p+q=22$ o $23$. Quedan once ternas orientadas antes de imponer los contactos restantes.

El resultado de `Myrtle.joint`, sin restricción sobre el orden, la separación o la longitud de los tramos, es
$$
 \boxed{(3r-1)E\ \ge\ \frac{r(r-4)}{198}M-rK .}                     \tag{2}
$$
En particular basta $198K\le(r-4)M$ para obtener la cota (`average`). El reparto es conjunto. Un tramo con más pasos de (1) puede beneficiarse del crédito de los demás. No se cargan pasos en una órbita cerrada. Las palabras con todos los $u_i\ge2$ o con todos los $a_i\ge r-5$ cumplen la cota por separado (`noOne` y `allWide`). La condición de frecuencia no se cumple siempre. La sección 7 lo comprueba.

## 2. El precio de los cortes

Sean $S=(x,L)$, $T=(R,z)$, $S^*=(L,x)$ y $T^*=(z,R)$. En cada paso se cumplen
$$
 L=z+p-q,\quad R=x+w-q,\quad x+y+z=24r-8+q,\quad
 qx+py\le2rpq,\qquad qz+wy\le2rqw.                                 \tag{3}
$$
Sea $F$ continua, afín por intervalos, $F(0)=0$. Las abscisas de cambio, en unidades de $r/420$, son
$$
 105,168,210,280,420,480,560,630,720,840,1008,1120,1344,1470,1680,2016 .
$$
Las pendientes, en diezmilésimas, son
$$
 3750,3519,3250,2735,2500,2346,2000,1821,1725,1557,1160,1000,741,625,334,67,0 .
$$
Para $A\ge B$ definimos
$$
\begin{aligned}
 I&=A+\min(3B,2B+2r),\quad G=[57r/4-I]_+/16,\\
 U&=12r-14-A-B,\qquad V=\max(0,U/12,(U-r/4)/11),\\
 P(A,B)&=\min\left((A-B)/3+(r-1/3)\min(F(A)-F(B),G),\ (r-4)V\right).
\end{aligned}                                                        \tag{4}
$$
Extendemos $P$ por antisimetría. $U,V$ tienen sentido en los dos órdenes. En Lean la escala de $F,G,V$ es 92400000 y la de $P$ es 277200000. La función `value` que se pasa a `Harbor` es $-P$ a escala natural. Para un corte marcado, la reserva de entrada de LVII es
$$
 \mathcal B(A,B)=\frac{r-1}{10}\left[U+[B/r-2]_+\right]_+ .
$$
Se tiene $P(A,B)\le\mathcal B(A,B)$. La salida se trata por reflexión.

## 3. La transferencia ordinaria

Probamos $P(T)-P(S)\le c$ salvo (1) y su reflejo. Por (3), $2y\ge24r-6$ y $0<2rq-y$. En particular $q\ge6$. Al sumar las parejas, si $p+q+w\le j$ y $2q<j$, se obtiene
$$
 2q((24-2q)r+q-8)\le(j-2q)((4q-24)r+6).
$$
Aplicando la desigualdad para $j=30,26,25,24$ y excluyendo en este último caso $q=12$ directamente por la suma de parejas, se tiene
$$
 m\le6,2,1,0\quad\Longrightarrow\quad q\ge9,10,11,13
$$
respectivamente. Es `rawLevels`.

Si $m\le0$, sean $h=2q-24$ y $J=q-p-w=h-m$. Las parejas dan
$$
 Jx\le p(hr+8-q),\qquad Jz\le w(hr+8-q).
$$
Luego $x\le pr$, $z\le wr$, $x+L\le11r$. Si $w=1$, entonces $L\le r-6$ porque $L=z+p-q$ y $p\le23-q$. Para $q=13,14$ se usa además $z\le r-3,r-2$ respectivamente. Fuera de (1), si $w=1$ se tiene $x\le4r+L+2$ pues $x>4r$ exigiría $p\ge5$ y $q\le18$.

En esta región se obtiene
$$
 4x\le18r+9L\quad\text{o}\quad3x\le16r+4L .                        \tag{5}
$$
Basta el límite anterior para $w=1$ o $x\le pr$ para $p\le5$. En lo restante, $6\le p\le9$, $13\le q\le16$ y se usa
$$
 (q-p)x\le p((2q-24)r+8-p+L).                                      \tag{6}
$$
Para $A=x\ge B=L$, bajo (5), la comparación lineal $(A-B)+599G\le588V$ implica que $(r-4)V$ no recorta el precio de partida. Se suman $3(r-200)G\le3(r-200)V$. Son `span` y `cushion`.

Para $m<0$ se tiene además
$$
 5x\le28r,\quad 5(x+L)\le36r,\qquad
 5x\le16r+8L\quad\text{o}\quad x\le4r+L+2.
$$
Las dos primeras cotas proceden de las de $Jx,Jz$, con $J\ge2q-23$, usando los productos $(q-14)(10q-134)$ y $(q-14)(10q-138)$, no negativos para $q$ entero. Para la primera con $w=1$ se usa $x\le4r+L+2$ y $L\le r-6$. La disyunción se deduce de (6) para $5\le p\le8$ si $w\ge2$ y de $x\le pr$ si $p\le4$. En esta región $F(x)-F(L)\le G$. Para verificarlo en `stay` se emplean las dos últimas rectas de $F(x)$ como cotas superiores y se separan las ramas afines de $F(L)$.

El incremento de $A-B$ vale $m+24-3q$. Por ello basta que la parte multiplicada por $r-1/3$ se incremente a lo sumo en $m$. En la pérdida se usa la concavidad con $f(v)$ la pendiente izquierda en $rv$,
$$
 F(x)-F(R)+F(z)-F(L)
 \ \ge\ (q-w)f(ph/J)+(q-p)f(wh/J)\ \ge -m.                          \tag{7}
$$
La última comparación usa un simplex fijo de 165 ternas $q=13+j,p=1+l,w=1+n$ con $j+l+n\le8$ no negativos. Hay 95 tras elegir $w\le p$ por reflexión. El mínimo del margen en diezmilésimas para $q=13,\ldots,21$ es respectivamente
$$
 0,\ 0,\ 804,\ 6342,\ 10748,\ 25211,\ 42938,\ 64583,\ 90000 .
$$
`arithmetic` realiza esta aritmética finita en el núcleo de Lean. No se consultan datos por rango. Es un paso finito explícito del argumento.

Si $m=0$ entonces $R\le x,L\le z$. Para $w\ge2$ no disminuye $I$ porque $3(q-p)\ge q-w$ si $w=2,z\le2r$ y $2(q-p)\ge q-w$ si $w\ge3$. Para $w=1$ se usa de nuevo `stay` con $x\le4r+L+2$ y $L\le r-6$. Estas comparaciones bastan en $x\ge L,R\ge z$. Si $R<z$ se aplica también (5) al reflejo y, en la pérdida, la comparación interior al otro extremo. Así se mantiene (7) al cruzar la diagonal. En el saldo neutro el término que acompaña a $r-1/3$ cambia de signo en el sentido favorable.

Si $m\ge1$, las cotas de $q$ dan
$$
 \tfrac38([p-q]_++[w-q]_+)\le m,\qquad
 q-w+\max(3(p-q),2(p-q))\le16m .
$$
Basta separar $m=1,2$, $3\le m\le6$ y $m\ge7$. Se controlan así tanto $F$ como $G$. En $V$ basta $p-w\le11m$ salvo $(13,11,1)$. En esta terna las parejas dan $U(T)\le3r$ y rige la pendiente $1/12$. Para $q\le12$, $(r-4)m\le c$. Para $q\ge13$ se tiene $p-w\le10m$ y $(r-4)10m/11\le c$. En el cruce de signo desfavorable se usa la cota superior del precio sin recortes a cada lado. Las dos orientaciones y todos los cruces están en `transfer`.

## 4. Acotación de los pasos de (1)

En la orientación escrita de (1), si $p+q\le21$, entonces $5\le p\le8$ y $13\le q\le16$. La desigualdad (6) y $L\le r-6$ dan $x\le4r+L+2$, contradicción. Por tanto $m=-1$ o $m=0$ y ambas anchuras orientadas mantienen $x>L,R>z$.

Si $m=-1$, (5) se mantiene incluso con $w=1$ porque $p\le22-q$. Además $z\le r$ e $\Delta I=5q-65\ge0$. Así no aumentan $G$ ni $F(A)-F(B)$, y el primer término de (4) basta para obtener $\Delta P\le c+r$. Si $m=0$, se tiene $\Delta G\le3/16$ y $\Delta V\le9/11$ por $p\le10$. De nuevo $\Delta P\le c+r$. Esto y la reflexión prueban
$$
       c+P(S)-P(T)\ \ge -r\,{\bf1}_{\text{(1) en algún sentido}} .    \tag{8}
$$
Son `lastTwo`, `debit` y `either`. El gasto máximo se asigna una vez por paso.

## 5. Un segundo precio para la reserva de los extremos

La clave es transportar hasta el primer paso de saldo no positivo una cantidad adicional, conservándola hasta el último. Para ambos órdenes de las anchuras definimos
$$
 W(A,B)=(r-4)\left[\min\left\{\frac{U}{11},\
 \max\left(\frac{9U-2r}{99},\frac U{12}+\frac{[12B+2U-11r]_+}{288}\right)\right\}\right]_+ .
$$
Siempre $P\le W\le\mathcal B$. Pongamos $\epsilon=r(r-4)/396$ y $d_0=\min(\epsilon,W-P)$. Para todo paso $m\le0$ se cumple
$$
                     d_0(S)=d_0(T^*)=\epsilon .                    \tag{9}
$$
En efecto, $U(S)\ge r-14$ y, por (6),
$$
           U(S)\ge3r\quad\text{o}\quad6L+U(S)\ge6r.
$$
Para lo último basta $x\le7r$ si $p\le7$ y para $p\ge8$ se usa (6) con $13\le q\le15$. En la primera región $(9U-2r)/99-(U-r/4)/11=r/396$. En la otra región con $U<3r$ el término positivo en la expresión de $W$ es al menos $r/288$. También $U/11-U/12\ge r/396$. Se aplica el mismo cálculo por reflexión. Son `ready` y `charged`.

Si $m\ge1$ se tiene $\Delta W\le c$. Escribamos $v=p-w$ y $J_0=W/(r-4)$. Para $v\le11m$ basta acotar
$$
 \Delta J_0\le\max(0,v/11,v/12,v/12+(12(q-p)+2v)/288).
$$
Cada término $b$ de este máximo cumple $b\le m$, $196 b\le200m+8-q$, al sustituir $v=24+m-q-2w$. Se emplea $w\ge1$ y, para $v/11$, también $v\le11m$. Para $v>11m$ sólo queda $(13,11,1)$. Las parejas implican $12L\le11r$ y $3U(T)\le8r$. Se tiene $\Delta U=12$ y $12B+2U$ constante. En la partida la pendiente $1/11$ no limita el término de pendiente $1/12$ con su corrección cuando $U\ge0$, pues $12L\le11r$. Si $U<0$ la corrección se anula en ambos extremos. En la llegada $(9U-2r)/99\le U/12$. Por tanto $\Delta J_0\le1$. Son `slide` y `wallStep`.

De (8) en pasos positivos y de $\Delta W\le c$ se sigue que $P+d_0=\min(P+\epsilon,W)$ también cumple la transferencia. Por reflexión, $P-d_0(\cdot^*)$ la cumple igualmente. Estos son los dos precios que se alternan en la sección siguiente.

## 6. Ensamblaje cíclico

En un tramo abierto, etiquetamos el corte como anterior si queda un paso con $m\le0$ alcanzable hacia delante sin salir del tramo, contando el paso que parte del corte. En caso contrario lo etiquetamos como posterior. El precio efectivo vale $P+d_0$ en los anteriores y $P-d_0(\cdot^*)$ en los posteriores. Ambos caben entre $-\mathcal B(\cdot^*)$ y $\mathcal B$.

En un paso positivo la etiqueta no cambia. En un paso de saldo no positivo se parte de la primera etiqueta. Por (9) el suplemento inicial es $\epsilon$. Si la etiqueta se conserva, el suplemento final es a lo sumo $\epsilon$. Al cambiar a posterior, el suplemento final es $-\epsilon$. Esto da **un crédito de $2\epsilon$ exactamente una vez**, en el último paso con $m\le0$ del tramo, además de (8). Son `Ahead`, `recurrence`, `valid` y `coveredSum`. La definición por existencia de un camino finito respeta el periodo por `repeatAhead`.

En una órbita cerrada usamos directamente el precio $(9r+5)(A-B)/24$. En todos los pasos
$$
 3\Delta(A-B)\le 8m
$$
por las cotas de $q$ y $m\ge q-22$. Multiplicando por $3r-1$ y usando $\Delta(A-B)=m+24-3q$ se obtiene la transferencia con coste $c$ (`linear`). La periodicidad y $N>0$ implican que la pertenencia a una órbita cerrada es la misma en ambos extremos de un paso (`ringStep`).

La contabilidad de LVII y CXXII da $(3r-1)E$ como cota superior para la suma de los pagos de los pasos y reservas exteriores. Se mantiene el precio inicial $P$ en esa identidad y se resta a los pagos la diferencia del suplemento entre llegada y partida. En las órbitas cerradas se toma como suplemento el precio lineal menos $P$. En cortes sin marca se toma cero. La suma de los incrementos del suplemento se anula por la permutación de paso tres. Se usa cada aporte de una arista marcada una sola vez y, en las otras aristas, a lo sumo una unidad repartida en dos mitades. Esto está verificado en `MyrtleAudit`, `MyrtleClosed` y `MyrtleJoint`. Resulta (2) sin separar las cuentas de distintos tramos.

## 7. Por qué la frecuencia de (1) puede superar el presupuesto

Fijemos $h\ge6$, $r=100h$. Entre dos copias de $2d$ a cada extremo ponemos $75h$, después las $h$ ternas
$$
 (900h-12j,\ 1425h+2+9j,\ 75h+3j+3),\qquad 0\le j<h,
$$
y al final $888h$. Cerramos el periodo de $3h+6$ capas. Todos los pasos interiores de este tramo son $(10,13,1)$. En efecto, $L_j=75h+3j$ y $R_j=900h-12(j+1)$. Los conteos de los dos centros mayores suman a lo sumo
$$
     90h-1.2j+(1425h+2+9j)/13+2\le200h.
$$
Los conteos de las capas de exceso uno son a lo sumo $78h$ y los de las demás capas exteriores son uno. Las parejas de conteos no superan $2r$, de modo que se satisfacen los contactos. Los únicos cortes marcados son los $h+1$ contiguos de este tramo en la permutación de paso tres.

En el corte $j$ se tienen $U=225h+9j-14$, $V=U/12$, $G=(300h+3j)/16$. Se cumple $F(A)-F(B)>G$ usando $A\ge8.88r,B\le0.78r$ en las rectas de (4). En cada paso el incremento de la primera alternativa del mínimo en $P$ es $-5+3(r-1/3)/16$ y el de la segunda es $3(r-4)/4$. De ahí que la cuenta $c-\Delta P$ sea a lo sumo $-(3r-1)/16$ en cada uno de los $h$ pasos. Tenemos $M=1$, $K=h$, de modo que $198K>(r-4)M$. El superávit real es $E=15368h-64>0$. Para $h=6$ la suma de las cuentas interiores es $-2712$ y la reserva con los precios de ambos extremos aporta $20797689/125$. La familia se argumenta aquí en papel y se controla en Python para tres parámetros y sus reflejos. Este ejemplo impide deducir el signo universal de la sola desigualdad de frecuencias.

## 8. Alcance y reproducción

Los resultados de esta nota empiezan en las palabras admisibles. La afirmación universal es (2). Para deducir de ella el signo de $E$ basta la condición de la sección 1, que no es automática. Quedan abiertas las mezclas generales por esta vía y la reducción de los rangos inferiores. No se sustituye por completo la parte híbrida de XLIX.

Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, desde `notes-119-124` ejecutar

~~~sh
set -e
python3 verify.py --export 123 nota-123
cd nota-123
sha256sum --quiet -c SHA256SUMS
sh reproduce130.sh
~~~

El paquete reúne 30 módulos de prueba, 21 de ellos nuevos en `E612.Myrtle`, y 98 consultas de axiomas, con comparación de resultados en una compilación limpia. `arithmetic` y `recurrence` no usan axiomas. Las otras 96 consultas dependen sólo de `propext`, `Classical.choice` y `Quot.sound`. `controls130.py` comprueba las pendientes, contactos, pagos y ejemplos mediante racionales. La identidad de contabilidad se explica en [LVII](../../notes-21-103/notes/057-siete-150.md) y [CXXII](122-nueve-franja-ancha-y-balance-global.md).
