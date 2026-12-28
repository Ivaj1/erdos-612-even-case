# Erdős 612(ii) · Transporte en caminos marcados

**Ivaj · Cuarta nota analítica · Contribución parcial.** Continuación de [las tres notas publicadas](https://github.com/Ivaj1/erdos-612-even-case/tree/239ebd5ff6b037bf373f727716f0672f4ecb7a91/research/612-ii-analytic-notes). Investigación, redacción y formalización asistidas por IA. La reducción escalar, el contacto y el reparto de aristas se atribuyen a Ivaj y a las fuentes citadas en el repositorio.

La [adenda](Erdos612-ii-tramos.md) extiende el análisis a cualquier mezcla interior entre los pasos negativos extremos desde $r\ge71$ y localiza las pérdidas de un segundo perfil desde $r\ge500$.

## Resultados y alcance

Fijemos $t=9$, $d=27r-9$. La cuestión pendiente es pagar **todos** los caminos abiertos entre extremos con reserva. El siguiente resultado permite cualquier altura, orden de las ventanas y número de pasos deficitarios.

1. Desde **$r=231$**, todo camino de sumas $p+q+w\le27$ queda pagado. También queda pagado si empieza y acaba con pasos de suma a lo sumo 27 y todos los pasos positivos intercalados tienen $q\ge14$. El teorema de transporte da clases adicionales y una cota cuantitativa sin hipótesis sobre la mezcla.
2. Para que una palabra sea deficitaria, un mismo camino debe contener un paso de suma inferior a 27 y suficientes pasos de suma superior a 27 de los tipos que se describen abajo. Si $N$ cuenta los pasos interiores con pérdida y $P$ los de los dos flancos con pérdida, entonces
$$
\boxed{\quad278N+74P>104\left(\frac{6r}{125}-\frac{431}{39}\right).\quad} \tag{1}
$$
Por ejemplo, para $r=1600$ hacen falta al menos 25 pasos positivos de estos tipos en ese camino. Un paso interior con $q\ge14$ o un paso de flanco con suma al menos 30 no cuenta.
3. Desde **$r=320$**, en ese camino ha de haber una misma ventana con $p+q+w<27$ e **$y>19r-32$**. El enunciado para la palabra, incluida su suma cíclica, se demuestra en `Tall.forced`. También mejora el presupuesto para perfiles de la tercera nota, de $r/7+O(1)$ a $11r/56+O(1)$.
4. Hay un camino con contactos exactos dentro de una palabra válida en el que **ni siquiera un perfil elegido para ese único camino** cabe en el presupuesto de la tercera nota. Sus extremos sí pagan. Esto motiva los perfiles que usan dos coordenadas orientadas y los costes reales de producir sus pérdidas.

Los resultados 1 y 2 usan demostración en papel, lemas generales de Lean y una desigualdad de área con aritmética racional exacta en `transport.py`. Los 286 triples y los 38 intervalos empleados en esa desigualdad son independientes del rango. No se ha obtenido una prueba analítica completa.

## 1. Datos y costes

Usamos [las palabras de v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/ScalarWord.lean) y el [contacto de cinco capas](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/Contacts.lean). Las anchuras $a_i$ y los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d$ son enteros positivos periódicos. Con $k_i=\lceil a_i/u_i\rceil$ se pide $k_i\le2r$ y
$$
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_++[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i.
$$
Una palabra es deficitaria si su media es menor que $9r$. En cinco capas $(L,x,y,z,R)$ escribimos $(p,q,w)$ para los excesos de $x,y,z$. El paso del corte $(A,B)=(x,L)$ a $(A',B')=(R,z)$ cumple
$$
x+y+z=d+q,\quad L+q=z+p,\quad R+q=x+w,
\quad qx+py\le2rpq,\quad qz+wy\le2rqw.                 \tag{2}
$$
Los dos cortes están marcados cuando
$$
\ell(A,B)=\min(14r-9-A-B,(d-2A-B)/2,(d-A-2B)/2)>0
$$
y lo mismo al final. En adelante todos los pasos del camino tienen ambas marcas. Denotemos
$$
S=A+B,\quad D=A-B,\quad m=p+q+w-27,\quad c=m+(9-q)/r,\quad K=3r-1 .
$$
Entonces $\Delta S=w-p,\ \Delta D=m-3(q-9)$ y $3rc=Km+\Delta D$. Llamaremos positivo o negativo al paso según el signo de $m$.

Por `Ledger` y `Cycle` de la tercera nota basta pagar cada camino abierto con
$$
\rho_0+\sum c+\rho_f\ge0,\qquad \rho(A,B)=[\ell(A,B)-15]_+/6.       \tag{3}
$$
En efecto la reserva orientada probada allí es $\eta(A,B)=\max(\rho(A,B),11/12-B/r)\ge\rho(A,B)$. Descomponiendo las marcas de la palabra por el desplazamiento $i\mapsto i+3$ se obtienen caminos abiertos y órbitas cerradas. En una órbita cerrada $\sum \Delta D=0$ y $m\ge\Delta D/2$ en todo paso. Para $m<0$ se usa $q\ge14$ y $-m\le11$, para $m\ge0$ se usa $\Delta D\le2m$ de la tercera nota. Así las órbitas cerradas tienen $\sum c\ge0$. Una suma cíclica deficitaria obliga a que algún camino abierto viole (3). Por `Mixed.compensation` ese camino requiere $m<0$ en algún lugar. El argumento usa los dos extremos reales del camino incluso si la órbita de índices atraviesa el origen del periodo.

## 2. Dos coordenadas que avanzan en sentidos opuestos

Para $B\ge0$ definimos
$$
F_r(B)=\min\left(\frac{13B}{2},4B+\frac{5r}{2},\frac{11B}{4}+5r,2B+\frac{29r}{4}\right),
\qquad J(A,B)=A+F_r(B).
$$
Las pendientes cambian en $r,2r,3r$. El código `Drift` multiplica $F_r$ y $J$ por cuatro. Para un paso de suma a lo sumo 27, $q\ge14$. Sumando las parejas de (2) se obtiene $x+z\le(p+w)r$, luego $y\ge qr$ y $x\le pr,\ z\le wr$. Con $a=q-w,\ b=q-p$ el cambio es $(-a,b)$ y $b\ge w+1$. Si $w=1,2,3$, en el intervalo $[L,z]$ la pendiente de $F_r$ es al menos $(14-w)/(1+w)$. En efecto $z\le wr$. Esta pendiente cubre $a/b$ pues $(q-w)/(2q-27+w)$ decrece en $q$ para estos $w$. Si $w\ge4$, basta $2b\ge a$. Se ha probado
$$
J(x,L)\le J(R,z),\quad J(z,R)\le J(L,x).                 \tag{4}
$$
Aquí y en lo sucesivo la segunda dirección se obtiene al invertir el camino e intercambiar las coordenadas. Véanse `Drift.shadow` y `Drift.advance`.

Para cualquier paso, sea
$$
X=4[J(x,L)-J(R,z)]_+,\quad Y=4[J(z,R)-J(L,x)]_+,\quad
T=[X+Y+22[\Delta D]_+-52[m]_+]_+.                     \tag{5}
$$
Por (4), $T=0$ cuando $m\le0$. Para $m>0$ usamos $X\le\max(0,4a-8b,4a-26b)$ y la misma expresión con $a,b$ permutados para $Y$. Resulta $T=0$ en cualquiera de los casos siguientes.

- $q\ge14$.
- $q=13$ y bien $m\ge2$ o bien $p,w\ge2$.
- $q=12,\ m\ge4$ o $q=11,\ m\ge6$.

En cualquier otro caso, $T\le278$. Para los dos valores menores de $q$ se usan $q=7\Rightarrow m\ge79$ y $q=8\Rightarrow m\ge19$, sustituyendo $x+z\le14r+q-11$ y $q(x+z)\le(p+w)(x+z+(2q-27)r+9-q)$. Las comprobaciones lineales están en `Drift.cheap` y `Drift.limited`.

## 3. Cuánto déficit sigue siendo accesible

Normalizamos las anchuras dividiendo por $r$ solo en este apartado y en el cálculo de áreas. Para $m=-e<0$ se tiene $14\le q\le24,\ 1\le e\le25-q$. Pongamos
$$
h=2q-27,\qquad t_0=\frac h{h+e},\qquad k=\frac{e}{3(q-9)+e}\le\frac{11}{26}.
$$
Sea $u$ un límite inferior de $J(x,L)/r$. Sean $U=x/r$ y $Z=\min(z,L+8)/r$. Entonces, con $F=F_1$,
$$
0\le Z\le wt_0,\quad U\le pt_0,\quad
(q-p)U\le p(Z+h),\quad u\le U+F(Z),\quad D\le r(U-Z)+8.       \tag{6}
$$
Las dos cotas con $t_0$ proceden de (2) eliminando $x+z$. Para la tercera se tiene $(q-p)x\le p(z+hr+9-q)=p(L+hr+9-p)$, y $9-p\le8$. La elección de $Z$ reduce a ocho el desplazamiento que hay que pagar cerca de $D=0$, independientemente de $q$. Véanse `Drift.apex` y `Drift.projection`.

Para cada triple descartamos el caso $u>pt_0+F(wt_0)$. Para los demás calculamos una cota $v$ de $U-Z$. Si $2p\ge q$, sirve $v=(p-w)t_0$ al maximizar la función creciente $p(Z+h)/(q-p)-Z$ en $Z=wt_0$. Si $2p<q$ escribimos $a=q-p$. Tomamos el mínimo de $ph/a$ y las cuatro cantidades
$$
\frac{(1+\lambda)ph-(a-p)(u-\mu)}{p+a\lambda} ,
\qquad F(Z)\le\lambda Z+\mu.
$$
Para obtenerlas se combinan $aU\le p(Z+h)$ y $u\le U+\lambda Z+\mu$. Véanse `Drift.tallSide` y `Drift.shortSide`.

Sea $g_u(s)$ para $s\ge0$ el máximo de cero y los valores $k$ de los triples retenidos con $s\le v$. Sea $E(u)=\int_0^\infty g_u(s)\,ds$. Es exactamente el área de la unión de los rectángulos $[0,[v]_+]\times[0,k]$. Ambos $g_u$ y $E$ son no crecientes en $u$. Una densidad sobre la semirrecta de diferencias positivas que paga la parte positiva de cada intervalo $[D',D]$ de un paso negativo es
$$
\psi_u(d)=
\begin{cases}11/26&0\le d\le8,\\ g_u((d-8)/r)&d>8.\end{cases}
$$
En efecto, para $8<d\le D$, (6) implica $(d-8)/r\le v$. Su masa total es $44/13+rE(u)$. La construcción reflejada paga la parte negativa con una cota inferior del otro $J$. Así se puede cruzar $D=0$ sin duplicar ningún intervalo.

## 4. Reserva de entrada y comparación de áreas

En la entrada de un paso con $m\le0$ escribimos $s=S/r\le13$. Se tiene $L/r\ge b(s)$, donde
$$
b(s)=\max\left(0,\min\left(\frac{s-6}7,\frac{4s-33}{15},\frac{3s-25}8\right)\right).
$$
Si $p\le8$ basta $x\le8r$. Si $p\ge9$, por (2), $qx\le p(S+hr+9-p)\le(26-q)(S+hr)$. Quedan $q=14,15,16,17$. Los tres primeros dan las rectas indicadas. Para $q=17$ basta comparar $9(s+7)/17$ con $10(s+5)/16$ donde $b(s)>0$. Por tanto, si $D\ge0$,
$$
J(x,L)/r\ge j(s)=s+\frac{11}2 b(s),\qquad
\rho(x,L)\ge r C(s)-4,\qquad C(s)=\frac{27/2-s+b(s)/2}{6}.
$$
Se usa que $F(B)-B$ es creciente, $0\le b\le1$ y $\min(x,L)=L$. Además $D\le11r$. Véanse `Drift.line` y `Drift.entry`.

La desigualdad clave, uniforme en $0\le u\le37/2$, es
$$
\boxed{E(u)+\frac6{125}\le W(u),\qquad
W(u)=\min_{0\le s\le13}\left(C(s)+\frac{[j(s)-u]_+}{13}\right).}   \tag{7}
$$
Damos el procedimiento exacto de verificación. Los cinco vértices de $(j,C)$ son
$$
(0,9/4),\ (25/3,31/36),\ (233/26,5/6),\ (381/26,1/2),\ (37/2,1/6).
$$
Para calcular $W$ basta considerar los vértices y la intersección con $j=u$, al ser una función afín por tramos. Para calcular $E$ se recorren $14\le q\le24$, $1\le e\le25-q$, $1\le w\le26-q-e$ y $p=27-q-e-w$. Son 286 etiquetas deducidas de las sumas, sin usar palabras de prueba. Se ordenan los rectángulos por anchura decreciente y se añade la anchura por el incremento del máximo de las alturas. Finalmente, si $E(l)+6/125\le W(h)$, la monotonía prueba (7) en todo $[l,h]$. En otro caso se biseca. `transport.py` verifica la cobertura con 38 subintervalos finales usando solo `fractions.Fraction`. La desigualdad (7) es una verificación finita de constantes racionales. No depende de ninguna tabla por rangos.

## 5. Amortización del camino completo

En un camino con algún $m<0$, tomemos desde el primer paso con $m\le0$ hasta el último de esos pasos, ambos incluidos. Llamamos centro a este tramo. Los dos flancos exteriores solo tienen $m>0$. Para el centro usemos subíndices $i,f$ en sus cortes inicial y final. Fijemos
$$
I=\sum X,\quad I'=\sum Y,\quad T_*=\sum T,\qquad
u=\min\left(\frac{37}2,\frac{[4J_i-I]_+}{4r}\right).
$$
Usamos $v$ definido del mismo modo con $I'$ y el corte final invertido. Por telescopado, $u\le J(x,L)/r$ y $v\le J(z,R)/r$ en **cada** paso del centro. Esto permite elegir los perfiles después de conocer el camino.

Tomemos $f(0)=0$ con densidad $\psi_u(d)$ en $d>0$ y $\psi_v(-d)$ en $d<0$. Es no decreciente y $11/26$-Lipschitz. En un paso negativo, $f(D)-f(D')\ge k(D-D')=e$ por el apartado 3. En cualquier paso se deduce
$$
52\Delta f+X+Y\le52m+T.                                          \tag{8}
$$
En efecto, con $m<0$ se usa (4), y con $m\ge0$ se usa $52\Delta f\le22[\Delta D]_+$ y (5).

En la entrada, si $D_i\ge0$, $[j(s)-u]_+\le I/(4r)$. Por (7),
$$
f(D_i)-I/52\le 44/13+rC(s)-6r/125 .
$$
Si $D_i<0$ el lado izquierdo es no positivo. En todos los casos, con $M_r=6r/125-431/39$ y $r\ge231$,
$$
D_i+K(f(D_i)-I/52+M_r)\le3r\rho_i .                          \tag{9}
$$
Para ver las constantes, $\rho_i\ge(r-48)/12\ge11/3$, $D_i\le11r$ y $431/39=4+11/3+44/13$. Si $D_i<0$, basta $(r-48)/12\ge M_r+11/3$. La cota reflejada usa $-D_f,-f(D_f),I'$. Sumando (8) y (9) con $3rc=Km+\Delta D$ resulta
$$
\boxed{\rho_i+\sum_{\rm centro} c+\rho_f
\ \ge\ \frac{3r-1}{3r}\left(2M_r-\frac{T_*}{52}\right).}           \tag{10}
$$

Para cada paso de cada flanco, orientado desde el extremo exterior hacia el centro, calculamos
$$
H=12r[\rho_{\rm después}-\rho_{\rm antes}-c]_+ .
$$
Se tiene $H\le17r$ y $H=0$ si $m\ge3$. En efecto $12\rho=[2\ell-30]_+$ y su incremento es a lo sumo
$$
\max(2(m+25-q),m+24,2m+51-3q).
$$
Se usan las cotas inferiores de $q$ de `Corridor.controls` y $m=3\Rightarrow q\ge11$. Para esta última, si $q=10$, la suma de parejas da $10(x+z)\le20(x+z-7r-1)$, incompatible con $x+z\le14r-1$. Véase `Drift.outerCost`.

Por consiguiente el camino queda pagado siempre que
$$
T_*+\frac{13}{3r-1}\sum_{\rm flancos} H\le104M_r .               \tag{11}
$$
Así, cuando $N$ cuenta los pasos del centro con $T>0$ y $P$ los de los flancos con $H>0$, una violación de (3) implica (1) por $T\le278$ y $13\cdot17r/(3r-1)<74$. En especial, no hay condición pendiente en caminos enteros de suma a lo sumo 27. Tampoco la hay si el centro solo intercala los positivos de coste $T=0$ y los flancos tienen $m\ge3$. Se permite cualquier colocación de los máximos de déficit.

`Finance.lean` formaliza los umbrales de transporte, la suma por inducción de (8), la conversión de las reservas de entrada, (10) dados los perfiles y (1) dadas las cotas de pérdidas. La construcción por integración, (7), la elección de los umbrales para el camino completo y el enlace de este teorema con el ciclo están argumentados aquí, con el cálculo exacto de (7) en Python. En el código `k` suma $rc$ y `Bands.slack` vale $12\rho$.

### Límite de la condición suficiente

No cabe imponer (11) a todos los caminos admisibles. `transport.py` comprueba una palabra explícita con $r=4000$ y 3550 capas. Parte de $(x,L)=(42800,3200)$, usa $(12,14,1)$, mil veces $(14,13,1)$, 180 veces $(13,14,1)$ y $(9,16,1)$. Para cada triple se añaden $x,y,z$ usando (2). Se anteponen $2d,L$ y se agregan al final el último $R$ y $2d$. Todos los contactos enteros se cumplen, el excedente del periodo es 324508 y el coste del camino multiplicado por $r$ es 4711088. Se obtiene $T_*=22000>104M_r$ con flancos vacíos. La palabra está pagada. Este ejemplo descarta que la sola admisibilidad fuerce (11). La estimación cobra pérdidas por el avance de $J$ incluso en zonas donde la densidad real necesaria es cero.

## 6. Una segunda mejora, con suma cíclica en Lean

Para $r\ge320$ damos una nueva cota de truncamiento que depende de $B$ incluso si $S$ queda fijo. Tomemos
$$
\begin{aligned}
M&=\min(50(14r-24-S),27(27r-39-S-A),27(27r-39-S-B)),\\
h&=[13r+32-S]_+,\\
\xi_j&=14B-j(S+r-5)+13r-65-S+(13-j)(1+j),\\
U_j&=\min(h,[\xi_j]_+),\qquad (c_1,\ldots,c_6)=(40,16,9,5,3,2),\\
V&=[4M-50h-\sum_{j=1}^6c_jU_j]_+,\qquad
\beta(A,B)=\frac{r-6}{2800r}V .
\end{aligned}
$$
Por construcción $V\le216[\ell-15]_+$ y $\beta\le\rho$. La banda permitida es $[-\beta(B,A),\beta(A,B)]$.

Sea $f$ no decreciente y $1/2$-Lipschitz, $|f|\le C/2$ y $f(D)-f(D')\ge -m$ en cada paso negativo. El precio
$$
G_0=D/(3r)+(1-1/(3r))f(D)
$$
paga $\Delta G_0\le c$ por la identidad del apartado 1. Su truncamiento a la banda indicada sigue pagando si
$$
C\le C_r^*=\frac{3(r-6)(275r-6700)/700-54r}{2(3r-1)} .             \tag{12}
$$
Estos son los tres casos de la prueba.

**Pasos no positivos interiores.** Se excluye por el momento $m=0,q=14$ con $S$ o $S'$ mayor que $12r-28$. En el resto, en ambas orientaciones de los dos cortes, $V\ge4M-125h\ge275r-6700$. Para $m<0$ basta $3(x+z)\le25r-35$. Con $m=0$ se usan $S\le11r-12$ si $q\ge16$, $S\le12r-28,\ D\le10r-16$ si $q=15$ y $M=50(14r-24-S),\ S\le13r-67$ si $q=14$. Las cotas se reflejan cuando corresponde. Como $|D|\le27r/2$, el precio no sufre truncamiento por (12).

**Pasos de suma 27 próximos al exterior con $q=14$.** Ahora $p+w=13$, $d_0=p-w=13-2w$, $\Delta B=w+1$, $\Delta h=d_0$ y $\Delta M=50d_0$. Las dos parejas de (2) garantizan
$$
0\le\xi_w,\qquad \xi'_w\le h',\qquad \Delta\xi_w=(w+1)(27-2w).
$$
El margen en $h$ usa $13+26w-2w^2\le97$ para $w$ entero. Si $j<w$, $U_j$ vale $h$ antes y $h'$ después del paso por la separación de las fases. Si $j>w$ y $j\le6$, $U_j$ no disminuye. Para $j=w\le6$ se aprovecha el aumento completo de $\xi_w$. Se obtiene $\Delta V\le-50$ para $w=1,\ldots,6$ y también para $w\ge7$, donde el incremento de la expresión interior es $75d_0$. En particular $\Delta\beta\le-5/r=c$. Véase `Corridor.move14`.

**Pasos positivos.** Sea $s=m+25-q$, sea
$$
L_*=\sum_{j=1}^6 c_j[(13-j)m+339-25j-(27-j)q]_+.
$$
Se tiene $U_j-U_j'\le[w-p]_++[(13-j)m+339-25j-(27-j)q]_+$ por $\Delta\xi_j=14(q-p)+(j+1)(p-w)$. Las tres formas de $M$ y los casos $h=0,h>0$ acotan $\Delta V$ por el máximo de
$$
200s,\ 108(m+24),\ 108(2m+51-3q),
150s+L_*,\ 108(m+24)-50s+L_*,\ 108(2m+51-3q)-50s+L_* .
$$
Todas son a lo sumo $2800m$ para $q\le15$ y $2700m$ para $q\ge16$. Se usa $7\le q\le m+25$ y para $m\le1,2,3,5,6$ respectivamente las cotas inferiores $12,11,10,9,8$. Véase `Transit.lean`. De nuevo $\Delta\beta\le c$.

En los dos últimos casos también se paga el cambio del límite inferior por reflexión. El máximo o mínimo de precios que pagan el mismo paso sigue pagándolo. `Pressure.mean` realiza la suma para la palabra.

### Altura obligatoria

Si $m<0$ e $y\le19r-32$, entonces $x+z\ge8r+q+23$. Por las parejas, $(2q-26)(x+z)\le(26-q)((2q-27)r+9-q)$. Esto excluye $q=14$ y $q\ge17$, donde $8(2q-26)-(26-q)(2q-27)=(q-17)(2q-29)+1$. También excluye $m\le-2$ al sustituir $26$ por $25$ en la desigualdad. Quedan dos familias.

| $q$ | $s=p+w$ | $H$ | Cota $\Delta_q$ para $sH-(x+z)$ | $L_q=D-D'$ |
|---|---|---|---|---|
| 15 | 11 | $(3r-6)/4$ | $(r-218)/4$ | 19 |
| 16 | 10 | $(5r-7)/6$ | $(r-152)/3$ | 22 |

Para $\theta=(2p-s)H+q-p$, el intervalo $[D',D]$ queda en
$$
[\theta-L_q-[1-2w/q]_+\Delta_q,\ \theta+[1-2p/q]_+\Delta_q].
$$
Esto se deduce de $x\le p(H-(sH-x-z)/q)$ y la cota análoga de $z$. Para cada $q$ por separado los intervalos se ordenan sin solaparse según $p$. Asignando densidad $1/L_q$ y sumando las dos familias resulta, tras centrar la primitiva, un perfil de oscilación
$$
W_r=19+\frac{98(r-218)}{1140}+\frac{7(r-152)}{66}\le C_r^* .
$$
Así todos los pasos negativos de altura limitada quedan pagados. Para los restantes se pueden insertar solicitudes de intervalos de la tercera nota con coste total $\le C_r^*-W_r$. Una solicitud de peso $b$ en $[l,h]$ tiene $0\le2b\le h-l$. Atenderá cualquier paso con $[l,h]\subseteq[D',D]$ y $b\ge -m$. Véanse `Tall.required` y `Tall.forced`. Estas pruebas no imponen condición de altura sobre pasos positivos o nulos. La misma desigualdad local y el truncamiento prueban (3) en cualquier camino que satisfaga la cobertura. Por tanto, en un camino que la viole se necesita $m<0$ e $y>19r-32$ en la misma ventana, además de (1).

## 7. Un solo camino puede superar el presupuesto uniforme

Sea $r\ge119$, $n=\lfloor(r-2)/16\rfloor$, $A_j=12(n-j)+1,\ B_j=12j+1,\ y=27r-12n-8$. Consideremos el periodo
$$
(2d,1,(A_j,y,B_{j+1})_{j=0}^{n-1},1,2d).
$$
Cada corte $(A_j,B_j)$ pasa al siguiente mediante $(3,15,3)$, con $m=-6$ y $D'=D-24$. Los contactos con conteos $4(n-j)+1,\lceil y/15\rceil,4j+5$ se satisfacen incluso con excesos exteriores positivos arbitrarios. En los dos extremos los excesos de $1$ y $2d$ son $d+1+A_0$ y $3d+1$. `Plateau.lean` comprueba el bloque general, los extremos por un lado, el telescopado y el pago por los extremos del camino. La concatenación y la reflexión para el otro lado se leen en la palabra anterior.

Cualquier perfil que atienda esos intervalos necesita oscilación al menos $6n$. El presupuesto de la tercera nota es $3(r^2-26r-258)/(7(3r-1))<r/7$, insuficiente. En $r\ge320$ tampoco basta (12), pues $C_r^*<11r/56<6n$. El ejemplo impide que la cobertura con ese presupuesto sea universal aun permitiendo un perfil distinto para cada camino. El transporte de (10) sí paga estos pasos.

## 8. Controles y cuestiones abiertas

El periodo negativo real de $t=10,r=16$ estudiado en la [segunda nota](https://github.com/Ivaj1/erdos-612-even-case/blob/239ebd5ff6b037bf373f727716f0672f4ecb7a91/research/612-ii-analytic-notes/Erdos612-ii-extremos.md) tiene catorce pasos exteriores $(15,15,1)$ o sus reflejos. Costaban en conjunto $154/16$ frente a $-234/16$ en el interior. Allí $p=q$ permite desplazar $S$ en 14 con coste $11/16$ manteniendo una anchura pequeña fija. Para $t=9$ esa configuración con $L=z\le r$ exige suma al menos 29 por `Seams.thin`. También cambian $h$, los límites de las etiquetas y las pendientes de (4). No se ha aplicado el transporte a $t=10$ ni se ha supuesto monotonía respecto a $t$.

Quedan caminos que incumplen (11) y exceden a la vez los presupuestos de cobertura. El ejemplo del apartado 5 advierte contra la pretensión de obtener (11) solo con contactos. La estimación (8) usa un precio de pérdida constante incluso para intervalos donde el perfil no cambia. Una posible mejora es cobrar la pérdida al cruzar los intervalos donde cambia la densidad. No se afirma que esto cierre la prueba. La adenda amplía la cobertura de tramos, pero quedan abiertos los flancos exteriores. Los demás multiplicadores conservan el estado anterior. Esta nota no sustituye los certificados de la clasificación ni resuelve el apartado (ii).

## Reproducción

Con Lean 4.37.1 y Python 3 en el `PATH`, desde esta carpeta, ejecutar `sh reproduce4.sh`. Solo se usan `Std`, los módulos incluidos y la biblioteca estándar de Python. Los doce módulos previos provienen de la revisión citada al principio. Los ocho nuevos son `Plateau`, `Corridor`, `Transit`, `Pressure`, `Tall`, `Drift`, `Reach` y `Finance`. `Audit4.lean` consulta los axiomas de los resultados principales. `audit4.txt` recoge la salida. Los objetos auditados usan a lo sumo `propext`, `Classical.choice` y `Quot.sound`. El fichero `SHA256SUMS` permite comprobar la integridad con `sha256sum -c SHA256SUMS`. La reducción de grafos a palabras se cita del repositorio de Ivaj. No se importa ni recompila el proyecto global.
