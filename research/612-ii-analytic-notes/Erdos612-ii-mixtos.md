# Erdős 612(ii) · Caminos mixtos y compensación por intervalos

**Ivaj · Tercera nota analítica · Contribución parcial.** Continuación de [las dos notas anteriores](https://github.com/Ivaj1/erdos-612-even-case/tree/832dfcd80d487538ff33c7e3559ea42294758a9c/research/612-ii-analytic-notes). Investigación y formalización asistidas por IA. La reducción a palabras escalares, el criterio de contacto y la contabilidad de aristas proceden del trabajo de Ivaj y de las fuentes atribuidas en el repositorio.

## Resultado

Sea $t=9$, $r\ge16$, $d=27r-9$. Para cualquier palabra periódica admisible de media estrictamente menor que $9r$ existe **una misma ventana** $(L,x,y,z,R)$ con los dos cortes marcados y

$$
\boxed{p+q+w<27,\qquad 3y\ge56r+56,\qquad 10y>189r-90.} \tag{1}
$$

La prueba incluye la suma cíclica en Lean (`Cycle.forced`). La condición de la derecha mejora asintóticamente el coeficiente $56/3$ a $189/10$. La igualdad de la cota de la izquierda sigue siendo posible localmente. Una ventana por sí sola no decide el signo de la suma.

Hay un segundo resultado sin restricción de altura. Sea $r\ge119$ y llámese **alta** a una ventana con ambos cortes marcados, $e=27-p-q-w>0$ y $10y>189r-90$. Se le asocia el intervalo

$$
I=[R-z,x-L],\qquad |I|=3(q-9)+e\ge 2e .
$$

Tómese cualquier lista finita de intervalos $[l_j,h_j]$ de extremos enteros, cada uno con peso racional $b_j\ge0$ y $2b_j\le h_j-l_j$. Se exige que cada ventana alta contenga en su $I$ algún intervalo de la lista de peso al menos $e$. Un intervalo de la lista puede servir para arbitrariamente muchas ventanas. Definamos

$$
B_r=\frac{3(r^2-26r-258)}{7(3r-1)},\qquad
W_r=9+\frac{7(7r-830)}{660}
+\mathbf 1_{r\ge210}\left(10+\frac{98(3r-630)}{5700}\right).
$$

Entonces una palabra deficitaria exige, **para toda lista que la cubra**,

$$
\boxed{\sum_j b_j>B_r-W_r.} \tag{2}
$$

La cantidad $B_r-W_r$ es positiva y crece como $(1/7-49/660-294/5700)r+O(1)$, aproximadamente $0.01704r+O(1)$. Por ejemplo, a rango 1600 vale aproximadamente 24.20. El teorema `Insert.required` formaliza (2) sin divisiones variables. Los coeficientes de $W_r$ se obtienen de dos progresiones de intervalos, sin tablas de rangos.

Como corolario en papel, agrupando las ventanas altas con idénticos $(q,e,x-L)$, la suma de $e$ sobre **tipos distintos presentes** supera $B_r-W_r$. Basta usar el intervalo completo de cada tipo con peso $e$. Incluso se pueden fusionar tipos si comparten un subintervalo suficientemente largo. También se puede usar una lista que cubra todos los pasos deficitarios, prescindiendo de $W_r$ y con umbral $B_r$, mediante el perfil inicial nulo del apartado 5.

**Límite.** No se sabe aún excluir las palabras que superan estas exigencias. La nota no demuestra la clasificación completa ni reemplaza los certificados generales de $t=9$. El apartado 6 muestra por qué un mismo perfil de la familia propuesta no puede servir para todas las palabras.

## 1. Datos y contabilidad cíclica

Usamos la [reducción escalar de v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/ScalarWord.lean) y el [criterio de contacto](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/Contacts.lean). Las anchuras $a_i$ y los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d$ son enteros positivos periódicos. Para $k_i=\lceil a_i/u_i\rceil$ se pide

$$
k_i\le 2r,\qquad
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
+[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i .
$$

En `Ledger.Word` se expresa el techo por $(k_i-1)u_i<a_i\le k_i u_i$. Se indexa desde cero y se imponen las condiciones en $i+1$ para todo $i\ge0$. La periodicidad incluye la unión del periodo. No hace falta suponer una cota superior explícita de las anchuras.

En $(L,x,y,z,R)=(a_i,\ldots,a_{i+4})$ sean $(p,q,w)=(u_{i+1},u_{i+2},u_{i+3})$. Tenemos

$$
x+y+z=d+q,\quad L+q=z+p,\quad R+q=x+w,\quad
qx+py\le2rpq,\quad qz+wy\le2rqw . \tag{3}
$$

Por ejemplo, si $p\le q$, para $k=\lceil x/p\rceil$ se usan $x\le kp$ y $x+y-(2r-k)q\le kp$. Se multiplica la primera por $q-p$ y la segunda por $p$. El caso opuesto usa el contacto de $y$.

El paso va del corte $(x,L)$ a $(R,z)$. Usamos $S=A+B$, $D=A-B$ y la [marca de Strip](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripEnd.lean)

$$
\ell(A,B)=\min\{14r-9-S,(d-2A-B)/2,(d-A-2B)/2\}>0 .
$$

Un paso interior tiene ambas marcas. Escribiremos $m=p+q+w-27$, $c=m+(9-q)/r$, $K=3r-1$. Directamente

$$
\Delta S=w-p,\qquad \Delta D=m-3(q-9),\qquad 3rc=K m+\Delta D. \tag{4}
$$

Por la segunda nota (`Seams.peak` y `minimum_cap`), $q\ge7$, $m\le1\Rightarrow q\ge12$, $m\le0\Rightarrow q\ge14$ y $m<0\Rightarrow3y\ge56r+56$. En particular $1\le e=-m\le11$ si hay déficit entero.

### Del coste de caminos a la media

El argumento cíclico se formaliza aquí desde los contactos, con la [identidad cuadrática](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/CrossBond.lean) y el [reparto de v18](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripCycle.lean). Sean $g_x=r-x/p$,

$$
H(x,p;y)=p g_x^2+(2(x+y)-d)g_x,\qquad
E(x,p;y,q)=H(x,p;y)+H(y,q;x).
$$

Las dos mitades de un vértice suman $U(x,p)=2(r+1)(rp-x)$. Una arista sin marca tiene $2(x+y)\ge d$, y (3) da $g_x+g_y\ge0$. Así $E\ge0$ en esas aristas. Dos marcas distan al menos tres posiciones, por las desigualdades dobles de las marcas y las ecuaciones de triples.

En una ventana se toman las mitades de $x,z$ correspondientes a los cortes marcados. Con dos marcas se toman además las dos aristas interiores completas. Con una marca se toma completa la arista interior próxima y la mitad de la lejana. Sin marcas se toma cero. La separación garantiza que ninguna arista sin marca se cobra por encima de su valor y que las marcadas se reparten en sus dos mitades (`Ledger.cover`). Con dos marcas la cantidad es $2r(r+1)c$. Con solo la de salida es

$$
J=E(x,p;y,q)/2+H(y,q;z)+U(z,w).
$$

El otro extremo se obtiene por reflexión. Si la reserva de entrada de camino en $(A,B)$ es $\eta(A,B)$, la de salida es $\eta(B,A)$. Basta un precio $G$ con $-\eta(B,A)\le G(A,B)\le\eta(A,B)$ y $\Delta G\le c$ en cada paso interior, extendido por cero fuera de las marcas. Al sumar sobre $i$, los términos de precio se cancelan por el desplazamiento $i\mapsto i+3$. La suma de aristas es

$$
2(r+1)(3r-1)\sum_i(a_i-9r).
$$

`Charges` divide las cargas por $r^2$. `Ledger` usa la convención de signo y escala $-12rG$. `Cycle.from_price` demuestra la conclusión para cualquier precio que cumpla esas condiciones.

También basta pagar cada camino abierto con sus dos reservas. En efecto, desde cada corte marcado se minimiza la suma de costes más la reserva de salida entre todas las continuaciones finitas admisibles, incluida la vacía. El mínimo existe tras multiplicar por $12r$, pues son enteros acotados inferiormente por la reserva de entrada con signo contrario. Su opuesto da $G$ por anteposición de un paso. Véase `Envelope.transfer`. Esto incluye automáticamente los ciclos de marcas sin extremos y evita elegir un origen especial.

## 2. Reserva orientada

La reserva simétrica anterior era $\rho(A,B)=[\ell(A,B)-15]_+/6$. Usamos ahora

$$
\boxed{\eta(A,B)=\max\{\rho(A,B),\,11/12-B/r\}.} \tag{5}
$$

**Dos obstrucciones exactas.** `Obstruction.lean` da las palabras completas y comprueba posición por posición sus contactos cíclicos. Los caminos de la tabla tienen cortes final e inicial reflejados. Sus dos marcas exteriores siguientes, a distancia tres, están apagadas. Los números de la última columna son el superávit de la palabra completa.

| $r$ | Entrada | Pasos | $\ell$ | $\sum c$ | $2\rho+\sum c$ | $2\eta+\sum c$ | $\sum (a_i-9r)$ |
|---|---|---:|---:|---:|---:|---:|---:|
| 17 | $(210,4)$ | 26 | 13 | $-4/17$ | $-4/17$ | $115/102$ | 603 |
| 20 | $(247,3)$ | 29 | 17 | $-25/20$ | $-7/12$ | $17/60$ | 719 |

Por telescopado, ni siquiera un precio dependiente de la posición podría obedecer todas las transferencias de estas palabras con $|G|\le\rho$. Esto explica por qué conviene incorporar la orientación del extremo. La segunda nota solo había demostrado la suficiencia de $\rho$ bajo condiciones adicionales.

**Prueba de (5).** Para una única marca de salida sean $\varepsilon=1/r$, $(X,Y,Z)=(x,y,z)/r$, $g=1-X/p$, $h=Y/q-1$, $v=Y-d/(2r)$ y $\tau=(d/2-R+1)/r$. La identidad de la segunda nota da

$$
J/r^2=pg^2/2+(X+v)(g-h)+3qh^2/2-2(v+Z)h+2(1+\varepsilon)(w-Z).
$$

Tenemos $X+v\ge0$, $g\ge h$, $h\le1$, $\tau\ge0$, $v+Z=\tau+(w-1)\varepsilon$. Por tanto
$$
J/r^2\ge 2(1+\varepsilon)(1-Z)+3qh^2/2-2\tau h .
$$
Si $Z\ge11/12$ o $\ell\ge41/2-6Z$, basta la reserva anterior. En el resto se obtiene $\tau\le17/10$ sustituyendo las tres posibles expresiones de $\ell$ y usando $\varepsilon\le1/16$. En detalle, una de las siguientes igualdades se cumple
$$
\varepsilon\ell=\tau+1/2-Z-11\varepsilon/2,\quad
\varepsilon\ell=\tau-\varepsilon-Z/2,\quad
2\varepsilon\ell=\tau+27/2-11\varepsilon/2-2Z.
$$
Si $h\le0$ el término adicional es no negativo. Si $h>0$ y $q\le11$, entonces $qh\ge\tau-Z+27/2-9\varepsilon/2-q$ da $3qh\ge4\tau$. Para $q\ge12$ basta $18h^2-(17/5)h\ge-1/6$. En todos los casos $J\ge2r(r+1)\eta(R,z)$. Véanse `Directional.lean` y `Charges.spare`.

## 3. Todos los empalmes de suma 27 y 28 sin pasos inferiores

**Teorema (`Mixed.compensation`).** Si cada paso tiene $m\ge0$, cualquier orden de los pasos cumple $\eta_i+\sum c+\eta_f\ge0$ para $r\ge16$. Se requieren los contactos laterales enteros solo cuando $m=0$ y $16\le r\le27$. Para $r\ge28$ ya sirve el precio truncado de `Seams.transfer`.

Se explica el tramo nuevo $16\le r\le27$. Sea $M$ la suma de los $m$ recorridos desde el inicio, $T=14r-24$, $\nu=D+3S=4A+2B$ y
$$
H=D_0-3r\eta_0-K M .
$$
Probaremos que mientras $H>0$ se cumple $H\le D$, y que un paso que parte de $H>0$ también deja $H'\le D'$.

Antes del primer cero, cada paso positivo tiene $c\ge0$. En efecto $q\le m+25$. La única excepción aritmética posible es $(r,m,q)=(16,1,26)$, que (3) excluye al usar $p=w=1$, $x,z\ge26$. También $-\Delta S\le14m$, pues $q\ge12$ si $m=1$ y $q\ge7$ en general. Además $-\Delta\nu=54+2m-6w\le50m$. Por (4) se conserva $H\le D$.

Si el residual sigue siendo positivo, en la entrada se tenía $D_0>0$. Se obtienen las tres cotas

$$
H\le 27r/2-KM,\quad
H\le 9S-108r+152+79M,\quad
H\le \nu-3T-3(r-17)M . \tag{6}
$$

La primera procede de la marca. La segunda usa $12r\eta_0\ge16(27r-38-2S_0)$ y la cota sobre $-\Delta S$. La tercera usa $3r\eta_0\ge3(T-S_0)$. Para esta última, si $A_0\ge B_0$ y $S_0<T$, $\ell-15$ es el mínimo de $T-S_0$ y $T-S_0+(B_0-r+9)/2$. Si se alcanza la segunda expresión, se combinan $12r\eta_0\ge16(2(T-S_0)+B_0-r+9)$ y $12r\eta_0\ge11r-12B_0$ con pesos $3/7,4/7$.

**Primer cero.** Escribamos $C=(2q-27)r+9-q$. Al descartar la demanda exterior de los dos contactos laterales se obtiene
$$
(q-p)\lceil x/p\rceil\le z+C,\qquad
(q-w)\lceil z/w\rceil\le x+C .
$$
Como $p+w=27-q<q$, el redondeo común de la segunda nota da $x\le p h_q,z\le w h_q$, con $h_q=\lfloor C/(2q-27)\rfloor$. Así $h_{14}=r-5$, $h_{15}=h_{16}=h_{17}=r-2$ y $h_q=r-1$ para $q\ge18$.

Por tanto $S=x+z+p-q\le12r-28$ en este rango. Si $H>0$, (6) implica $2\le M\le4$, $\nu>42(r-2)$ y, para $r\ge17$, $\nu>48(r-2)-78$. Con $\nu\le(4p+2w)h_q+2(p-q)$ esto fuerza $q=15$ y $p=10$ u $11$. En particular $H\le K$ por (6) y $\nu\le46(r-2)-8$, usando la primera de (6) cuando $r=16,M=4$.

Pongamos $h=r-2$. Si $p=11$ se tiene $x\ge11h-11$ y el primer contacto da $z\ge h-4$. Si $p=10$ se obtiene $x\ge10h-4$ y el contacto da $z=2h$. Las dos salidas $(A,B)=(R,z)$ posibles cumplen
$$
11h-25\le A<11h,\quad h-4\le B\le h
\quad\text{o bien}\quad
A\ge10h-17,\quad B=2h .
$$
En ambos casos $D'\ge K$, suficiente para conservar el invariante.

**Aislamiento.** Un nuevo cero tendría excesos $(P,Q,W)$ y tercera anchura $Z=B+Q-P$. Para $Q\ge18$ se tendría $A\le8(h+1)$. Para $Q=14$, si $W=1$ falla $Z\le h-3$. Si $W=2$ falla $A\le11(h-3)$ en la primera salida o $Z\le2(h-3)$ en la segunda. Si $W\ge3$ falla $A\le10(h-3)$.

Para $15\le Q\le17$ se necesita $P\ge9$. Si $W=1$ se fuerza $Q=15,Z=h$ y (3) da $A\ge11h$, imposible en la primera salida y la segunda ya excluye $Z=h$. Si $P=9$, la primera salida no admite $A\le9h$. En la segunda $W=2$ daría $Z>2h$ y $W\ge3$ fuerza $Q=15,W=3$, luego $Z=2h+6$ y $A\le3(Z+3h)/2<10h-17$. Solo quedaría $(10,15,2)$, que en la segunda salida exige $Z>2h$ y en la primera $A\le2(Z+3h)\le8h+10$. Queda probado el aislamiento (`Mixed.isolated`).

El siguiente paso, si existe, es positivo y consume al menos $K$, así que $H$ deja de ser positivo. La desigualdad $H'\le D'$ al atravesar ese paso se sigue de $c\ge0$. Se ha probado el invariante.

**Suma de ambos lados.** Desde el final se calcula el residual reflejado $J_i$ con diferencia $-D_i$. Una falta de pago equivaldría por (4) a $H_i+J_i>0$ en todo corte. Si $H_0\le0$, entonces $J_0>0$ y por el invariante reflejado $J_0\le-D_0$, contradictorio. Análogamente $H_{\rm final}\le0$. En el primer cruce $H_i>0\ge H_{i+1}$ tenemos $J_{i+1}>0$, luego $H_{i+1}+J_{i+1}\le D_{i+1}-D_{i+1}=0$. Esta contradicción termina el argumento.

## 4. Dos familias de intervalos de la diferencia

El siguiente argumento no exige que las ventanas de mayor déficit estén en los extremos del tramo central. Los pasos se pagan **en cualquier orden**, incluidos los de suma 27 y 28. Se utilizan las dos marcas y (3).

### Localización de los pasos negativos de altura limitada

Supongamos $m<0$ y $10y\le189r-90$. Con $T=x+z$, $s=p+w$ y $C=(2q-27)r+9-q$ se tiene

$$
81r+10q\le10T,\qquad qT\le s(T+C),\qquad
(2q-26)T\le(26-q)C .
$$

Esto excluye $q=14$ por sustitución. Para $q\ge17$, el coeficiente de $r$ en la diferencia entre la cota inferior y superior tras eliminar denominadores es
$$
81(2q-26)-10(26-q)(2q-27)=(q-17)(20q-288)+18>0,
$$
y los demás términos tienen el mismo signo. En $q=15,16$ la sustitución de $s\le25-q$ tampoco es posible. Por ello $m=-1$ y quedan solo dos familias (`Bands.types`).

Sea $H=C/(q-s)$ y $\delta=sH-T$. Sea $L_q=3(q-9)+1$, la caída de $D$.

| $q$ | $s$ | $H$ | $0\le\delta\le\Delta_q$ | $L_q$ | Rangos posibles |
|---|---:|---|---|---:|---|
| 15 | 11 | $(3r-6)/4$ | $(3r-630)/20$ | 19 | $r\ge210$ |
| 16 | 10 | $(5r-7)/6$ | $(7r-830)/30$ | 22 | $r\ge119$ |

Por (3), $x\le p(H-\delta/q)$ y $z\le w(H-\delta/q)$. La diferencia inicial es $D=2x-T+q-p$. Si $\theta=(2p-s)H+q-p$, se sigue que
$$
-(1-2w/q)\delta\ \le D-\theta\le(1-2p/q)\delta .
$$
En particular, **todo el intervalo recorrido** $[D-L_q,D]$ está contenido en
$$
I_{q,p}=\left[\theta-L_q-[1-2w/q]_+\Delta_q,\quad
                 \theta+[1-2p/q]_+\Delta_q\right]. \tag{7}
$$

Aquí $1\le p\le s-1$ y $w=s-p$. Dentro de cada familia, los intervalos son disjuntos y están ordenados por $p$. En efecto los centros distan $2H-1$ y las dos ampliaciones contiguas más $L_q$ suman como mucho $L_q+\Delta_q$, menor que $2H-1$ en el rango correspondiente. Las dos familias distintas pueden solaparse. Los lemas `geometry15` y `geometry16` comprueban el orden con denominador común 1200.

### Precio y truncamiento

Para $r\ge119$, sea $\Phi(D)$ la suma de las longitudes de $I_{q,p}\cap(-\infty,D]$ divididas cada una por su $L_q$, restando al final la mitad de la suma total. Solo se incluyen las familias activas. La suma total es exactamente $W_r$ del inicio. En efecto las sumas de los coeficientes de $\Delta_q$ de (7) valen $98/15$ y $7$. Así

$$
|\Phi|\le W_r/2,\qquad 0\le\Phi(v)-\Phi(u)\le (1/19+1/22)(v-u)\quad (u\le v).
$$
En cada paso negativo de altura limitada se cumple $\Delta\Phi\le-1$. Este hecho cuantifica el desplazamiento en un cambio de patrón sin cobrar dos veces un mismo intervalo del eje. En pasos que hacen crecer $D$ se tiene $\Delta D\le2m$, pues para $q\le8$ se sabe $m\ge6$. En consecuencia el precio interior
$$
G_0=\frac D{3r}+\Phi(D)
$$
satisface $\Delta G_0\le c$ por (4), admitiendo cualquier altura cuando $m\ge0$.

Falta ajustarlo a las reservas de los extremos. Definamos
$$
\beta(A,B)=\frac{r-6}{14r}[\ell(A,B)-15]_+,\qquad
G=\max(-\beta,\min(\beta,G_0)).
$$

Para $m\ge1$ se tiene $|\Delta\beta|\le c$. Los tres términos del mínimo de $2\ell$ cambian en valor absoluto a lo sumo $28m$ y, para $q\ge16$, a lo sumo $25m$. Esto se comprueba con (3), $p,w\ge1$, $q\ge7$ y $m=1\Rightarrow q\ge12$. En concreto, al crecer $2\ell$ las tres diferencias son $2(p-w),27+m-3w,2p-q-w$. Las cotas superiores bastan, y para el decrecimiento se refleja el paso. Si $q\le15$ basta $(r-6)m\le rm+9-q$ y si $q\ge16$ se usa $q\le m+25$ y $r\ge119$. El mínimo y el máximo conservan el límite superior de incremento.

Para $m\le0$ ambas marcas tienen $\ell-15\ge r+43$. Si $m<0$ se usa $3(x+z)\le25r-35$. Para $m=0,q=14$ se tiene $x+z\le13(r-5)$, $x,z\le12(r-5)$ y $p\le12$. Para $m=0,q\ge15$ se usan $S\le12r-28$ si $q=15$ y $S\le11r-12$ si $q\ge16$. Se refleja para el segundo corte. La marca da $|D|<27r/2$ y
$$
9+W_r\le\frac{(r-6)(r+43)}{7r}.
$$
Esta última desigualdad resulta al eliminar denominadores en los dos tramos de $W_r$ (`Bands.fits`). Por tanto $|G_0|\le\beta$ y el truncamiento no afecta al paso. Queda probada la transferencia (`Bands.transfer`). Para $16\le r<119$ no existe paso negativo bajo el límite de altura por `Bands.types` y sirve el apartado 3.

En conjunto se obtiene (1) mediante `Cycle.mean` y `Cycle.forced`. La restricción de altura se aplica solo a los pasos con suma inferior a 27. Pueden existir otras anchuras superiores al umbral.

## 5. Perfil adaptado a una palabra sin límite de altura

Elijamos ahora una función racional $f$ de argumento entero y una constante $C$ tales que

$$
|f|\le C/2,\qquad 0\le f(j)-f(i)\le (j-i)/2\quad(i\le j),\qquad C\le B_r .
$$

Para una ventana de déficit entero $e$ se pide $f(D)-f(D')\ge e$. Sin importar $y$, se puede usar el mismo truncamiento del apartado anterior, cambiando el precio interior a
$$
G_0=\frac{D}{3r}+\left(1-\frac1{3r}\right)f(D).
$$
La transferencia equivale antes de truncar a $\Delta f\le m$. En pasos de $m\ge0$ basta la cota de pendiente. Con $m\le0$ el precio cabe dentro de la reserva porque
$$
54r+2(3r-1)C\le \frac{6(r-6)(r+43)}7 ,
$$
equivalente a $C\le B_r$. Esta vez el perfil se puede elegir para la palabra completa (`Adaptive.mean`).

**Inserción de una exigencia.** Partimos de $f=\Phi$ y $C=W_r$. Para pagar $[l,h]$ con peso $b$ y $2b\le h-l$, sustitúyase
$$
f(i)\longmapsto f(i)+
\min\left(b,\left[\frac{i-l}{2}-(f(i)-f(l))\right]_+\right)-\frac b2. \tag{8}
$$

La corrección es no decreciente. Entre $i$ y $j\ge i$ aumenta a lo sumo $(j-i)/2-(f(j)-f(i))$. Por tanto mantiene la cota de pendiente y **conserva todas las exigencias que ya estaban pagadas**. En $[l,h]$ el incremento de la función resultante es al menos $b$, y la cota de tamaño pasa de $C$ a $C+b$. La inducción `Insert.fill` no exige disyunción ni orden entre los intervalos. Si $B_r$ alcanza para la lista completa, quedan pagadas todas las ventanas. Por contraposición se obtiene (2).

Este método admite también una optimización elemental en papel. Dado un periodo, en cada celda unitaria del eje de $D$ se puede elegir como pendiente el máximo de $e/|I|$ sobre los intervalos deficitarios que cubren esa celda, o cero si no hay ninguno. Todas las pendientes son a lo sumo $1/2$. Integrando y centrando, si la suma de las pendientes no supera $B_r$, el perfil cumple `Adaptive.mean`. Esta construcción particular y el corolario de tipos distintos no se han codificado por separado.

## 6. Dos límites que importan para continuar

### Ningún perfil fijo de esta familia basta

Para $r\ge119$ y $15\le x\le5r-7$ considérese la palabra cíclica de seis posiciones

$$
(2d,1,x,27r-2-x,9,x-14).
$$

Su ventana central tiene $p=8,q=16,w=2$ y los cortes $(x,1),(x-14,9)$. Las otras tres capacidades son $d+x-13,d+x+1,d+x-5$ en las posiciones $2d,1,x-14$. `Fixed.real` demuestra con variables simbólicas los seis contactos, las marcas y el superávit estricto. Por ejemplo, las dos condiciones laterales son $8\lceil x/8\rceil\le9+5r-7$ y $14\lceil9/2\rceil\le x+5r-7$.

El truncamiento no interviene en estos pasos. Pagar todos con un mismo perfil exigiría
$$
f(x-1)-f(x-23)\ge1.
$$
Se escogen $x=15,37,59,\ldots$ hasta el límite. Al telescopar se obtiene $C\ge\lfloor(5r-7)/22\rfloor>B_r$. Por tanto, para **cada** perfil del apartado 5 existe una palabra real en la que el precio falla (`Fixed.no_fixed`). La conclusión depende de la cota de tamaño de esa familia. No excluye otra reserva ni un precio que dependa de dos coordenadas con más libertad.

### Camino largo que escapa al criterio de partición anterior

El siguiente ejemplo simbólico está comprobado en papel. Sea $r=2n$ con $n\ge110$. Tómese la palabra

$$
(2d,1,\ (x_j,y_j,z_j)_{j=0}^{n},\ 12n-14,2d),
$$
con
$$
(x_j,y_j,z_j)=(25n-13j,\ 29n+3+12j,\ 2+j)\quad(0\le j<n),
\qquad (x_n,y_n,z_n)=(12n,41n,n+6).
$$

Las ventanas consecutivas de este camino tienen excesos $(13,14,1)$ y, en la última, $(10,15,1)$. Todas las marcas se comprueban en (3) y en $\ell$, con $L_j=j+1$. Los dos cortes exteriores a distancia tres llevan una anchura $2d$ y están sin marcar.

Para verificar los contactos, las anchuras laterales de cada triple admiten conteos a lo sumo $r$, y las cuatro posiciones de cierre admiten conteo 1. Las demandas entre dos posiciones laterales vecinas se anulan. En los triples iniciales se tiene
$$
\lceil x_j/13\rceil\le z_j+2n-5,\qquad 13z_j\le x_j+2n-5 .
$$
Para el último se verifica $5\lceil12n/10\rceil\le7n$ y $14(n+6)\le18n-6$. Estas son las dos demandas sobre los lados. En el centro sea $v=2r-\lceil y/q\rceil\ge0$. Si solo se activa el lado $x$, basta $(q-p)v\le z+C$ puesto que $v<\lceil x/p\rceil$. El lado $z$ es simétrico. Si los dos se activan basta $(q-p-w)v\le C$. En los triples iniciales $q=p+w$, $C=2n-5>0$, y en el último $q-p-w=4$ y $4v\le6n-6=C$ para $n\ge110$. Si no se activa ninguno basta la definición del techo. Así se verifican los contactos, incluidas las dos uniones con el cierre.

El primer paso tiene suma 28. Por ello en el criterio de la segunda nota que exige suma al menos 29 en los tramos exteriores, la parte central tendría que empezar ya en $(25n,1)$. Allí $2(7S+5D)=600n+4>7(27r-38)$, de modo que falla la condición de entrada incluso para déficit máximo 1.

En la última ventana, $D$ recorre $[11n-20,11n-1]$, intervalo sin intersección con (7). Para $q=15$ queda entre los de $p=9$ y $10$, y para $q=16$ entre los de $p=8$ y $9$. Por ello el precio del apartado 4 solo baja $19/(6n)$ frente a una deuda $1+3/n$. Sin embargo el coste de todo el camino es $n-7/2-3/n>0$. El déficit aislado cuesta únicamente una unidad en (8). Este ejemplo explica la diferencia entre exigir la transferencia de una fórmula fija y amortizar el camino.

## 7. Alcance y reproducción

Los módulos nuevos verifican (1) a partir de los contactos periódicos y (2) para cualquier lista con la propiedad indicada. Incluyen el paso cíclico completo en el modelo escalar. La traducción entre el problema de grafos y el modelo escalar se cita del repositorio. Los módulos autónomos no la formalizan de nuevo.

El precio bilineal $7A/20-AB/(45r)$ de la primera nota sigue siendo válido en su dominio. Para los caminos tratados aquí, el mínimo de continuaciones permite cerrar la suma cíclica sin requerir una segunda comparación bilineal en cada paso. No se ha deducido que toda palabra satisfaga el criterio de cobertura. Una palabra puede acumular ventanas de coste negativo y compensarlas con costes positivos que el presupuesto uniforme de (2) no distingue. El problema pendiente es aprovechar esos costes **en función de la posición de los intervalos**, en especial cuando se salta de una anchura pequeña a otra y se pierde la holgura exacta de los contactos.

Para $r=16,\ldots,118$ queda abierto el caso con algún paso negativo. Desde $119$ el criterio de perfiles tampoco es automático. Los restantes multiplicadores y rangos conservan el alcance de los trabajos anteriores. No se ha obtenido aquí una deducción de $t<9$ a partir de $t=9$ ni una demostración nueva de la tabla. Para control, en el periodo publicado de $t=10,r=16$ de la segunda nota los pasos exteriores $(15,15,1)$ cuestan $11/16$ y mueven $S$ en 14. El paso a (4), las restricciones de $q$ y los umbrales del apartado 4 usan específicamente $t=9$. No se aplica el nuevo argumento a ese periodo ni se asume monotonía en $t$.

**Reproducción.** Con Lean 4.37.1 y `lean` en el `PATH`, desde la carpeta de estas notas, ejecutar

```sh
sh reproduce.sh
```

Se usa únicamente `Std` y los módulos incluidos. `Endpoint.lean`, `Seams.lean` y `ContactRuns.lean` son dependencias de las notas anteriores. `Audit3.lean` consulta 24 declaraciones y muestra los enunciados principales. `audit3.txt` contiene la ejecución limpia. Los ejemplos finitos `real17` y `real20` se comprueban con el núcleo. Las declaraciones auditadas usan a lo sumo `propext`, `Classical.choice` y `Quot.sound`. No se usa `native_decide` ni se importa la compilación de certificados. Los módulos de esta nota son independientes de la compilación global del repositorio.

**Fuentes de contexto.** [Informe v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md), [ventanas y coste](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/CrossLocal.lean), [transferencia de Strip](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripLocal.lean) y [cierre de palabras](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/PortFrame.lean), además de las fuentes enlazadas en el texto.

