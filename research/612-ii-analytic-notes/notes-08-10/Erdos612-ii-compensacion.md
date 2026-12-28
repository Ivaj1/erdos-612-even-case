# Erdős 612(ii) · Compensación de intervalos y precios de dos anchuras

**Ivaj · Octava nota analítica · Borrador para revisión.** Investigación, redacción y comprobaciones asistidas por IA. Continúa las notas sexta y séptima y los [trabajos de Ivaj hasta la quinta nota](https://github.com/Ivaj1/erdos-612-even-case/tree/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes). El paquete contiene las dependencias locales empleadas.

## Resultados

* Para **nueve y todo $r\ge16$** se obtiene la media exigida si en cada paso entre cortes marcados con $p+q+w\le30$ se tiene $p,w\ge4$. En particular basta que todos los excesos sean al menos cuatro. Se admiten mezclas arbitrarias, cambios de orientación y cualquier longitud. La prueba usa el mínimo de cuatro expresiones explícitas.
* Una segunda regla para nueve admite **excesos de uno, dos y tres**. Paga tramos centrales de cualquier longitud mediante una función racional. Los huecos reciben dos reservas cuantitativas. Basta una desigualdad sobre la **suma** de sus saldos, con las tres clases de longitudes módulo tres. En particular se pagan sin límite de longitud los enlaces de la sección 4 con pares de excesos de suma al menos 28. Es un criterio suficiente.
* Para $r=200$ y para **todo $r\ge19\,801$** se demuestra una incompatibilidad. Ningún coste del corte de la forma $F(A)-F(B)$ puede pagar por separado todas las ternas centrales indicadas y todos los enlaces admisibles entre ellas. La contradicción vale sin regularidad de $F$. Los ejemplos cumplen incluso la condición suficiente de que las sumas de conteos vecinos no superen $2r$.
* Para **todo multiplicador** se completa en Lean la fórmula de reserva orientada de la séptima nota, ahora con una identidad de intervalo que explicita el saldo de los extremos. Se dan además pruebas analíticas autónomas sobre palabras para $t=1,2$ en todo $r\ge2$ y $t=3$ en todo $r\ge16$.

**Sigue abierta aquí la prueba analítica completa de (ii).** No se presupone monotonía en $t$. Ninguno de los argumentos depende de las superficies trianguladas, de los certificados de rangos ni de una búsqueda de periodos.

## 1. Problema, palabras y notación

Sean $r\ge2,\ t\ge1$ enteros, $d=t(3r-1)$. Se trata de la cota eventual de diámetro $|V|/(rt)+C$ en grafos simples finitos conexos sin $K_{2r+1}$ de grado mínimo **exactamente** $d$, con las constantes fijadas antes del grafo. La equivalencia previa permite absorber los órdenes pequeños en $C$.

En la reducción de Ivaj, el fallo de la cota equivale a la existencia de una palabra cíclica de anchuras enteras positivas $a_i$ de periodo $n>0$ con $\sum a_i<rtn$. Deben valer
$$
u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le2r,
$$
$$
 a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
 +[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i. \tag{1}
$$
Usamos $[s]_+=\max(0,s)$. Véanse [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean). Se citan `Scalar.width_iff`, `list_iff` y `Word.refute`. Las cotas adicionales de extracción sobre periodo o anchuras no hacen falta para las conclusiones positivas. La conversión entre palabras y grafos es previa al paquete. `HalfCore.Checks` conserva el intervalo exacto del techo y los dos términos de (1).

Hasta la sección 6 trabajamos con $t=9,r\ge16$. Para el corte en $j$ sean $(A,B)=(a_{j+1},a_j)$, $D=A-B$, $S=A+B$. En un paso de tres posiciones escribimos
$$
 (B,x,y,z,R),\qquad (p,q,w)=(u_{j+1},u_{j+2},u_{j+3}),\quad
 a=q-w,\quad b=q-p,\quad m=p+q+w-27 .
$$
La letra $a$ sin índice en un paso designa un desplazamiento. Los cortes son $(x,B)$ y $(R,z)=(x-a,B+b)$. Sean
$$
 h=(2q-27)r+9-q,\qquad K=x+z+h=2rq-y .
$$
De (1) y `Ledger.pair`,
$$
 x+y+z=27r-9+q,\quad K>0,\quad qx\le pK,\quad qz\le wK . \tag{2}
$$
Un corte está marcado si $S+9<14r$, $2A+B<27r-9$ y $A+2B<27r-9$. En ambos extremos marcados se dispone de $q\ge7$, de $q\ge12$ si $m\le1$ y de $q\ge14$ si $m\le0$, por `Seams.sum_pair` y `minimum_cap`.

## 2. Una clase completa para nueve

**Teorema.** Si en cada paso con ambos cortes marcados vale
$$
 \boxed{(p\ge4\ \land\ w\ge4)\quad\text{o bien}\quad p+q+w\ge31,} \tag{3}
$$
entonces $\sum a_i\ge9rn$. El punto de entrada formal desde (1) es `Balance.fourFromChecks`. En `Balance.allAtLeastFour` se da el corolario para $u_i\ge4$ en toda la palabra.

### El precio

Pongamos $c=40$ para $16\le r<40$ y $c=16$ para $r\ge40$. Cuando $A\ge B$, definimos
$$
\begin{aligned}
 U_1 &=520D,\\
 U_2 &=cD+60[25r-35-6B]_+,\\
 U_3 &=cD+95[27r-39-2A-4B]_+,\\
 U_4 &=95[27r-39-2A-2B]_+,\\
 T(A,B)&=\min(U_1,U_2,U_3,U_4).
\end{aligned} \tag{4}
$$
Para $A<B$ extendemos por antisimetría. El precio de `Ledger.Covered` es $f=-rT/160$. Para comprobar los extremos, escribamos
$$
 L_2=\min(2(14r-9-A-B),27r-9-2A-B,27r-9-A-2B).
$$
El término $U_4$ da $|T|\le160[L_2-30]_+$, que cabe en la reserva de `Mixed.reserve`. Basta demostrar
$$
 r\,(T(R,z)-T(x,B))\le 1920\,(rm+9-q). \tag{5}
$$
El traspaso desde (5) hasta la suma cíclica, incluidos cortes sin marca y contactos enteros, es el argumento previo `Cycle.from_price`, incluido en el paquete y aplicado en `Fours.four`.

### Por qué funcionan las cuatro expresiones

Escribimos $v=a+b=3(q-9)-m$. La variación de un mínimo está acotada por la mayor variación de sus términos. En un mismo sector, la parte positiva de una función afín tiene incremento a lo sumo la parte positiva del incremento. La reflexión invierte el paso y permuta $a,b$.

**Superávit entero, $m\ge1$.** En el sector positivo las posibles cotas para la variación son
$$
 -520v,\quad -cv,\quad -cv-360b,\quad -cv+190(a-2b),\quad
 0,\quad190(a-b).
$$
Se añaden las reflejadas. Al cruzar la diagonal en sentido decreciente la variación es no positiva. Al hacerlo en sentido creciente basta $-520v$ por $0\le T\le520D$ en el sector positivo. Todas las cotas son a lo sumo $1920m-120[q-9]_+$. En efecto, para $m=1$ se usa $q\ge12$, para $m=2,3$ se usa $q\ge9$ y en los tres casos $p,w\ge4$. Para $m\ge4$ bastan $q\ge7$ y $p,w\ge1$. La mejora $q\ge9$ si $m\le3$ se obtiene de $q(x+z)\le23K$ y $x+z\le14r+q-11$, que excluyen $7$ y $8$. Sustituyendo $w=27+m-p-q$ todas las comprobaciones son lineales, para ambos valores de $c$. Se verifican simbólicamente en `FourSteps`. Como $r\ge16$, esto da (5).

**Sin superávit, $m\le0$.** Se tiene $14\le q\le19$ y ambos desplazamientos son positivos. La geometría necesaria se deduce de dos desigualdades. Si $p+q+w\le s\le27$,
$$
 q(x+z)\le(s-q)K,\qquad qx\le(s-q-4)K, \tag{6}
$$
y simétricamente para $z$. En lo que sigue, $(A,B)$ denota cualquiera de los dos cortes, ordenado por tamaño para aplicar (4).

* Para $s=27$ se deduce $A+B\le13r-40,\ A\le9r-30$ y se cumple al menos una de las dos desigualdades $40(A-B)\le190B$ o $230A-210B\le1065r-1605$. La primera permite descartar $U_4$ por comparación con $U_3$, la segunda por comparación con $U_2$. Se usa además $cD\le U_4$ por las dos cotas de tamaño y la elección de $c$.
* Para $s=26$ se tiene $3(A+B)\le25r-35$ y $190A+20B\le1065r-1605$. En consecuencia $U_2=cD+60(25r-35-6B)$ y $U_2\le U_3$.
* Para $s=25$ vale $480A-120B\le1500r-2100$. Si $r\ge40$, también $504A-144B\le1500r-2100$. Luego $U_1\le U_2$.

Estos cálculos se pueden repetir eliminando $K$ en (6), usando $B_{\rm inicial}=z+p-q,\ R=x+w-q$ y los enteros $14\le q\le s-8$. `FourGeo` hace la eliminación para el corte inicial en su orientación original. `FourShape` usa el paso reflejado para el otro extremo y la permutación de las coordenadas. En las comparaciones de los mínimos se conservan las constantes enteras.

Para $m=0$ se tiene $a\le2b$ y $b\le2a$. En el sector positivo tanto la corrección de $U_2$ como la de $U_3$ son no crecientes. El incremento es a lo sumo $-cv$ también al cruzar la diagonal, pues el módulo del precio restante es al menos $c|D|$. Para $m=-1$, en un sector solo hay que comparar $-520v$ y $-cv-360b$ o su reflejada. Al cruzar se usa $3(x+z)\le25r-35$ de `Seams.peak`. Así, en el corte inicial positivo,
$$
 60(25r-35-6B)\ge180(x-B+b)
$$
y la cota reflejada usa $z-R+a$. Con $v=3(q-9)+1$ estas cotas dan una caída al menos $1920+3c(q-9)$. Para $m\le-2$ la caída es $520v$. En conjunto
$$
 T(R,z)-T(x,B)\le1920m-3c(q-9).
$$
Aquí $rc\ge640$, lo que prueba (5). Las comprobaciones de pendiente y de cruce están en `FourSteps` y `Fours.allSteps`.

Una palabra deficitaria tendría por ello un paso marcado en ambos extremos con **algún lateral de exceso a lo sumo tres y suma a lo sumo 30**. El testigo puede ser distinto de la terna de suma inferior a 27 forzada por la tercera nota. No se identifica uno con otro.

## 3. Pago racional de tramos centrales

Esta segunda estrategia es independiente de (3). Es aplicable incluso si algún exceso es uno. Pongamos $N=r-1$ y
$$
 d_x=15N+4x+8,\qquad
 P(x)=-\frac{x}{16}-\frac{475N^2}{16d_x},
 \qquad \pi(x)=16(x-P(x)).
$$
En cualquier intervalo de $n$ anchuras, con cortes $(A,B)$ y $(U,V)$ al inicio y al final, escribimos
$$
 E=\sum(a_i-9r),\quad \Delta=A-B-U+V,\quad
 I=48E-\pi(A)+\pi(B)+\pi(U)-\pi(V).
$$
Los intervalos se concatenan sumando $I$ exactamente.

**Lema central.** Una terna tiene $I\ge0$ siempre que
$$
 x,z\le9N,\qquad q\ge14\quad\text{o}\quad x+z\le9r, \tag{7}
$$
donde el límite individual se exige en ambas alternativas. No hace falta una marca. Como $E=q-9$ y $3E-\Delta=m$, la tesis es
$$
 16m+J(x,a)+J(z,b)\ge0,\qquad
 J(x,a)=16(P(x)-P(x-a))
       =a\left(\frac{1900N^2}{d_xd_{x-a}}-1\right).
$$

### Comparación de pendientes

Para $q\ge14$, $4\le a$ y $1\le x\le9N$, se tiene $d_xd_{x-a}\le(15N+4x)^2$. Usamos
$$
 \left(\frac{1900N^2}{(15N+4x)^2}-1\right)q(x+h)
 \ \ge\ 8\big((27-q)h-2(2q-27)x\big). \tag{8}
$$
Para verlo, si $q=14$ comparamos el paréntesis con $4(13N-2x)/(7(N+x))$ y usamos $h=N-4$. Si $q\ge15$ lo comparamos con $16(6N-x)/(5(3N+x))$. Las dos primeras comparaciones, tras eliminar denominadores y poner $s=x/N$, corresponden a
$$
16s^3-824s^2+6445s+25\ge0,\qquad
176s^3-456s^2-1345s+3525\ge0 .
$$
En la primera se usa $s\le9$ y $(9-s)(680-16s)\ge0$. En la segunda se restan múltiplos positivos de $(s-8/3)^2$ hasta $s=3$ y de $(s-27/10)^2$ en adelante. Los restos respectivos son $(2503-603s)/27$ y $(5215s-9897)/125$. Para terminar la segunda comparación se necesita
$$
2q(x+h)(6N-x)-5(3N+x)((27-q)h-2(2q-27)x)\ge0.
$$
Para $q=15$ resulta $270x$. Desde $q=16$, el término constante y el lineal al desarrollar en $q-16$ se controlan completando los cuadrados $(12x-31N)^2$ y $(6x-15N-16)^2$. El cuadrático es no negativo. `Ridge` comprueba estas identidades para $N\ge15$.

Ahora $aK\le q(x+h)$ por (2) y $J(x,a)\le16a$ si $a>0$. Por (8),
$$
 KJ(x,a)+16(q(x+h)-aK)\ge8((27-q)h-2(2q-27)x).
$$
Se obtiene multiplicando por $a$ y aprovechando el producto no negativo $(q(x+h)-aK)(16a-J(x,a))$. Al sumar los dos lados de la ventana sale el lema cuando $a,b\ge4$.

### Saltos cortos y cambios de signo

Para todo salto de (7), $2J(x,a)\ge-\max(a,-16a)$. Para $a\ge0$ se usa $d_xd_{x-a}\le2704N^2$, y para $a<0$ se usa $d_xd_{x-a}\ge225N^2$. Si $q\le13$, la positividad de $K$ y $x+z\le9r$ fuerzan $q\ge10$. En orden descendente $q=13,12,11,10$, la desigualdad $q(x+z)\le(p+w)K$ exige $p+w\ge15,18,25,45$, respectivamente. En todos esos casos
$$
 \max(a,-16a)+\max(b,-16b)\le32m .
$$
Si $q\ge14$ y uno de los saltos es menor de cuatro, solo se necesita una mejora cuando $q=14,\ p+w\le13$. Reflejando, sea $a\le3$. Para $p+w=12$ se tiene $p=1,w=11$ y $2x\le N-4$, $2z\le11(N-4)$. Resultan $J(x,a)\ge16$ y $J(z,b)\ge0$. Para $p+w=13$ las alternativas son $(p,w)=(1,12),(2,11)$. Respectivamente $x\le N-4$ o $x\le2(N-4)$. En ambos casos $J(x,a)\ge7$, suficiente con la cota general para el otro salto. Se verifican sin redondear la función racional en `Secant`, `SmallJump` e `Inner`.

### Los extremos de las ternas forzadas

Si $q\ge14$ y $m<0$, poniendo $Z=(15r-21)/2$ se obtiene
$$
 2(q-13)K\le qh,\qquad 2(q-13)x\le(25-q)h,\qquad x,z\le Z.
$$
La última comparación usa
$$
 (15N-6)(q-13)-(25-q)h=(q-16)(2N(q-15)+q-33)\ge0
$$
para $q$ entero. Ambos saltos son positivos. Luego las dos anchuras de cada corte son a lo sumo $Z$ y la terna cumple (7). `Balance.seeded` prueba las tres conclusiones. Si hay déficit, al menos una terna así existe por `Cycle.forced` y `Excursion.critical`.

## 4. Una cuenta común para los huecos

Consideremos ahora un hueco de longitud cualquiera, con $A,B,U,V\le Z$. Definamos
$$
 \Gamma=13E+5(B+U)-4(A+V)-18r+40,\qquad
 C(A,B)=3(5r-64)+5(A-1)+15(15r-21-2B).
$$
La contribución que se puede llevar a la cuenta común es
$$
 \boxed{\sigma=48\Gamma+C(A,B)+C(V,U)\ \le\ 13I.} \tag{9}
$$

En efecto, pongamos $\theta(x)=240x-13\pi(x)=19x-6175N^2/d_x$. El saldo exacto $13I-48\Gamma$ se separa en los extremos. Al inicial le corresponde
$$
 48(9r-20-A)+\theta(A)-\theta(B)
$$
y al final la misma expresión en $(V,U)$. La pendiente secante de $\theta$ en $s,t$ es $19+24700N^2/(d_sd_t)$. De $1$ a $A$ vale al menos 53 y de $B$ a $Z$ al menos 30. En la esquina $(1,Z)$ la desigualdad con $3(5r-64)$ se reduce, tras eliminar denominadores positivos, a
$$
 75w^3+28445w^2+466293w+878403\ge0,\qquad w=N-15 .
$$
Esto prueba (9). En Lean se eliminan las fracciones desde el principio con un múltiplo común de los $d_x$ de una vuelta, sin suponer que $Z$ sea entero.

**Regla global.** Se puede descomponer una vuelta en ternas de (7) y huecos con los cuatro extremos acotados por $Z$. Los huecos pueden tener longitudes distintas y signos distintos. Entonces
$$
 \boxed{\sum_{\rm huecos}\sigma\le624\left(\sum_i a_i-9rn\right).} \tag{10}
$$
En particular basta $\sum\sigma\ge0$. La concatenación de `Balance.Parts` obliga al segundo tramo a empezar al final del primero. La suma de $I$ es $48E$ al cerrar la vuelta. Esto demuestra (10) sin gastar otra vez las reservas. Los cortes intermedios de una sucesión de ternas no requieren cota por $Z$.

Una descomposición natural parte de todas las ternas con $q\ge14,m<0$, que no se solapan por `apartSeeds`. Se pueden ampliar los tramos centrales con otras ternas que cumplan (7) si sus nuevos extremos admiten (9). Al encadenar ternas contiguas se omite el hueco vacío. Si no hay ternas forzadas no hay déficit. El teorema `Balance.residualCase` reúne la existencia de una de ellas, el fallo de (3) y $\sum\sigma\le -624$ para **toda** descomposición de una palabra deficitaria.

### Las tres clases de longitud

Sea $j$ el corte inicial y $\ell=0,1,2$. El valor inicial de $\Gamma$ para esa longitud es, respectivamente,
$$
 A+B-18r+40,\qquad 5(u_{j+1}-1),\qquad
 18r-50-a_{j+1}-a_{j+2}+5(u_{j+1}+u_{j+2}).
$$
Al añadir tres posiciones al final, de excesos $(p,q,w)$, la variación exacta es
$$
 4(p+q-28)+5(w-1). \tag{11}
$$
Las identidades se deducen de las tres sumas de anchuras desplazadas y valen sin marcas. Por tanto un enlace de longitud $3k+1$ para el que la suma de (11) es no negativa aporta al menos $6(5r-64)$ a (10). Así se pagan, entre otros, los enlaces arbitrariamente largos con $p+q\ge28$ en esas ternas. Se permiten cambios de patrón y separadores variables.

**Control positivo.** Para $r=210$ se toman ocho ternas de excesos $(4,14,4)$, $x=81-10i$, $z=11+10i$, $y=d+14-x-z$ para $0\le i<8$. Siguen una anchura uno y 423 ternas $(d-81-13j,94+13j,1)$ para $0\le j<423$. Sus excesos son $(14,14,1)$. Se cierra el ciclo. Con 1294 capas, (10) da un superávit de anchuras al menos $\lceil94926/624\rceil=153$, frente al valor real 266. Se comprueban los contactos exactos. Las ternas del enlace contienen unos.

## 5. Por qué un precio separable de los extremos resulta insuficiente

Se trata de una obstrucción al **pago independiente** de clases de intervalos. Supongamos que para toda terna central de (7) y todo enlace entre dos ternas forzadas se puede cobrar
$$
 3E-\Delta+F(A)-F(B)-F(U)+F(V)\ge0. \tag{12}
$$
Aquí $F$ es arbitraria y puede elegirse de nuevo para cada $r$. La expresión incluye todo precio de corte de la forma $G(A)-G(B)$ por cambio de escala y suma de una función lineal. La $P$ de la sección 3 es un caso.

### Una incompatibilidad discreta

En este apartado $t=9$ y usamos una escala entera $s$. Tomamos $r=200,s=1$ o bien $s\ge100,\ 200s-199\le r\le200s$. Para una terna (12) exige
$$
 F(x)-F(x-q+w)+F(z)-F(z-q+p)\ge27-q-p-w . \tag{13}
$$
En una serie de $k$ pasos empleamos $x=x_0+(q-w)i$, $z=z_0+(q-p)i$, $1\le i\le k$. Es una forma de sumar desigualdades sobre ventanas distintas. No se afirma que la serie sea una trayectoria física.

Empezamos en $x_0=z_0=125s$. En las series diagonales $p=w$ tomamos sucesivamente los siguientes bloques $(q,p,k/s)$,
$$
 (16,2,2),\ (15,3,3),\ (16,3,8),\ (15,4,3),\ (17,3,3),\
 (16,4,10),\ (15,5,10),\ (17,4,2),\ (16,5,10).
$$
Los extremos divididos por $s$ son $153,189,293,326,368,488,588,614,724$. Se deduce
$$
 2(F(724s)-F(125s))\ge160s .
$$
De $898s$ a $1168s$ se usan $30s$ pasos diagonales con $q=15,p=w=6$, de coste cero. Por último, con $q=14,p=8,w=5$ se enlazan simultáneamente $1168s$ con $1429s$ y $724s$ con $898s$ en $29s$ pasos. El lado derecho de (13) sigue siendo cero. Sumando se obtiene
$$
 \boxed{F(1429s)-F(125s)\ge80s .} \tag{14}
$$
En cada serie se comprueba, para todo índice del intervalo, la condición suficiente
$$
 \left\lceil\frac{27r-9+q-x-z}{q}\right\rceil+
 \max\left(\left\lceil\frac{x}{p}\right\rceil,\left\lceil\frac{z}{w}\right\rceil\right)\le2r.
$$
Las anchuras de corte son positivas y $x,z\le9(r-1)$. La serie diagonal de suma cero puede tener $x+z>9r$, lo que está permitido por $q\ge14$. Cada ventana se realiza en una palabra poniendo $2d$ antes de $z+p-q$ y después de $x+w-q$, y cerrando entre los dos $2d$. Los dos cortes exteriores acolchados tienen conteos uno y los conteos laterales de la terna son a lo sumo $2r-1$. Por ello se cumple (1). El uso de estas pocas series da un testigo algebraico de imposibilidad y no se usa para probar resultados positivos de rango.

### Un enlace incompatible con (14)

Ahora sean $A=125s,\ B=1429s$ y
$$
 k=\left\lfloor\frac{27r-8-2964s}{25}\right\rfloor,\qquad
 b=25k-27r+8+2983s .
$$
Valen $19s-24\le b\le19s$ y $0<b<k$. Para $0\le i<k$ ponemos
$$
 S_i=A-i-\min(i,b),\quad
 X_i=27r-8-1554s-12i+\min(i,b),\quad
 Y_i=B+13+13i .
$$
Se usa también $S_k$ con la misma fórmula. El enlace consta de $S_0,X_0,Y_0,S_1,\ldots,X_{k-1},Y_{k-1},S_k$ y su reflejo, sin repetir $S_k$. Los excesos de los separadores son uno. En la primera mitad $X_i,Y_i$ tienen excesos $14,12$ para $i<b$ y $14,13$ después. Se cumple $S_k+2Y_{k-1}=27r-8$.

Delante se pone
$$
 (2d,\ B-14,\ A+5,\ d+15-A-B-5,\ B)
$$
y detrás su reflejo. En los dos extremos se reconocen los excesos $(1,15,10)$ y $(10,15,1)$ con suma 26. Los dos cortes del enlace cumplen las cotas de la sección 4 y las de corte pequeño de la nota séptima. `Mirror` comprueba la positividad, las ecuaciones de las ternas y las sumas de techos para vecinos, incluida la unión en el centro. Al cerrar entre los dos $2d$ el conteo en cada uno es uno, igual que en $B-14$ por su vecino $2d$. La condición de ambos vecinos de (1) se cumple simultáneamente.

Aquí $E=A-9r+9k-b$ y $\Delta=2(A-B)$. Por las ecuaciones anteriores
$$
 3E-\Delta=2(k-b-4).
$$
Al aplicar (12) al enlace se exigiría $F(B)-F(A)\le k-b-4<80s$, en contradicción con (14). Para todo $r\ge19\,801$ basta $s=\lceil r/200\rceil$.

Para $r=200$ se obtiene $k=97,b=16$. El enlace de 583 capas tiene $E=-818$ y exige un incremento a lo sumo **77**, frente al mínimo **80**. La palabra de 593 capas con los dos flancos tiene superávit $16\,388$. En los controles figura asimismo la variante de 599 capas con $A=120,B=1411,k=98,b=0$, cuyo enlace de 589 capas ya falla para la $P$ específica de la sección 3. La palabra completa y el intervalo tienen signos distintos.

El argumento se aplica incluso si se permiten funciones separadas distintas en $A,B$, siempre que se pidan las dos orientaciones. Promediando el precio con el negativo del precio reflejado se obtendría un precio separable antisimétrico. El argumento no impide que un tramo pague a otro, ni afecta a las funciones genuinas de dos variables de la sección 2.

## 6. Saldo exterior exacto para cualquier multiplicador

Volvemos a (1) con $r\ge2$ y $t\ge1$. Ponemos $b_i=a_i-ru_i$, $g_i=b_i/u_i$. Una posición con $b_i>0$ es alta. Es seleccionada si además $u_i\ge u_{i-1}+u_{i+1}$, y ordinaria en otro caso. Sea $J$ el conjunto de las seleccionadas. Se dice que la baja $b_i<0$ está libre cuando no es vecina de ninguna seleccionada. Definimos
$$
 \chi_i={\bf1}_{i\in J}(b_{i-1}+b_i+b_{i+1}),\qquad
 v_i=b_i-\chi_i.
$$
El teorema de capacidad de la séptima nota permite las cantidades en medias unidades
$$
 D_i=2u_{i+1}{\bf1}_{i+1\ {\rm ordinaria}},\qquad
 R_i=(2u_i-1){\bf1}_{i\ {\rm baja\ libre}},\qquad e_i=D_i-R_i,
$$
$$
 C_i=\max(0,e_{i-2},e_{i-2}+e_{i-4}).
$$
Se ha completado el paso desde las cadenas alternas a los índices físicos. Se extiende cada cadena de altas ordinarias por la seleccionada contigua en cada extremo que la tenga. `subpath` identifica exactamente las capacidades intervenidas. `oneSupply` y `twoSupply` cubren los tramos cortos, incluyendo demandas nulas. Se obtiene
$$
 0\le C_i\le\min(R_i,D_{i-2}),\qquad
 C_{i+2}=[C_i+D_i-R_i]_+ .
$$
Si tres demandas seguidas en esa paridad son positivas se usa `shortAll`. Si la primera es nula, $e_i\le0$. Si lo es la segunda o la tercera, la cota de una o dos demandas elimina el término más antiguo. Esto explica por qué no se necesita un reinicio especial al cerrar una vuelta.

El crédito real es
$$
 W_i^*=-b_i{\bf1}_{i\ {\rm baja\ libre}}
       -\tfrac12\big(C_i g_{i-1}+(D_i-C_{i+2})g_{i+1}\big).
$$
Las dos cantidades de servicio son no negativas, no rebasan las demandas vecinas y su suma es a lo sumo $R_i$. De ahí $W_i^*\ge W_i\ge0$ por la tarifa simétrica de la nota séptima. Se añade la siguiente **identidad para intervalos**. Si $s_i={\bf1}_{i\in J}$, definimos
$$
 \Lambda_i=2(s_i b_{i-1}-s_{i-1}b_i)
          -D_{i-1}g_i+C_i g_{i-1}+C_{i+1}g_i.
$$
Entonces
$$
 2(v_i+W_i^*)=\Lambda_{i+1}-\Lambda_i . \tag{15}
$$
La primera diferencia devuelve las dos bajas comprometidas por cada seleccionada, y el resto cancela el servicio a las ordinarias. Se sigue que
$$
 (3r-1)(rtn-\sum_i a_i)+\sum_i W_i^*=\sum_i\chi_i .
$$
`E612.Discharge.fluxInterval` en `Oriented.lean` verifica (15) en intervalos arbitrarios. `physicalAccount` verifica la igualdad cíclica desde (1) con los denominadores eliminados. Se usan desplazamientos fijos de índices para evitar restas truncadas al representar las secuencias con índices naturales.

Para ver la conexión con la sección 4, en un intervalo de nueve sea $B_{\rm tot}=\sum b_i$. Se cumple $B_{\rm tot}=r\Delta-(3r-1)E$ por las sumas de tres capas desplazadas. Por tanto
$$
 (3r-1)I/16
  =\Delta-3B_{\rm tot}+(3r-1)(P(A)-P(B)-P(U)+P(V)).
$$
Se puede reemplazar $B_{\rm tot}$ por $\sum(\chi_i-W_i^*)+(\Lambda_{\rm fin}-\Lambda_{\rm inicio})/2$. El crédito de (15) ya está incluido en el coste del intervalo. Agregarlo por segunda vez a (9) duplicaría recursos. Esta última conversión se presenta en papel.

## 7. Los tres primeros multiplicadores

La identidad $3\sum_i a_i=nd+\sum_i u_i$ reduce la conclusión a $\sum_i u_i\ge tn$. Para $t=1$ es inmediata.

Para $t=2$ tomemos una terna de excesos $(1,q,w)$ con $w\le2$, y anchuras $x,y,z$. Los pares implican $qx+y\le2rq$ y $qz+2y\le4rq$. Para la segunda desigualdad se ha usado $y\le2rq$. Sumando y usando $x+y+z=6r-2+q$ resulta $(q-3)y\ge q(q-2)$. La positividad entera excluye $q=1,2,3$. Se tiene la misma restricción al reflejar.

Así, entre las ternas de suma inferior a seis solo quedan $(1,1,3)$, $(3,1,1)$ y $(2,1,2)$. En los dos primeros casos la terna vecina hacia el tres suma al menos siete por lo anterior. Para $(2,1,2)$, con anchuras $x,y,z$, los pares dan $x+2y,z+2y\le4r$, de donde $3y\le2r+1$ y $z\ge2r+y-1$. Si el siguiente exceso fuese a lo sumo tres, su anchura $Z$ verificaría $3z+2Z\le12r$, y $y+z+Z=6r$ daría $z\le2y$, contradicción para $r\ge2$. Se asigna el déficit a la derecha, a una terna $(1,2,w)$ con $w\ge4$. Los tres tipos de terna receptora son disjuntos y cada receptora se usa una sola vez. Al sumar se obtiene la media, incluso en periodos cortos. Véase `Twos.rent`.

Para $t=3$ y $r\ge16$ triplicamos anchuras y excesos. Esto conserva los techos y multiplica ambos miembros de (1) por tres. El parámetro de grado pasa al de nueve. Se puede probar la media para toda palabra de nueve cuyos excesos sean divisibles por tres. Para $A\ge B$ usamos
$$
 T_3=\min(13D,\ D+4[12r-24-A-2B]_+,\ 4[27r-40-2A-2B]_+)
$$
y antisimetría. El precio es $-rT_3/4$. Basta $r\Delta T_3\le48(rm+9-q)$, donde $\Delta T_3$ es valor final menos inicial. El término exterior garantiza la reserva.

* Si $m>0$, entonces $m\ge3$ y $p,w\ge3$. Las posibles cotas $-13v,-v,3a-9b,8(a-b),0$ y sus reflejadas son a lo sumo $48m-3[q-9]_+$.
* Si $m=0$, $q\ge15$, $x+z\le12r-24$ y $a\le2b,\ b\le2a$. El incremento es a lo sumo $-3(q-9)$.
* Si $m<0$, las únicas posibilidades salvo reflexión son $(3,15,3),(3,15,6),(3,18,3)$. Por (2) se obtiene $x,z\le3r-6$ y en ambos cortes se aplica $13D$.

El argumento desde la palabra original se verifica en `TripleLift.lean`. La conclusión común es `Three.firstThree`. Estas pruebas no pretenden establecer prioridad histórica sobre los primeros multiplicadores.

## 8. Alcance exacto, controles y reproducción

La clasificación de referencia se documenta por separado en el [informe v29 de Ivaj](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md). La [quinta nota](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/Erdos612-ii-potencial.md) da un argumento híbrido para nueve desde 700. En esta nota no se ha vuelto a ejecutar esa verificación ni la compilación global.

El enunciado de nueve sigue pendiente para palabras que incumplen (3) y para las que no se garantiza un reparto como (10). Un obstáculo concreto al usar (4) fuera de (3) son los flancos con $(p,q,w)=(1,14,12),(1,14,13)$ y sus reflejados. La obstrucción de (12) exige tratar el estado de ambos extremos o usar saldo de tramos vecinos. No se han deducido aquí los demás umbrales positivos, los rangos pequeños para tres, ni una explicación completa de las excepciones de diez. La nota séptima solo trataba el patrón concreto de nueve ternas en rango doce. El control de rango 16 y multiplicador diez de Ivaj conserva exactamente una unidad de déficit.

Se incluyen 21 módulos anteriores necesarios y 23 de esta nota, además de `Audit9.lean`. Los 78 resultados consultados solo utilizan `propext`, `Classical.choice` y `Quot.sound`. No se usa una tabla de certificados. Las pequeñas alternativas enteras en desigualdades de (6), por ejemplo, se deducen de los propios límites de $q$.

* Los archivos `FourGeo`, `FourShape`, `FourSteps`, `Fours` y `Combination` prueban la sección 2 incluyendo la aplicación cíclica.
* De `Ridge` a `Winding` se comprueban los incrementos racionales, los precios de extremos, las tres identidades de longitud y la desigualdad de una partición de una vuelta. La selección de una partición conveniente es libre. El paquete no contiene una prueba de que se pueda elegir siempre una con saldo no negativo.
* `Lanes` y `Mirror` prueban las cotas de las series y contactos, la incompatibilidad para precios enteros con escala positiva arbitraria y el umbral uniforme del testigo. La extensión a valores reales por la misma suma y la concatenación física con acolchados se explican en papel. Los ejemplos completos se comprueban adicionalmente en Python.
* `Physical`, `LocalFlow`, `Oriented` y `ExactFlow` completan el reparto periódico. `Twos`, `Tent`, `Thirds` y `TripleLift` prueban la sección 7.
* `controls9.py` verifica instancias exactas, incluido el [periodo negativo de diez](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/check_612_arcs.py). Estos controles y los experimentos usados para elegir constantes no son hipótesis de la prueba.

En un directorio descomprimido, con Lean 4.37.1, Python 3 y una terminal POSIX, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce9.sh
```

El script compila desde cero los módulos con `Std` en un directorio temporal y compara la auditoría y los controles con las referencias. No requiere red ni una copia del repositorio completo.
