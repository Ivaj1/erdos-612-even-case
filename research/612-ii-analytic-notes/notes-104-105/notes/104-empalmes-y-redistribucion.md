# Erdős 612(ii) · Empalme de cortes, redistribución y precios no separables

**Ivaj · Nota CIV.** Asistencia de IA en investigación, experimentación, formalización y redacción.

> [Alcance y reproducción](../README.md) · [Auditoría](../AUDIT.md) · [Nota CIII](../../notes-21-103/notes/103-criterio-alternante.md). En `notes-104-105`, ejecute `python3 verify.py --replay`. Para los comandos individuales al final del texto, prepare primero `python3 verify.py --export 104 nota-104` y entre en `nota-104`.

## Resultados y alcance

La pregunta sigue siendo si se puede probar la clasificación completa sin recorrer el inventario de certificados de v30. Esta nota da una reducción general y dos resultados cuantitativos. **La demostración analítica completa sigue abierta.**

* Para todos los enteros $r\ge2,\ t\ge1$, si existe el precio entero de CIII, se puede escoger decreciente en sentido amplio en la primera anchura, creciente en la segunda y con variación de a lo sumo uno al cambiar una sola anchura en una unidad. Se da el mayor de estos precios con el techo de CIII. Un criterio equivalente permite descartar tramos por sustitución con dos tramos más cortos, incluso cuando los cortes que se quieren empalmar son distintos.
* Para $t=9$ se construyen tramos alternantes de longitud $6m-1$ para cualquier $m\ge1$ y cualquier $r\ge400m$. **Ningún subtramo no vacío** se puede abaratar o igualar mediante una ruta más corta con conteos a lo sumo $11r/10$, ni siquiera permitiendo empalmes de pago en cualquier posición. En cambio, una redistribución de cuatro unidades en las cinco primeras capas sí permite partir el tramo sin aumentar el coste total. Se da un criterio algebraico de redistribución para ventanas de cinco capas en cualquier posición.
* Ningún precio de la forma $F(x)-G(L)$ puede satisfacer el criterio alternante en $r\ge11,\ t\ge6$. En los dos casos de interés se exhiben ternas y capas individuales que fuerzan una discrepancia explícita de al menos seis para $t=9,\ r\ge16$ y de al menos tres para $(r,t)=(12,10)$. En $t=9,\ r\ge221$ se fuerza una discrepancia superior a $r/36$. Las funciones $F,G$ pueden depender de los parámetros y no necesitan regularidad.

Los enunciados principales son `Beach.criterion`, `Beach.short`, `Beach.trade`, `Beach.railRoute`, `Crest.family` y `Knoll.uniform`, `critical`, `twelve`, `required`. Las dos obstrucciones tienen sentidos diferentes. La primera trata de rutas que intentan sustituir un intervalo con menos capas. La segunda trata de la forma funcional del precio que se pretende utilizar en todos los tramos.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Modelo y precio

Escribimos $d=t(3r-1)$. Una palabra admisible de periodo $N>0$ tiene anchuras enteras $1\le a_i\le2d$, excesos $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$ y conteos $m_i=\lceil a_i/u_i\rceil\le2r$. Los contactos exactos son
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i,\qquad [c]_+=\max(0,c).
$$
Los vecinos se cuentan con multiplicidad. El déficit es $\sum a_i<rtN$. Se dice **bajo** si $m_i\le r$ y **alto** si $m_i>r$.

Un tramo de CIII va de $(L,x)$ a $(z,R)$. Tiene una lista no vacía de anchuras interiores que comienza en $x$ y termina en $z$. Se imponen las condiciones en todas ellas, con $L,R\in[1,2d]$ exteriores para las dos ternas de frontera. Los dos extremos interiores han de ser bajos y pueden coincidir. En su contacto se puede ignorar la demanda desde el exterior. En Lean se pueden poner fuera conteos uno con exceso igual a la anchura exterior. El coste es $b=\sum_{\mathrm{interior}}(a_i-rt)$.

Por `Quoin.criterion` de CIII la ausencia de déficit equivale a la existencia de una función entera $P$ tal que
$$
 P(L,x)-P(z,R)\le b. \tag{1}
$$
Solo se exige (1) para listas que alternan bajo, alto, bajo, etc., incluida la de una capa. Entonces (1) vale para todos los tramos, porque dos altos no pueden ser adyacentes y se puede cortar entre dos bajos. La suficiencia incluye palabras sin cortes entre bajos. En efecto, `Quoin.deep` encierra arbitrariamente muchas vueltas de una palabra deficitaria entre dos extremos de coste adicional acotado y consigue un tramo de $(1,1)$ a $(1,1)$ de coste estrictamente negativo.

## 2. Aumentar anchuras respetando los contactos

Dos capas interiores vecinas $X,Y$ tienen $m_X+m_Y\le2r+1$. Si la suma fuera mayor, la demanda de $Y$ en $X$ excedería $u_Y$, mientras que la holgura en $X$ es menor que $u_X$. La desigualdad inversa seguiría intercambiando los vecinos.

Al aumentar varias anchuras dentro del intervalo permitido, en cada posición modificada el aumento de exceso es al menos el de anchura. El nuevo conteo no supera el anterior. Si el conteo central baja, su suma con el de cada vecino pasa a ser a lo sumo $2r$. Ambas demandas se anulan. Si se mantiene igual, la demanda desde un vecino crece como máximo en el aumento de su anchura, pues su exceso no disminuye. El aumento disponible en el producto de conteo por exceso cubre la suma de los aumentos de las tres anchuras. Son `Beach.raisePoint`, `together`, `cheaper` y `contact`.

En particular, al aumentar $L$ y $x$, las únicas capas interiores cuyos datos hay que recalcular son la primera y, si existe, la segunda. La demanda que percibe la tercera solo puede disminuir. Si la lista tiene una capa, también aumenta la última anchura interior. `Beach.riseLeft` y `riseRight` tratan por separado los extremos coincidentes y las listas de dos y más capas.

Sea
$$
 C(L,x;z,R)=[z-L]_+ +[x-R]_+.
$$
Dados tramos de $(L,x)$ a $(z,R)$ y de $(f,g)$ a $(a,y)$, aumentamos las anchuras en el empalme hasta $\max(z,f)$ y $\max(R,g)$. Los dos extremos interiores siguen siendo bajos y por tanto se pueden concatenar. Solo se paga lo que ha crecido dentro de las listas. Si los costes son $b,c$, el nuevo tramo cuesta exactamente
$$
 b+C(z,R;f,g)+c.
$$
Las exteriores finales siguen siendo $L,y$. Las interiores finales pueden haber aumentado en los casos de una sola capa. Es la precisión que recoge `Beach.joinable`.

## 3. Precio máximo con incrementos cero o uno

Fijamos $T=\lceil d/(4r-4)\rceil$ y un entero $0\le2j<d$. Sea $U(L,x)=\max(T,L-j,L+j-x)$ como en CIII. En ausencia de déficit, definimos
$$
 P(L,x)=\min\left(\{U(x,L)\}\ \cup\
 \{C(L,x;f,g)+b+U(R,z): (f,g)\longrightarrow(z,R)\text{ de coste } b\}\right). \tag{2}
$$
El cierre por tres capas de CIII da $b\ge t-U(f,g)-U(R,z)$. Por $U(f,g)\le U(L,x)+C(L,x;f,g)$ todos los valores en (2) están por encima o a la altura de $t-U(L,x)$. La opción inicial también lo está porque $2T\ge t$. El mínimo existe por integridad.

Para (1) se considera la opción minimizadora en la salida. Si es la primera, basta usar el propio tramo en (2). En otro caso se usa el empalme anterior. Un aumento de la primera anchura interior no cuesta nada al evaluar el salto desde la entrada original. Un aumento de la última tampoco hace crecer el término terminal $U$. Esto da (1) sin suponer que el empalme respete literalmente las dos anchuras interiores de los extremos.

La desigualdad triangular de $C$ y la forma de $U$ dan
$$
 P(L,x)-P(z,R)\le C(L,x;z,R). \tag{3}
$$
Al variar una anchura en una unidad en ambos sentidos se deducen las propiedades anunciadas. Todo precio con (1), (3) y el techo $U(x,L)$ satisface todas las cotas superiores de (2), luego el precio construido es el mayor en esa clase. Véanse `Beach.choose`, `best` y `criterion`. La fórmula (2) todavía depende de tramos arbitrarios.

## 4. Puente óptimo de una capa y sustituciones

Con cortes de anchuras admisibles, pongamos $M=\max(x,z)$ y
$$
 B(L,x;z,R)=\max\big(M-rt,\ (2r-1)t+\lceil M/r\rceil-L-R\big),
 \qquad D=\min(C,B).
$$
Entre los recorridos que usan un salto (3), una sola capa baja y otro salto (3), el coste mínimo es exactamente $B$. En efecto, si la capa es $a$ y sus exteriores $f,g$, se necesita
$$
 f+a+g\ge d+\lceil a/r\rceil .
$$
El coste es $C(L,x;f,a)+a-rt+C(a,g;z,R)$. Los dos términos que penalizan $a$ suman al menos $[M-a]_+$. Así se obtiene la primera rama. Para la segunda se usa además $\lceil M/r\rceil\le\lceil a/r\rceil+[M-a]_+$ y la cota de la terna. El mínimo se alcanza con
$$
 a=M,\quad g=R,\quad f=\max(L,d+\lceil M/r\rceil-M-R).
$$
Como $\lceil M/r\rceil\le M$, se respeta $f\le2d$. Son `Beach.minSingle` y la construcción de `Beach.atMost`.

**Criterio de sustitución.** La ausencia de déficit equivale a que haya un precio entero con
$$
 P(L,x)-P(z,R)\le D(L,x;z,R) \tag{4}
$$
para todo par de cortes de anchuras admisibles y con (1) para los tramos que satisfacen a la vez las tres condiciones siguientes.

1. La lista es alternante.
2. $b<D(L,x;z,R)$.
3. No hay dos tramos de longitudes estrictamente menores que la original, uno que parte de $(L,x)$ y otro que termina en $(z,R)$, tales que la suma de sus costes más $D$ entre la salida del primero y la entrada del segundo sea a lo sumo $b$.

No se pide que los dos tramos sean sublistas. Para la necesidad se toma (2) y se aplica la fórmula del puente. Para la suficiencia se demuestra (1) por inducción fuerte sobre la longitud. Si falla la segunda condición se usa (4). Si falla la tercera se aplican las dos cotas más cortas y (4) en medio. Si la lista no alterna se corta entre dos bajos. Los casos restantes son la hipótesis. Esto prueba `Beach.short`. `Beach.requires` garantiza que los tramos restantes tienen al menos tres capas.

## 5. Redistribución en cinco posiciones

En un tramo de cualquier longitud tomemos cinco capas consecutivas de anchuras $X,Y,Z,U,V$, con excesos respectivos $p,q,h,f,g$. Escribimos $C_0,D_0$ para los conteos inmediatamente anterior y posterior. En un extremo exterior se puede usar el conteo uno. Consideremos el cambio
$$
 (X,Y,Z,U,V)\ \longmapsto\
 (X,Y-i,Z+i+j,U-j,V).
$$
El coste se conserva y los excesos pasan a ser
$$
 (p-i,\ q+j,\ h,\ f+i,\ g-j).
$$
La suma de tres anchuras en cualquier otra posición es invariante. Hay que comprobar también los contactos que ven las dos capas modificadas de los extremos.

Supongamos que existen enteros $1\le l\le k\le r$, $1\le m\le r$, $l+C_0\le2r$, $m+D_0\le2r$, con las tres nuevas anchuras centrales en $[1,2d]$ y
$$
\begin{aligned}
 X&\le l(p-i), &Y-i&\le(2r-k)(q+j),\\
 Z+i+j&\le kh, &U-j&\le r(f+i), &V&\le m(g-j).
\end{aligned} \tag{5}
$$
Los nuevos excesos son positivos por estas mismas desigualdades. Los conteos se acotan respectivamente por $l,2r-k,k,r,m$. Cada par adyacente, incluidos los dos extremos con su vecino exterior a la ventana, tiene suma de conteos a lo sumo $2r$. Todas las nuevas demandas en esas parejas son cero. Esto conserva el contacto en las dos capas vecinas incluso si antes tenían una demanda positiva desde la ventana.

Se corta ahora entre la tercera y la cuarta posición, que son bajas. Ambos tramos son más cortos que el original. El coste de (4) en el empalme idéntico es a lo sumo cero. Se ha violado la condición 3 de la sección anterior. `Beach.trade` y `Beach.blocked` incluyen los flancos arbitrarios y permiten que falte uno o ambos. Las igualdades de la frontera se piden en las anchuras, pues los excesos y conteos interiores extremos pueden haber cambiado. La prueba reflejada se obtiene invirtiendo la lista.

## 6. Una desigualdad de transporte con un parámetro de conteo

Una **ruta** de parámetro entero $K\ge0$ se compone de saltos de coste $C$ y de lecturas de una capa. La lectura de $(L,x)$ a $(x,y)$ requiere
$$
 L+x+y=d+p,\qquad p\ge1,\qquad x\le Kp
$$
y cuesta $x-rt$. Contamos solo las lecturas para la longitud. No se exigen demandas de contacto entre las lecturas. Toda lista con contactos y conteos acotados por $K$ da una ruta, por `Beach.recorded`. Las imposibilidades que se demuestran para rutas se aplican en particular a las listas. En cambio, construir una ruta con saldo negativo en esta relajación sería insuficiente para refutar la cota de diámetro.

Para una ruta de $n$ lecturas y coste $b$ de $(L,x)$ a $(z,R)$ definimos
$$
 I(L,x)=\min(L,x,3rt-L-x),\qquad
 E=3b-(x-L)-(z-R)+(2t-2)n .
$$
La cantidad $E$ se suma al concatenar. En un salto es al menos $|z-L|+|R-x|$, como se ve separando las dos partes positivas. En una lectura es $p+t-2\ge |p-t|$. En este caso los tres argumentos del mínimo rotan de $(L,x,3rt-L-x)$ a $(x,3rt-L-x+p-t,L-p+t)$. Por tanto, $E\ge0$ y cualquier descenso del mínimo a lo largo de un prefijo está acotado por el $E$ total.

Si el entero $h$ cumple
$$
 K(h-1)+E<I(L,x), \tag{6}
$$
todas las lecturas tienen $p\ge h$. En efecto, inmediatamente antes de cada lectura la anchura interior excede $K(h-1)$. Basta usar $x\le Kp$ en esa posición.

Escribamos $m=rt$, $v=h-t$. Aparecen las tres expresiones
$$
\begin{aligned}
 F_0&=\max(0,z-L,x-R),\\
 F_1&=\max(x-m,z-m,2m+v-L-R),\\
 F_2&=\max(x+z-2m,m+v-L,m+v-R).
\end{aligned}
$$
Si $n=3j+a$ con $0\le a\le2$, entonces
$$
 b\ge F_a+jv. \tag{7}
$$
Para verlo, al anteponer una lectura a una ruta se añade $x-m$ y se cambia su entrada de $(x,y)$ a $(L,x)$. Las tres expresiones pasan a dominar respectivamente $F_1,F_2,F_0+v$, por $L+x+y\ge3m+v$. Al anteponer un salto, $C$ absorbe el cambio de cada expresión. Se parte de la ruta vacía. Es `Beach.chain`. Para $h=1$ la cota vale sin (6), por `Beach.unconditional`.

Hay además un precio de mediana
$$
 M_h(L,x)=\operatorname{med}\big(0,\ 3x-(3m+v),\ 3m+v-3L\big).
$$
Bajo la misma hipótesis (6) se cumple
$$
 M_h(L,x)-M_h(z,R)\le 3b+(t-h)n. \tag{8}
$$
Al anteponer la lectura, los tres argumentos de la mediana de salida, más $3(x-m)-v$, dominan los de entrada tras una permutación cíclica. Uno coincide con cero, otro con $3x-(3m+v)$ y el tercero queda al menos en $3m+v-3L$. Para un salto basta la variación en cada argumento. Es `Beach.railRoute`.

**Prueba de imposibilidad de acortamiento.** Sean $n,b$ la longitud y el coste de referencia, con los cuatro extremos fijados. Supongamos (6) para estos datos, $h<t$ y
$$
 3b+(t-h)n < M_h(L,x)-M_h(z,R)+(t-h). \tag{9}
$$
Toda ruta con menos de $n$ lecturas y coste a lo sumo $b$ tendría un $E$ no mayor que el de referencia. Así cumpliría (6), y (8) contradiría (9). Es `Beach.obstacle`. La ruta de referencia puede tener conteos superiores a $K$.

## 7. Una familia larga que se puede partir y no se puede acortar con conteos moderados

Fijemos $t=9$, $m\ge1$, $r\ge400m$. Aquí $m$ cuenta grupos de seis. Para $0\le i\le6m$ escribimos $i=6k+s$ y definimos $a_i$ por la fila correspondiente. La columna $u_i$ solo se exige en las posiciones interiores. La última columna es el coste $S_i$ de las posiciones de índice estrictamente menor que $i$, incluida la exterior izquierda si $i>0$.

| $s$ | $a_i$ | $u_i$ | $S_i-10k$ |
|---|---|---|---|
| 0 | $5r+9$ | 4 | $0$ |
| 1 | $11r-18k$ | 18 | $-4r+9$ |
| 2 | $11r+18k$ | 10 | $-2r+9-18k$ |
| 3 | $5r+1$ | 6 | $9$ |
| 4 | $11r-4-18k$ | 10 | $-4r+10$ |
| 5 | $11r+4+18k$ | 18 | $-2r+6-18k$ |

Las posiciones $1,\ldots,6m-1$ forman un tramo alternante. Las posiciones pares interiores tienen conteos altos. Por sustitución, los seis conteos están acotados en orden por $(128,70,113,85,113,70)r/100$. Basta comprobar $100(a_i+u_i-1)\le c_s r u_i$ con esos coeficientes. Las sumas de dos conteos consecutivos son a lo sumo $2r$. `Crest.rules`, `position`, `checks` y `alternates` demuestran estas propiedades y la fórmula del coste.

En las primeras cinco posiciones tomamos $i=j=2$ en (5), $k=r$ y $l=m_{\rm cap}=\lfloor7r/10\rfloor$, donde $m_{\rm cap}$ es la cota derecha de (5). Los excesos pasan de $(18,10,6,10,18)$ a $(16,12,6,12,16)$. Ambas posiciones exteriores de la ventana tienen conteos a lo sumo $1.28r$ y las cinco nuevas capas son bajas. Hay una separación sin coste adicional tras la tercera. La prueba funciona incluso para $m=1$.

Por otra parte, para cualquier $1\le i<j\le6m$ consideremos las posiciones $i,\ldots,j-1$ entre los cortes $(a_{i-1},a_i)$ y $(a_{j-1},a_j)$. **Si $0\le10K\le11r$, toda ruta de parámetro $K$ entre esos cortes con menos de $j-i$ lecturas cuesta estrictamente más que $S_j-S_i$.** Se admiten todos los saltos intermedios y no se pide que los extremos interiores de este subtramo sean bajos.

En efecto, escribamos $I_i=I(a_{i-1},a_i)$ y $M_i=M_5(a_{i-1},a_i)$. Las seis filas de la fórmula dan
$$
\begin{aligned}
 I_i&\ge5r-9,\\
 0&\le 3S_i+(a_i-a_{i-1})+16i+6r\le160m,\\
 35&\le 3S_i+4i+M_i+6r\le38 .
\end{aligned}
$$
Son las cuentas de `Crest.moments`. Al restar en la segunda se obtiene $E\le160m$. Por $4K+160m\le4.8r<5r-9$ vale (6). Al restar en la tercera queda
$$
 3(S_j-S_i)+4(j-i)\le M_i-M_j+3 .
$$
Esto da (9) con $t-h=4$. `Crest.family` incluye la admisibilidad, la separación y la imposibilidad para cada subtramo. Esta familia no proporciona una palabra deficitaria. Su función es distinguir la eliminación mediante tramos de menos capas y conteos moderados de la redistribución que sí puede aprovecharse antes de cortar. Las longitudes crecen con el rango.

## 8. Una obstrucción cuantitativa a los precios separables

Sea $P$ cualquier precio de (1). No se necesita (3). Escribamos
$$
 H(a,b)=P(a,b)-P(b,a),\qquad
 A(x,y)=H(1,y)-H(x,y)-H(1,x).
$$
Si $P(L,x)=F(x)-G(L)$, la expresión $A$ es idénticamente cero. La obstrucción es diferente de exigir dependencia solo de $x-L$, tratado en CII y CIII.

### Dos capas individuales y un tramo

Tomemos $x+y=d$, $x,y\ge1$, $y\le rx$. Las capas individuales de anchura uno con exteriores $x,y$, y de anchura $y$ con exteriores $x,x$, tienen excesos uno y $x$. Ambas son bajas. La primera en las dos orientaciones y la segunda dan
$$
 H(1,y)+H(1,x)\ge 2(rt-1),\qquad H(x,y)\le y-rt.
$$
Cualquier tramo de $(1,x)$ a $(x,1)$ de coste $b$ da $H(1,x)\le b$. Por tanto,
$$
 \boxed{A(x,y)\ge t+x-2-2b.} \tag{10}
$$
Es `Knoll.triangle`. Si se dispone de un tramo de $(1,x)$ a $(z,z)$ de coste $a$, se añade su reflejo y se toma $b=2a$.

En particular, desde $(1,x)$ se puede usar la terna de anchuras $x,d+q-x-z,z$ con salida $(z,z)$. Los excesos son $p=1+q-z,\ q,\ w=z+q-x$. Se exige que sean positivos. Para algún $1\le k\le r$ basta
$$
 x\le kp,\qquad d+q-x-z\le(2r-k)q,\qquad z\le kw .
$$
Los pares tienen entonces suma de conteos a lo sumo $2r$, y $a=q-t$. En los siguientes casos las comprobaciones son directas.

* Si $t=9,\ r\ge16$, tomamos $x=27,\ z=13,\ q=16,\ k=7$. Resultan $p=4,\ w=2$ y la anchura central $27r-33$ es a lo sumo $16(2r-7)$. Se obtiene **$A(27,27r-36)\ge6$**.
* Si $r=12,\ t=10$, se usan $x=27,\ z=13,\ q=18,\ k=5$. Resultan $p=6,\ w=4$ y la anchura central $328$ es a lo sumo $18\cdot19$. La capa individual de anchura $323$ tiene exceso $27$ y $323\le12\cdot27$. Se obtiene **$A(27,323)\ge3$**.
* Uniformemente, si $r\ge11,\ t\ge6$, tomamos $x=3t,\ z=\lfloor3t/2\rfloor,\ q=2t-1,\ k=6$. Se tiene $p=2t-z,\ w=z-t-1$. Las cotas laterales siguen de $2z\le3t$ y $5z\ge6t+6$. La diferencia en la cota central es $r(t-2)-10t+7+z\ge0$, por $r\ge11$ y $t+z\ge15$. Sale **$A(3t,d-3t)\ge2$**.

Son `Knoll.critical`, `twelve` y `uniform`. La notación `Knoll.twelve` designa la condición necesaria de esta sección. El criterio equivalente `Slate.twelve` entre fronteras de anchura cinco de CI es otro enunciado. La condición nueva no da por sí sola el signo en doce.

### Crecimiento lineal con el rango

Para $t=9$ y $r\ge72l+5$ con $l\ge3$, ponemos $x=1+12l$. Leemos $l$ ternas, para $0\le i<l$, de anchuras
$$
 1+12(l-i),\quad 27r-9-12l,\quad 1+12(i+1).
$$
Las exteriores inicial y final son uno. Las ternas usan excesos $2,14,2$. Los conteos laterales son a lo sumo $6l+1$. El central es a lo sumo $2r-(6l+1)$, pues
$$
 27r-9-12l\le 14(2r-6l-1)
$$
equivale a $r\ge72l+5$. Cada terna cuesta cinco y los cortes coinciden. Así, en (10) se puede usar $b=5l$ y $y=27r-10-12l$. Resulta $A(x,y)\ge8+2l$. Tomando $l=\lfloor(r-5)/72\rfloor$ se obtiene
$$
 r\ge221\quad\Longrightarrow\quad
 \exists x+y=27r-9,\qquad A(x,y)>r/36 .
$$
Es `Knoll.required`. Por ejemplo, si $P$ difiere de $F(x)-G(L)$ en a lo sumo $\varepsilon$ en todo el dominio, se tiene $|A|\le6\varepsilon$. Por consiguiente $\varepsilon>r/216$ en estos rangos. Los lemas de Lean están escritos para precios enteros. El mismo argumento de (10) y de la última estimación se aplica en papel a precios reales.

## 9. Qué falta y reproducción

La implicación desde (4) y las obligaciones restantes de la sección 4 hasta la palabra cíclica es incondicional. Falta construir un precio que cumpla todas esas obligaciones en los casos positivos. En particular, cuando (5) falla en ambas orientaciones no se ha demostrado que siempre exista otra separación. (6) es una condición suficiente para el transporte y no es automática en los recorridos largos. La presencia de una discrepancia positiva en (10) impide reducir la parte antisimétrica del precio a la diferencia de un potencial de una anchura. Se sigue necesitando un argumento para tramos con varias parejas altas y bajas y para las ternas no eliminadas. Los resultados de signo anteriores del índice siguen con su alcance anterior.

Los resultados sobre palabras y precios enteros se han formalizado con Lean 4.37.1. La extensión a precios reales en la sección 8 es un argumento escrito. En la carpeta exportada, con Python 3 y las aserciones habilitadas, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls111.py
sh reproduce111.sh
~~~

Se han recompilado desde una carpeta limpia 32 módulos, 19 de ellos nuevos. Las 91 consultas de axiomas dan 87 con `propext`, `Classical.choice` y `Quot.sound`, tres solo con `propext` y una sin axiomas. `audit111.txt` contiene las firmas principales y las consultas. La exportación recupera trece módulos previos de la rama. La nota CIII está enlazada al principio. No se repite la compilación de la clasificación.

El control de Python reutiliza los testigos de CI y su decodificador. Reconstruye contactos y empalmes para las siete palabras de CI con $t=10$. Conserva el saldo cero de doce y los seis saldos $-1$ de los rangos $10,11,13,14,15,16$. Verifica ejemplos de la sección 8 y todos los intervalos de ocho ejemplos de la sección 7, con hasta 209 capas interiores. Las comprobaciones de ejemplos no son premisas de ningún lema.
