# Erdős 612(ii) · Cirugía de ventanas y transporte por intervalos

**Ivaj · Nota LXIX.** Con asistencia de IA en investigación, programación, formalización y exposición. Se han verificado en Lean las reducciones nuevas desde la palabra cíclica. La prueba es uniforme en el rango y no usa los certificados de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 69`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 69 --export nota-69` y entre en `nota-69`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Objetivo y alcance

Fijamos $t=9$, $r\ge16$, $d=27r-9$. Sean $a_i,u_i$ enteros positivos con periodo común $n>0$ tales que
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Se cuentan las dos posiciones vecinas aun cuando coincidan módulo el periodo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Un corte marcado $(A,B)$ tiene anchuras enteras positivas y cumple
$$
 A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d .
$$
Un paso de $(A,B)$ a $(C,D)$ con centro $q$ determina las cinco anchuras $B,A,y,D,C$ y los tres excesos $p,q,w$ mediante
$$
 y=d+q-A-D,\qquad p=B+q-D,\qquad w=C+q-A.
$$
Su saldo es $m=p+q+w-27$. El modelo de ventanas de LXVI exige las parejas con $y$, el contacto completo en $y$ y los contactos de $A,D$ contando la contribución de $y$. Las contribuciones exteriores de sus otros vecinos no se exigen al cambiar una ventana. Todo paso de la palabra entre marcas a distancia tres cumple estas condiciones. En cada camino se suman los saldos $M=\sum m$ y las pérdidas $N=\sum[-m]_+$.

**Resultado principal.** Si hay una palabra con $\sum_i a_i<9rn$, existe un prefijo en el modelo auxiliar con un último cruce, que incumple el reparto de LXVI y tiene simultáneamente las siguientes propiedades.

1. Todos los centros, incluido el del cruce, están entre 7 y 117. El prefijo antes del cruce está en el semiplano estricto $A>B$ y no visita dos veces el mismo corte.
2. En **cada subintervalo**, cualquier camino entre los mismos extremos en $A\ge B$ cuesta al menos lo que cuesta el subintervalo. Esta propiedad incluye caminos de cualquier longitud, incluso con centros mayores que 117. Implica las disyunciones (6) para todas las mezclas, también las que pasan por centros menores que 14.
3. En cada tramo de centros de al menos 14, sin restricción de saldos, los pasos se pueden permutar en a lo sumo 220694 bloques de ternas constantes, conservando el saldo, las pérdidas, los extremos y la admisibilidad de las ventanas. La cota es independiente de $r$. Es una cota estructural y no se propone como un número práctico de casos que recorrer.

El enunciado conjunto es `Cove.witness`, con las consecuencias de `Jetty.Core` en `Jetty.bills`, `Jetty.bestPart` y `Jetty.high`. Estos resultados no prueban que el reparto alcance a pagar el cruce.

## 2. División de un centro grande en dos

De LXVII, para $q\ge14$ y dos cortes marcados de anchuras positivas, la ventana es admisible si y solo si se cumplen
$$
 F_q(A,D;p),\qquad F_q(D,A;w),\qquad
 F_q(X,Z;c)\iff c\ge1,\quad(q-c)\lceil X/c\rceil\le (2q-27)r+9-q+Z .
$$

Primero damos una condición suficiente. Si $u\ge63$, $2X\le27r-10$, $X,Z\ge1$, $c\ge4$ y
$$
 c\le7\quad\Longrightarrow\quad X\le(2c-2)r-7, \tag{1}
$$
entonces $F_u(X,Z;c)$. Basta probarlo para $c$ sustituido por $\min(c,8)$, puesto que la prueba de techo se facilita al aumentar el exceso. Para $c=8$ la cota sobre $2X$ ya da $X\le14r-7$. Para $4\le c\le8$,
$$
 (63-c)(X+c-1)\le c(99r-53),\qquad X+c-1\le c(2r-1).
$$
La primera desigualdad sale sustituyendo $X\le(2c-2)r-7$ para $c\le7$ y $2X\le27r-10$ para $c=8$. La segunda permite aumentar 63 hasta $u$. Con $Z\ge1$ se obtiene el resultado por $c\lceil X/c\rceil\le X+c-1$. Véase `Jetty.loadAt`.

En la ventana original $y>q$ porque $2A,2D\le27r-10$. Por las parejas,
$$
 A\le(2r-1)p-1,\qquad D\le(2r-1)w-1. \tag{2}
$$
Consideremos el primer lado, con anchura original $A$ y exceso $p$. Si la nueva anchura $X$ es a lo sumo $A$, basta $2c\ge p+8$ para (1). Si $4X\le2A+27r-10$, basta $2c\ge p+9$. Las dos afirmaciones se deducen de (2) sustituyendo $p\le2c-8$ o $p\le2c-9$ y usando $c\le7$. En ambos casos $c\ge8$ basta por sí mismo. Lo mismo vale para el lado $D,w$.

**Lema de cirugía.** Para $q\ge118$ se puede intercalar un corte marcado $(P,T)$ y poner centros $u,v$ tales que
$$
 63\le u,v<q,\qquad u+v=q+9 .\tag{3}
$$
Las dos ventanas son admisibles. Si $A\ge B$ y $C\ge D$, también $P\ge T$. No hace falta esa orientación para la admisibilidad.

Se parte de $P=\lfloor(A+C)/2\rfloor$, $T=\lfloor(B+D)/2\rfloor$. Los excesos laterales nuevos son
$$
 p_1=B+u-T,\quad p_2=T+v-D,\qquad
 w_1=P+u-A,\quad w_2=C+v-P .
$$
Suman $p+9$ y $w+9$ en sus lados respectivos. Elegimos los centros como sigue.

* Si $A<C$, se toma $u=\lfloor(p+9)/2\rfloor+T-B$. Así $p_2$ es la mitad redondeada hacia arriba y $w_1,w_2\ge8$ por $w>q$.
* Si $A\ge C$ y $D<B$, se toma $v=\lfloor(w+9)/2\rfloor+P-C$. El exceso $w_1$ es la mitad redondeada hacia arriba y $p_1,p_2\ge8$.
* Si $A\ge C$ y $D\ge B$, se toma $u=\lfloor(q+9)/2\rfloor$. Para $q$ par y $A+C$ impar se introduce una corrección. Si $B+D$ es par, se aumenta $u$ en uno. Si $B+D$ es impar, se aumenta $P$ en uno.

El otro centro queda determinado por (3). En el último caso, $2p_i\ge p+8$ y $2w_i\ge w+8$ para ambos pasos. Cuando se redondea $P$ hacia arriba, $T$ se redondea hacia abajo, con dos semienteros estrictos. Las tres desigualdades de marca se conservan. En particular $2P+T$ supera en medio a la media de $2A+B$ y $2C+D$, que es semientera estricta y no supera $d$. La primera condición de (1) se aplica al lado cuya anchura no aumenta y la segunda estimación tras (2) al que puede aumentar. Las cuentas de paridad, marca y orden están en `Jetty.divide` y las verificaciones de ventana en `Jetty.cut`.

Por la identidad
$$
 m=3(q-9)+(C-D)-(A-B)
$$
se conserva el saldo al concatenar. Las dos ventanas nuevas tienen saldo positivo, así que también se conserva $N$. El procedimiento termina por descenso estricto del centro en las dos ramas, dando centros a lo sumo 117. Se aplica a caminos completos y también a caminos restringidos a $A\ge B$, por `Jetty.shorten` y `Jetty.compress`.

**Control del redondeo.** Con $r=1000$, de $(799,12889)$ a $(688,13000)$ y $q=118$ se obtiene $(P,T)=(744,12944)$ y $(u,v)=(63,64)$. Los saldos 52 y 53 suman el saldo original 105. Bajar $P$ a 743 con los demás parámetros idénticos hace fallar el contacto derecho del primer paso. Es un ejemplo de la necesidad de atender a la paridad en esta operación.

## 3. El cruce y la elección global

Sea $j(A,B)$ el precio entero de LXIV, obtenido de la reserva de LXI. Escribamos $d_0=x-L$, $e=z-R$ para un paso de cruce $(x,L)\to(R,z)$, con $d_0,e\ge0$, $d_0+e>0$. El reparto pide para el prefijo de saldo $M$, que empieza en $U$ y termina en $(x,L)$,
$$
 2M-j(U)\ge\sigma(d_0,e,m),\qquad
 \sigma(d_0,e,m)=\min(d_0,\max(-m,-2m-e)). \tag{4}
$$
El saldo $m$ del cruce no se incluye en $M$. En LXVI se usaban todos los centros para el cruce. Aquí se puede exigir (4) solo para cruces con centro menor que 118.

Para justificarlo se divide primero el camino entero de la excursión, antes de elegir el primer cruce. Los dos precios de los extremos, $M$ y $N$ del camino entero se conservan. Un recorrido en un solo semiplano se trata por el resultado de LXVI, con $N>0$ en el caso pendiente. Si hay cruce se aplica la regla en el primer descenso y en el camino reflejado. El reparto de los dos lados de un mismo cruce suma $-2m$. Si quedan más cruces se usa $2m-\Delta(A-B)\ge4$ en los pasos intermedios, tal como en LXVI. La prueba formal de `Jetty.mixed` conserva la restricción del centro al reflejar y partir el camino. `Jetty.balance` y `Jetty.nine` verifican el paso al periodo. No se presupone que una partición de un solo cruce conserve su reparto individual.

En caso de fallo de (4) para algún prefijo y cruce restringido, elegimos el prefijo que minimice
$$
 \mathcal L=2M+(A_0-B_0)-(A_s-B_s).
$$
Es una cantidad entera aditiva y al menos $4s$ para $s$ pasos. La minimización admite cualquier centro en el prefijo. Dividirlo según (3) conserva el mínimo. Después se aplica el mínimo simultáneo de LXVII con los centros fijados y los cortes adyacentes a centros bajos congelados. Se conservan el cruce y el mínimo de $\mathcal L$.

El prefijo resulta de longitud positiva y satisface las desigualdades (6) de LXVII. Para ver por qué se mantiene la estricta desigualdad $A_i>B_i$, la primera llegada a igualdad permitiría usar el paso anterior como cruce de centro menor que 118. El prefijo acortado incumpliría (4) con $\mathcal L$ estrictamente menor. Análogamente ningún sufijo propio puede volver a incumplir (4). Para cada $i$ se tiene
$$
 2M_i-j(A_0,B_0)+4(s-i)< A_i-B_i,\qquad
 2M_i+j(A_i,B_i)< j(A_0,B_0)\quad (i>0).
$$
Además $8s<27r+2$. Véanse `Jetty.strict`, `Jetty.suffix` y `Jetty.bills`.

La ventaja de minimizar $\mathcal L$ es que se puede cambiar cualquier intervalo por uno más largo. Si bajara el saldo del intervalo manteniendo los extremos, persistiría el fallo del mismo cruce y bajaría $\mathcal L$. Por tanto ningún intervalo admite tal cambio. No se repiten cortes, pues un retorno no vacío tiene saldo positivo y se podría suprimir. Esto se demuestra en `Jetty.bestPart` y `Jetty.loopless`.

## 4. Desigualdad conjunta de los tres excesos

En un intervalo del prefijo, de $(A,B)$ a $(C,D)$, escribimos
$$
 E=\sum(q-9),\quad P_0=\sum(p-9)=E+B-D,\quad
 W_0=\sum(w-9)=E+C-A.
$$
El saldo es $E+P_0+W_0$. Esas identidades salen de las diferencias de anchuras y se reflejan en `Jetty.showCosts`. Para todos los enteros $h,k,l\ge0$ con $h+k+l\ge1$ y
$$
 5h+6k+54l<E \tag{5}
$$
se tiene la disyunción
$$
 \boxed{W_0\le-2h-2k-4l\quad\text{o}\quad P_0\le5h+4k-l.} \tag{6}
$$
Por ejemplo $\min(E,P_0,W_0)\le5$. Si $E\ge55$ y $a=\lfloor(E-1)/54\rfloor$, entonces $W_0\le-4a$ o bien $P_0\le-a$. Las cotas valen para todos los intervalos a la vez, con independencia de los signos de sus pasos.

Para probarlo, sean $X,Y$ capacidades en $A-C$ y $D-B$. Un paso con $q=9+H$ sirve para dos marcas cualesquiera en el semiplano positivo con esos desplazamientos a lo sumo $X,Y$ de una de las familias
$$
 \begin{array}{c|cc}
     &X&Y\\\hline
 H\ge5&H+2&H-5\\
 H\ge6&H+2&H-4\\
 H\ge54&H+4&H+1 .
 \end{array}
$$
En las primeras dos familias basta $w\ge7$. Si $D\le A$ se usa $D\le7r$ y `Shore.seven`. Si $D>A$, entonces $w\ge q$. Para el exceso izquierdo bastan $p\ge14$ con $q\ge14$, o $p\ge13$ con $q\ge15$, por `Shore.base` y `Shore.thirteen`. En la tercera familia $p\ge8,w\ge5$ son suficientes por (1) y $2D\le14r-9$.

Las capacidades se suman exactamente como garantías. Para enlazar $(X,Y)$ con $(X',Y')$, todas no negativas con $X\ge Y$, tomamos
$$
 T=\max(1,D-Y'),\qquad P=\max(T,A-X).
$$
Se cumplen $A-P\le X$, $T-B\le Y$, $P-C\le X'$, $D-T\le Y'$. Si $P=T$, la marca se sigue del extremo final. En el caso $P=A-X$, las cantidades $P+T$ y $2P+T$ no exceden $A+B$ y $2A+B$ respectivamente por $X\ge Y$. El orden $P\ge T$ completa el argumento.

Usando $h,k,l$ pasos de las tres familias se puede fijar la suma de sus $H$ a cualquier entero $H_0\ge5h+6k+54l$. Se obtienen capacidades totales $H_0+2h+2k+4l$ y $H_0-5h-4k+l$. Si faltasen ambas alternativas de (6), se podrían cubrir los desplazamientos con $H_0=E-1$. El nuevo saldo sería $3H_0+(C-D)-(A-B)$, tres unidades menor que el actual. Esto contradice la minimalidad. Véanse `Jetty.append`, `Jetty.budgets`, `Jetty.trade` y `Jetty.payoffs`.

## 5. Tramos con todos los centros de al menos 14

La nota LXVIII pedía además $m\le1$. Ahora se dejan intactos el primer y el último paso de cada tramo. En los pasos interiores, la minimización simultánea da
$$
 14\le q\le117,\qquad 1\le w\le7,\qquad w\le p\le q.
$$
Así, $A$ no aumenta, $B$ no baja y $A+B$ no aumenta. En la construcción del nivel de LXVIII se cuentan esta vez las pruebas izquierdas verdaderas para $1\le p\le13$ y las derechas falsas para $1\le w\le7$, siempre con $14\le q\le117$. Para $p\ge14$ la izquierda es automática. Se añade el indicador $[B_{\ell+1}\ge2]$ del corte de salida del paso $\ell$.

Los $104(13+7)+1=2081$ indicadores son no decrecientes. En cada pieza constante, dejando fijos sus dos pasos extremos, se puede permutar todo el interior como en el rectángulo de LXVIII. Si las segundas coordenadas de salida son al menos dos, cada paso interior de la pieza tiene también segunda coordenada inicial al menos dos. Se aplica la unicidad de la terna por centro de LXVIII. Si todas las segundas coordenadas de salida valen uno, en el interior $p=q$ y la minimalidad de la primera coordenada sigue dando unicidad de $w$. El indicador añadido evita aplicar la primera argumentación en la barrera de anchura uno.

Ordenando el interior de cada pieza por $q$ se obtienen a lo sumo 104 bloques más los dos extremos. La cota global del tramo es $2082\cdot106+2=220694$. El empalme está en `Cove.allHigh`. La permutación es en el modelo de ventanas, sin afirmar que produzca una nueva palabra con todos los contactos exteriores o que vuelva a ser el mínimo simultáneo. Cada tramo puede tratarse por separado conservando los extremos, de modo que no se reutiliza el saldo de ningún paso.

## 6. Reproducción y cuestión pendiente

Se incluyen 24 módulos nuevos y 130 dependencias. De 87 consultas de axiomas, cinco no requieren ninguno, una da solo `propext` y las 81 restantes dan `propext`, `Classical.choice` y `Quot.sound`. Los controles en Python revisan los ejemplos de redondeo y las rutas alternativas, junto con los controles previos. Las demostraciones nuevas son independientes de esos ejemplos. Con Lean 4.37.1 y Python 3 con aserciones activas, en la carpeta extraída, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce76.sh
```

El problema que queda es demostrar (4) para todos los prefijos necesarios o encontrar otro reparto suficiente. La cota de centros es uniforme. Los excesos laterales en los cambios de régimen no tienen aquí una cota uniforme, y el número de tramos partidos por centros bajos tampoco. La minimalidad da alternativas para acotar $E$ por arriba en un intervalo. Pagar (4) requiere una cota inferior del saldo neto. Esta nota no deduce esa cota, no reemplaza la parte geométrica asistida de XLIII y no completa la clasificación de los demás multiplicadores.
