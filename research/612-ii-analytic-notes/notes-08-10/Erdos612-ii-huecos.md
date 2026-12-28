# Erdős 612(ii) · Reparto entre tramos marcados y huecos físicos

**Ivaj · Décima nota analítica · Borrador para revisión.** Investigación, redacción y comprobaciones asistidas por IA. Se usan los trabajos previos de Ivaj sobre palabras escalares, la [rama analítica hasta la quinta nota](https://github.com/Ivaj1/erdos-612-even-case/tree/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes) y las notas posteriores. En el paquete van las notas octava y novena, las definiciones de trabajo y las pruebas necesarias para reproducir los resultados de aquí.

## Resultados y alcance

Para $t=9,\ r\ge16$ pasamos del recorrido de tres en tres de la novena nota a una partición de toda la palabra en el orden físico. El saldo de cada parte será su suma de excesos menos nueve veces su longitud. Se demuestra lo siguiente.

* Todo tramo de pasos marcados pierde a lo sumo $7(r-1)/4$, independientemente de sus extremos, longitud y cambios de patrón. Cada hueco entre tramos pierde a lo sumo ocho. Se puede mejorar este último entero por congruencia módulo tres y por las reservas en los cortes.
* Si un hueco tiene $3k+1$ capas y sus $k+1$ separadores, definidos en la sección 4, tienen anchura a lo sumo $H\le2r$, su saldo $G$ satisface
$$
\boxed{G\ge \max\{k-8,\ 12k-[H-r]_+-40\}.}
$$
Para $H\le r$ se tiene además $2G\ge27k-86$. Por tanto, si todos los huecos tienen ese formato, basta para la media pedida que cada uno cumpla
$$
48k\ge7r+153+4[H-r]_+,\quad\text{o bien}\quad
H\le r,\quad 54k\ge7r+165 .
$$
No hay restricción adicional en las ternas de los tramos marcados. Es una clase suficiente, demostrada en `Spacing.generous`.
* El lema local para el par entre dos separadores se extiende a **todo $t$ impar desde cinco, con $r\ge2t-2$**. El teorema cíclico con la transferencia racional usa nueve.
* Se da una regla de reparto entre bloques para mezclar estas cotas con precios dependientes de los cortes, divisibilidad, sumas de excedentes en los flancos y reservas efectivas. El teorema `Spacing.funded` incluye la extracción y el cierre periódico desde los contactos.
* Una palabra **admisible** de 1388 capas en rango 200 tiene saldos consecutivos $-35,-6,-35,4765$. Hay dos tramos marcados máximos y dos huecos de siete capas. El hueco de saldo $-6$ y ambos vecinos pierden simultáneamente. Se necesita crédito de más lejos. El reparto probado da una cota inferior positiva en esta palabra usando solo datos parciales de los tramos y los huecos.

**El resultado general continúa abierto en esta vía.** No se demuestra aquí que para toda palabra exista un reparto suficiente, ni que todos los huecos tengan el formato de la segunda viñeta. Tampoco se explican aún todos los otros multiplicadores o las excepciones de diez. La [clasificación de referencia](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md) emplea otras verificaciones.

## 1. Unidades y partición

Se cita la equivalencia de [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean), en el mismo sentido que en la novena nota. Para $d=t(3r-1)$ el enunciado eventual es la cota de diámetro $|V|/(rt)+C$ en grafos finitos simples conexos sin $K_{2r+1}$ de grado mínimo igual a $d$. Se reduce a excluir palabras cíclicas de anchuras enteras positivas $a_i$ de media estrictamente inferior a $rt$ con los contactos
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad c_i=\lceil a_i/u_i\rceil\le2r,
$$
$$
 a_i+[a_{i-1}-(2r-c_i)u_{i-1}]_+
       +[a_{i+1}-(2r-c_i)u_{i+1}]_+\le c_i u_i.
$$
Se usa $[x]_+=\max(x,0)$. Entre anchuras vecinas $x,y$ con excesos $p,q$ se deduce $qx+py\le2rpq$. En los ejemplos es suficiente comprobar $c_i+c_{i+1}\le2r$ en cada pareja. La conversión de grafos queda citada por separado.

Salvo en la sección 3, $t=9,\ r\ge16,\ N=r-1,\ K=3r-1$. En el corte de índice $i$ ponemos $(A,B)=(a_{i+1},a_i)$, $D_i=A-B$. Está marcado si
$$
 A+B+9<14r,\qquad A+B+\max(A,B)<d.
$$
A distancia uno o dos de una marca no hay otra. Las marcas separadas sucesivamente por tres posiciones forman un tramo. Se permite un tramo de una sola marca, de longitud física cero. Desde la última marca hasta la primera del tramo siguiente hay un hueco de longitud al menos cuatro. Consideramos la palabra extendida periódicamente.

De un corte $i$ a $i+s$ se cargan las capas $i+1,\ldots,i+s$. Sean
$$
 J(i,s)=\sum_{j=1}^s(u_{i+j}-9),\qquad \delta=D_{i+s}-D_i .
$$
Por telescopado,
$$
 J(i,s)=\delta+3\sum_{j=1}^s(a_{i+j}-9r).\tag{1}
$$
En una vuelta, $J$ vale el triple del superávit total de anchuras. La convención de extremos de (1) evita duplicar un separador.

## 2. Cuánto puede perder un tramo marcado

Para $f(X)=-X-475N^2/(15N+4X+8)+4[X-8N]_+$, un camino marcado de $k$ pasos desde $(A,B)$ hasta $(U,V)$ cumple
$$
 16J(i,3k)+f(A)-f(B)+f(V)-f(U)\ge0. \tag{2}
$$
Es exactamente la transferencia de la novena nota tras cancelar los términos lineales en $D$. Sean $p,q,w$ los excesos de cada terna, $m=p+q+w-27$. Si hay un $m<0$, el subtramo desde el primer paso de ese tipo hasta el último, ambos incluidos, tiene cortes extremos en la región
$$
 \max(X,Y)\le8r-14,\qquad X+Y\le10r-20 .
$$
Allí $f(X)-f(Y)\le14N$. En (2) se pierden a lo sumo $28N/16$. Los pasos exteriores restantes satisfacen $m\ge0$ y se pueden retener sus aportaciones. Si no había $m<0$, la suma ya es no negativa. Esto prueba
$$
 \boxed{4J(i,3k)\ge -7N.}\tag{3}
$$
`Cores.lean` verifica el cambio de unidades, la existencia de los extremos y la suma. Se puede aplicar (2) a cualquier subtramo y redondear su saldo hacia arriba en la clase $\delta$ módulo tres.

## 3. El lema de los separadores para multiplicadores impares

Sean $t\ge5$ impar, $2h+1=3t$, $r\ge2t-2$. Para esta sección solamente escribimos $d=(2h+1)r-t$. En cuatro anchuras $L,x,y,z$ de excesos $v,p,q,w$ se suponen
$$
 L+x+y=d+p,\quad x+y+z=d+q,\quad L,z\le2r
$$
y las tres desigualdades de pares. Suponemos que en $(L,x)$ y $(y,z)$ la marca correspondiente a este multiplicador está ausente. Es decir, en cada pareja $(A,B)$ se cumple
$$
 A+B\ge(h+1)r-t\quad\text{o}\quad A+B+\max(A,B)\ge d .
$$
Entonces
$$
\boxed{\ p+q\ge 3t-1,\quad p+q+\min(v,w)\ge3t+1,\quad
        L,z\le r\ \Longrightarrow\ p+q\ge3t.\ }\tag{4}
$$
En concreto no se necesita imponer una marca ni una ausencia de marca en $(x,y)$.

**Prueba.** Reflejamos para que $p\ge q$. La ausencia de marca da $y\ge(h-1)r-t$, y si $z\le r$, incluso $y\ge hr-t$. Si $z>r$, da $y+z\ge(h+1)r-t$. Se usan también las versiones reflejadas.

De $2rpq\ge q(x+y)+(p-q)y$ sigue
$$
 r((h-1)p+hq-2pq)+q^2-tp\le0 . \tag{5}
$$
Supongamos $p+q\le2h-1$. Si $2q\le h-1$, el primer sumando de (5) es al menos $rhq$. Para $q\ge2$, ya $rhq>tp$ por $p\le2h-3$ y $r\ge2t-2$. Para $q=1$ se conserva además $rp(h-3)$, mayor que $tp$. Si $2q>h-1$, la expresión es decreciente en $p$. La evaluamos en $p=2h-1-q$. Con $j=h-1-q\ge0$ resulta
$$
 h(h-t-2)+1+j\big((2j+1)r+j-2h+2-t\big)>0.
$$
Se contradice (5) en ambos casos.

Solo hay que examinar $p+q=2h$. Si $z\le r$, se puede sustituir $h-1$ por $h$ en (5). Ahora $j=h-q\ge0$ da
$$
 h(h-t)+(2r+1)j^2-(2h+t)j>0
$$
porque $2r+1\ge4t-3$, $j^2\ge j$ y $h(h-t)\ge2h>2j$. Luego $z>r$. Si $w=1$, entonces
$$
 (h+1)r-t-z\le y\le q(2r-z)\le h(2r-z).
$$
Esto exige $(h-1)(z-r)\le t$, imposible por integridad.

Falta excluir $v=1$. Se tiene $L=z+p-q\ge z>r$. Si $p=q$ se usa el argumento anterior reflejado. Si $p>q$, combinamos $x+pL\le2rp$ con $x+L\ge(h+1)r-t$, para obtener $pL\le2rp-(h-1)r+t$. Usando $y+z\ge(h+1)r-t$ en el par central y $L+q=z+p$ se deduce
$$
 r((h-1)p+hq-2pq+h-1)+pq-tp+(p-q)^2-t\le0 .
$$
Para $j=p-h\ge1$ su primer coeficiente es $(j-1)(2j+1)$ y el resto es $h(h-t)-t+3j^2-tj$. Este último es positivo, pues al completar el cuadrado queda al menos $(8t^2-24t+3)/12$. Queda probado (4). Véanse `OddMargin` y `OddTile`. Los módulos `Panel` y `Divider` dan también una prueba directa para los parámetros de nueve.

## 4. Suma interior de los huecos

Escribimos un hueco de longitud $3k+1$ en el orden
$$
 S_0,x_0,y_0,S_1,\ldots,x_{k-1},y_{k-1},S_k.
$$
Son $S_j$ los separadores. Sean $w_j$ sus excesos y $p_j,q_j$ los de $x_j,y_j$. Si $S_j\le H\le2r$, se aplica (4) a cada pareja entre separadores. Así $w_j+p_j+q_j\ge28$, y queda $w_k\ge1$ sin usar. En consecuencia $G=J(i,3k+1)\ge k-8$. Basta que estén sin marca los cortes entre cada separador y sus vecinos dentro del hueco.

Hay una mejora por telescopado. Escribamos $T_j=x_j-y_{j-1}$, usando también las capas vecinas al hueco para los índices extremos. Las sumas de ternas dan
$$
 p_j+q_j=T_j-T_{j+1}+w_j+w_{j+1}.
$$
Para $0<j<k$ las dos ausencias de marca implican
$$
 |T_j|\le w_j+e,\qquad e=9+[H-r]_+ .
$$
En efecto, $T_j=d+w_j-2y_{j-1}-S_j$ y la falta de marca obliga a $2y_{j-1}+S_j\ge d-e$. El otro sentido se obtiene intercambiando los dos vecinos.

Sea $b=27$ si $H\le r$ y $b=26$ en otro caso. Para $k\ge2$ consideramos el subhueco de $S_1$ a $S_{k-1}$ incluidos, de saldo $G'$. La identidad anterior y $p_j+q_j\ge b$ dan
$$
 2G'\ge (3b-54)(k-2)-18-T_1+T_{k-1}+w_1+w_{k-1}
 \ge(3b-54)(k-2)-18-2e.
$$
Las dos ternas que se han dejado fuera aportan **al menos una unidad cada una**, por (4) con el mínimo de los excesos vecinos. Esto da $G\ge12k-[H-r]_+-40$ cuando $b=26$ y $2G\ge27k-86$ cuando $b=27$. En el segundo caso también se cumple $G\ge12k-40$, usando $b=26$ en la cuenta. Para $k<2$ basta $G\ge k-8$. Las pruebas `Channel`, `Current` y `Aggregate` admiten también $k=0$ en la desigualdad para una lista de un solo separador.

## 5. Huecos de cualquier longitud y congruencia

La reserva de la novena nota es
$$
 R(A,B)=\max\!\left\{r[\min(28r-48-2A-2B,27r-39-A-B-\max(A,B))]_+,
                    11r-12B\right\}.
$$
En un hueco de longitud $s=m+4$ que comienza en $(A,B)$ y termina en $(U,V)$, ponemos $\mathcal R=R(B,A)+R(U,V)$ y $G=J(i,s)$. Valen simultáneamente
$$
 \boxed{\quad\mathcal R\le4(KG+\delta),\qquad G\equiv\delta\pmod3,\qquad G\ge-8.\quad}\tag{6}
$$

Para justificar el reparto usaremos las medias aristas de la sección 4 de la novena nota. Si la anchura propia es $x$, su exceso $p$ y la anchura vecina $y$, su valor es $pg^2+(2x+2y-d)g/r$ con $g=1-x/(rp)$. Se fija $\alpha=(1+1/r)/(6r)$. Llamemos $e_j$ al valor completo de la arista entre $a_{i+j}$ y $a_{i+j+1}$, para $1\le j\le s-1$. Estas aristas son no negativas por las ausencias de marca y las desigualdades de pares.

En el extremo izquierdo se carga la media arista de $a_{i+1}$ hacia fuera, $e_1$ y $e_2/2$. Es el pago de salida de la novena nota. En el derecho se cobra el pago reflejado, con $e_{s-1}$ y $e_{s-2}/2$. El valor de todas las medias aristas propias del hueco es exactamente
$$
 4\alpha(KG+\delta)=\text{salida}+\text{entrada}
             +\frac12\sum_{j=2}^{m+1}(e_j+e_{j+1}).\tag{7}
$$
La suma es vacía si $s=4$. En ese caso ambas mitades de $e_2$ ya están cobradas. El lado izquierdo se obtiene de $3(ru_j-a_j)=K(u_j-9)+D_j-D_{j-1}$. Cada uno de los pagos de los extremos alcanza su correspondiente reserva multiplicada por $\alpha$. Esta identidad local entre cortes reales también permite usar directamente pagos efectivos. Los lemas `exactGap`, `intact` y `fallback` prueban la igualdad y la cota.

La congruencia se deduce de (1). Además $2\delta\le2(27r-13)$ por las marcas y la positividad de las anchuras, de modo que $\delta<9K$. Esto excluye $G\le-9$. Para cualquier entero $b$ tenemos la regla de redondeo
$$
 b\equiv\delta\pmod3,\qquad
 4(K(b-3)+\delta)<\mathcal R \quad\Longrightarrow\quad G\ge b .
$$
La desigualdad estricta importa. Solo se toma el máximo de las cotas disponibles para **un mismo** hueco. No se suman dos cotas por el mismo recurso.

## 6. Compensación entre bloques

Un bloque empieza en la primera marca de un tramo máximo. Comprende ese tramo y el hueco siguiente, acaba en la primera marca del tramo siguiente y excluye la capa que sigue a ese último corte. Un tramo de $k$ pasos seguido de un hueco de $m+4$ capas ocupa $s=3k+m+4$ capas.

El criterio de `Segmented.funded`, en el espacio de nombres `E612.Spacing`, trabaja con saldos multiplicados por cuatro. Sea $F$ una función entera periódica del índice de corte. Para cada bloque de longitud a lo sumo el periodo, elíjanse enteros $b,e$ con estas propiedades.

1. Se garantiza $4J_{\rm tramo}\ge b$ descomponiendo el tramo en partes contiguas. Se permiten (2) con o sin redondeo, (3), cero en una parte con todos los $m_j\ge0$ y cuatro veces la longitud en pasos en una parte con todos los $m_j\ge1$.
2. Se garantiza $4G\ge e$ por (6) y su redondeo o por la sección 4.
3. Si el bloque empieza en $i$, se cumple $F(i+s)-F(i)\le b+e$.

Entonces $\sum a_i\ge9rn$. En efecto, al sumar una vuelta las diferencias de $F$ desaparecen. Lean prueba la extracción por contradicción sin exigir una lista de marcas como hipótesis. Si la palabra fuese deficitaria, la novena nota daría una marca con el corte anterior a distancia tres sin marca. Se rota el periodo a esa posición. `Runs.front` toma el primer bloque completo. Si no tiene saldo insuficiente se recurre sobre el resto de longitud estrictamente menor. El inicio de cada bloque obtenido tiene el corte tres posiciones antes sin marca. La última marca tras la vuelta también lo tiene, de modo que el último hueco queda entero. En `findBlock` se obtiene un bloque que incumple la desigualdad con su saldo real, imposible por las tres condiciones. El argumento también cubre los casos degenerados sin tal marca inicial por la extracción previa. En Lean se usa `fresh` para imponer la maximalidad por el extremo inicial.

Dada una lista cíclica de bloques con cotas $b_j,e_j$ de suma total no negativa, se puede tomar $F$ en sus inicios igual a las sumas parciales de $b_j+e_j$ y reiniciar en cero al cerrar la vuelta. Los demás valores pueden fijarse en cero. Esta construcción explica la posibilidad de trasladar excedente a través de varios bloques. El problema pendiente es garantizar suficientes cotas simultáneas.

Por ejemplo, tomando $F=0$ y (3) se obtiene la clase suficiente del inicio. La demostración formal usa `generous`. Como formulación necesaria, en una palabra deficitaria hay un bloque con
$$
 J_{\rm tramo}\le7,\qquad 4G<7(r-1).
$$
Si su hueco es de la sección 4, entonces $48k\le7r+152+4[H-r]_+$ donde **aquí $k$ cuenta las parejas del hueco**. Si $H\le r$, además $54k\le7r+164$. Para las demás longitudes se conserva (6).

## 7. Por qué no basta cobrar al vecino inmediato

Usamos la palabra de 982 capas y rango 200 de la novena nota, con índices $0,\ldots,981$. Denotémosla por $a$. Formamos en orden
$$
 (3838,2696,1,2696,3838),\qquad
 (a_{291},\ldots,a_{981}),\qquad (a_0,\ldots,a_{691}).
$$
La palabra resultante tiene 1388 capas. Todas las sumas de conteos vecinos son a lo sumo 400, y su masa es $1388\cdot1800+1563$. Las marcas son exactamente $5,8,\ldots,692$ y $699,702,\ldots,1386$. La tabla siguiente muestra los dos tramos y sus enlaces.

| Cortes | Capas | Saldo en excesos |
|---|---:|---:|
| $5$ a $692$ | 687 | $-35$ |
| $692$ a $699$ | 7 | $-6$ |
| $699$ a $1386$ | 687 | $-35$ |
| $1386$ a $1393$ | 7 | $4765$ |

El primer hueco usa los excesos $(1,14,13,1,13,14,1)$, y el segundo $(1,1268,1144,2,1144,1268,1)$. Ambos tienen sus tres separadores de anchura a lo sumo $r$. El bloque izquierdo es negativo, y el saldo del hueco barato con ambos tramos adyacentes también lo es. Esto refuta tanto exigir el pago de cada bloque con $F=0$ como exigir que ese hueco se pague con la semisuma de los dos vecinos.

**Pago sin usar los saldos completos.** Cada tramo tiene 133 pasos entre los cortes $(1429,125)$ y $(125,1429)$, más un flanco exterior de 96 pasos. Por
$$
 2(f(1429)-f(125))<16\cdot245
$$
el saldo central es al menos $-244$, por integridad y (2). El flanco tiene 80 pasos de suma al menos 28 y los restantes de suma al menos 27. Se garantiza $J_{\rm tramo}\ge-164$. Para el primer hueco basta $G\ge-8$. En el segundo $\delta=2608$ y
$$
 2R(1429,125)>4(599\cdot391+2608)
$$
dan $G\ge392$ incluso sin redondear módulo tres. Para la regla formal de redondeo se puede tomar $b=394$, ya que $394\equiv2608\bmod 3$. Se puede usar la cota inferior 392. En conjunto el saldo queda acotado inferiormente por $2(-164)-8+392=56$. En las unidades del criterio sirven $F(5)=688$ y $F(699)=0$.

Este último pago vale para cualquier sucesión con los mismos datos de los extremos, cotas de flancos y reservas que se han usado. Los cuatro certificados de recorrido de `Twins` verifican por reducción del núcleo las listas de excesos, las anchuras en los empalmes, la condición suficiente de contactos, las posiciones de marca y los saldos indicados. `controls11.py` reconstruye además las 1388 capas independientemente y comprueba las hipótesis numéricas del reparto. La interpretación de estos comprobadores finitos y su aplicación concreta al criterio se explican aquí en papel.

## 8. Dos controles en rango 16

### El camino de 22 pasos de la novena nota

Su coste en la escala de salida y entrada era $-1092$ frente a reservas de 288 y 256. Esas reservas eran demasiado bajas para este ejemplo. Para **cualquier** ventana de entrada real con corte final $(R,3)$ y $R=186$ o $187$, se tiene
$$
 \mathrm{entrada}\ge553\alpha.
$$
Por reflexión, ocurre lo mismo con la salida. Por tanto, el coste de ese camino queda cubierto con un margen de al menos 14 en la escala dividida por $\alpha$, aun antes de considerar que siete ventanas fallan en contactos.

Para la prueba, escribimos la entrada como $(L,x,y,3,R)$, con excesos $(p,q,w)$ en $(x,y,3)$. De la geometría y las dos marcas, ausente al inicio y presente al final, salen $q\ge8$ y $p\ge26$ o bien $p+q\ge48,\ q\ge23$. Usamos
$$
 X=x/16,\quad Y=y/16,\quad g=1-X/p,\quad h=Y/q-1,\quad v=Y-423/32 .
$$
Se tiene $h\le g\le1$, $X+v\ge9$, $16X\le186+q$, $232+w\le16Y\le234+w$. El pago efectivo es
$$
 E=\frac{pg^2}{2}+(X+v)(g-h)+\frac32 qh^2-2(v+3/16)h+\frac{17}8(w-3/16).
$$
Con $T=2(v+3/16)-(w-1)/8$ resulta $0\le T\le53/16$. Sustituyendo el último par de sumandos por su cota inferior $-Th+221/128+2(w-1)$ y usando $pg^2/2\ge3p/8-X/2$, bastan dos cuadrados más.

* Si $p\ge26$, se usa $(X+v)(g-h)\ge9(g-h)$ y $g\ge1-X/26$. Se cumple
$$
 \tfrac32qh^2-(T+9)h\ge-qh/15-q/90-17/5 .
$$
Se separa $qh^2/10$ y se usa $q\ge8$ en el resto.
* Si $p+q\ge48,\ q\ge23$, basta descartar el término no negativo $(X+v)(g-h)$ y aplicar
$$
 \tfrac32qh^2-Th\ge-qh-q/4-1/4 .
$$

Al sustituir $qh=Y-q$ en cada alternativa se obtiene $E\ge49/8\ge553\alpha$. Véase `Extremes.strong` en `E612.Spacing`.

### Una obstrucción a usar solo pares y los dos pagos efectivos

Tomemos el corte $(205,16)$ con exceso inicial 4 en la capa de anchura 16. A partir de ahí usamos las ternas siguientes, con las repeticiones indicadas, y un exceso 4 al final para cerrar.

```text
1 × (15,12,1)
4 × (14,13,1)
(15,13,1)  (13,14,1)  (12,14,1)  (10,15,2)  (8,16,2)
(7,16,3)   (7,15,4)   (6,15,5)   (5,15,6)   (4,15,7)
(3,15,8)   (2,16,8)   (2,15,10)  (1,14,12)  (1,13,15)
4 × (1,13,14)
(1,14,13)  (1,12,15)
```

Cada exceso nuevo $p$ a partir de anchuras $L,x$ da la siguiente anchura $423+p-L-x$. Se obtienen 79 capas que satisfacen todos los pares. Las marcas son $3,6,\ldots,75$. Las 24 ternas interiores tienen saldo $J=6$ y cambio de diferencia $-363$, por lo que cuestan $4(47\cdot6-363)=-324$ en unidades divididas por $\alpha$. Los pagos de entrada y salida son $1179/17$ y $1192/17$ en esas mismas unidades. El saldo asignado es **$-3137/17$**. En consecuencia, ni siquiera un precio sujeto solo a los dos pagos efectivos puede resolver ese camino con pares.

Con la contabilidad física se conserva además la congruencia del enlace de vuelta. Su cambio de diferencia es 363. Por (6) y (1), $G\ge-8$ y $G\equiv0\bmod3$ implican $G\ge-6$. Basta para cancelar los seis. En el ejemplo concreto $G=-3$ y la masa supera el objetivo en uno.

Es una palabra de prueba de la relajación. **Falla en los contactos** en las posiciones $22,31,39,42,48,57$ numeradas desde cero. Por ejemplo $121+306>32\cdot14+(12-14)\lceil121/12\rceil=426$. `SmallPair` comprueba la lista, las marcas, el saldo, los dos pagos y esa infracción. `SmallPair.repair` se aplica a huecos reales con el cambio de diferencia indicado, y la cota para el ejemplo se comprueba también con el cálculo directo. El periodo de 79 capas para **diez** y rango 16 de los trabajos anteriores de Ivaj es otra palabra, admisible y con déficit uno, conservada como control.

## 9. Auditoría y obstáculo pendiente

En el directorio descomprimido, con Lean 4.37.1, Python 3 y un entorno POSIX, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce11.sh
```

El paquete incluye las tres notas, 74 módulos de prueba de `Std` en total y las auditorías separadas. Los 15 módulos de esta nota añaden 66 consultas en `Audit11.lean`. Cinco no emplean axiomas y las demás solo usan `propext`, `Classical.choice` y `Quot.sound`. Se compila en un directorio temporal sin red. Los controles Python independientes se limitan a palabras concretas, sin búsqueda. Las verificaciones de ejemplos no son hipótesis de los resultados uniformes.

El obstáculo pendiente puede concretarse en los **tramos cuyo primer y último déficit están lejos de sus extremos** y los huecos que no aportan crédito suficiente con (6) o la sección 4. La regla de esta nota permite usar el superávit central o trasladar crédito entre bloques. No prueba la existencia universal de las cotas y del reparto de la sección 6. En particular, la palabra de 982 capas de la novena nota ya impide descartar el superávit del centro con el precio allí elegido. La de 1388 capas impide exigir que un hueco y sus dos vecinos basten por sí solos. Los huecos de otras clases de longitud y aquellos cuyos separadores exceden $2r$ siguen sujetos a (6), sin la ganancia lineal demostrada para la clase estrecha. No se ha obtenido un argumento que trate todas esas configuraciones a la vez.

La extensión de la sección 3 es local. No se ha deducido de ella la clasificación analítica completa, incluidos los rangos pequeños y la excepción de rango 12 y multiplicador 10. No se presupone monotonía entre multiplicadores.
