# Erdős 612(ii) · Reparto local y una fórmula negativa para diez desde 130

**Ivaj · Nota CVI.** Con asistencia de IA en la investigación matemática, la programación, la formalización y la exposición. Esta nota continúa las notas LXV y CIII–CV.

[Guía de lectura y reproducción](../README.md) · [Auditoría](../AUDIT.md) · [LXV](../../notes-21-103/notes/065-diez-240.md) · [CIII](../../notes-21-103/notes/103-criterio-alternante.md) · [CIV y CV](../../notes-104-105/README.md)

## Resultados y situación

**Signo demostrado.** Para $t=10$ y todo entero $r\ge130$ se construye una palabra deficitaria con los contactos completos. La fórmula está en las secciones 6–8. Es válida para todos esos rangos con los mismos doce tipos de paso. El teorema de Lean es `Fir.ten`. La nota LXV llegaba a $r\ge240$. Respecto a esa fórmula uniforme, la diferencia cubre los 110 rangos de 130 a 239 sin recurrir a palabras individuales del inventario de clasificación. En $r=130$ la fórmula da un periodo de 685 capas con déficit uno.

**Criterio local exacto.** Para $d=t(3r-1)<4r^2$, la ausencia de déficit equivale a la existencia de un reparto entre altas y bajas con dos reglas locales, (5) y (6) de abajo. El precio ordinario depende de las dos anchuras del corte. El reparto adicional distingue el exceso de la alta y, solo cuando es preciso, el presupuesto de contacto de ese lado. No hay que imponer desigualdades sobre tramos de longitud arbitraria. Se permite cualquier mezcla de las capas. El resultado se aplica en particular a $t=9,\ r\ge16$ y a $(r,t)=(12,10)$. En el primero se elimina el índice de presupuesto de todas las altas de exceso $\ge14$, y en el segundo de todas las de exceso $\ge16$. Para ambos casos se enlaza la regla con la desigualdad de intervalos disjuntos de CV.

**Lo que sigue abierto.** No se ha construido un reparto universal para esos dos casos. El resultado de signo de esta entrega es negativo en diez desde 130. Sigue faltando una demostración puramente analítica de la clasificación completa. Ningún resultado nuevo depende de una enumeración de los rangos de v30.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Los presupuestos de los dos extremos

Sean $r\ge2$, $t\ge1$ enteros. En una palabra periódica de longitud $N>0$ las anchuras son $1\le a_i\le2d$ y los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$. Cada capa $X=(x,p,k)$ lleva su anchura $x$, exceso $p$ y conteo $k=\lceil x/p\rceil\le2r$. Escribimos
$$
 \ell_X=x-(k-1)p,\quad s_X=kp-x,\quad
 \tau_X(Y)=[y-(2r-k)q]_+,\qquad Y=(y,q,m).
$$
Aquí $[b]_+=\max(0,b)$. Se cumple $1\le\ell_X\le p$, $\ell_X+s_X=p$. En cada centro se pide $\tau_X(A)+\tau_X(B)\le s_X$ para sus vecinos, con multiplicidad. El déficit es $\Delta=rtN-\sum_i a_i$. La propiedad que queremos explicar es la ausencia de una palabra con $\Delta>0$.

Llamamos cara orientada a los datos $(X,y,i)$ de una capa con anchura vecina $y$ y presupuesto $i$ para ese lado. Pedimos las cotas de la capa, $1\le y\le2d$, $1+x+y\le d+p$ y $0\le i\le s_X$. Dos caras enfrentadas $(X,y,i)$ y $(Y,x,j)$ son compatibles cuando
$$
 \tau_X(Y)\le i,\qquad \tau_Y(X)\le j.                                  \tag{1}
$$
Con $k+m\le2r$ ambas demandas son cero. Con $k+m\ge2r+2$ la primera demanda excede $q$ y la segunda excede $p$, imposible porque $s_X<p$, $s_Y<q$. Para $k+m=2r+1$ la condición es $\ell_Y\le i,\ \ell_X\le j$.

En una capa $X$ con anchuras vecinas $a,b$ elegimos dos presupuestos $i,j$ con
$$
 a+x+b=d+p,\qquad i,j\ge0,\qquad i+j\le s_X.
$$
Si $k=2r$ exigimos además $a\le i$ y $b\le j$, que son las demandas inevitables en ese caso. Llamamos pieza a estos datos, incluidas las cotas de las tres anchuras y las condiciones sobre $p,k$. Las dos caras resultantes son válidas. En una palabra basta elegir como presupuestos las demandas reales. Recíprocamente, para piezas concatenadas en círculo que estén de acuerdo en las anchuras, (1) en cada unión garantiza los contactos conjuntos.

## 2. Un orden escalar para todos los empalmes

Para $k\ge2$ definimos $\alpha(x,k)=1+((x-1)\bmod(k-1))$ y para $k=1$ definimos $\alpha(x,1)=x$. Entonces
$$
 1\le\alpha(x,k)\le\ell_X\le x,\qquad
 \ell_X>\alpha(x,k)\ \Longrightarrow\ \ell_X\ge k.
$$
La primera cantidad es el menor residuo positivo posible para esa anchura y conteo. No se afirma que se alcance sin modificar los vecinos.

En una pareja compatible de suma de conteos $2r+1$ se tiene
$$
 \boxed{\ell_X=\alpha(x,k)\quad\text{o}\quad\ell_Y=\alpha(y,m)}
 \quad\text{si }d<4r^2.                                                 \tag{2}
$$
En efecto, si ambas igualdades fallan, $\ell_X+\ell_Y\ge k+m=2r+1$. Por (1), $M=\min(p,q)\ge\ell_X+\ell_Y$. La definición de cara da
$$
 d\ge1+x+y-M\ge1+(2r-2)M+2r+1\ge4r^2 .
$$
Esto prueba (2).

Para la cara $(X,y,i)$ sean $\alpha=\alpha(x,k)$ y $\beta=\alpha(y,2r+1-k)$. Se definen la corrección $v$ y la carga $Q$ por
$$
 v=\begin{cases}
 2d+1&i<\beta,\\
 -\min(2d,i-\beta)&i\ge\beta,\ \ell_X=\alpha,\\
 \ell_X-\alpha&i\ge\beta,\ \ell_X>\alpha,
 \end{cases}
 \qquad Q(X,y,i)=(2k-1)S+v,\quad S=2d+2 .
$$
Sea $B=4rS$. Bajo $d<4r^2$ vale
$$
 \boxed{\text{(1)}\quad\Longleftrightarrow\quad Q(X,y,i)+Q(Y,x,j)\le B.} \tag{3}
$$
Cuando $k+m\ne2r+1$ basta $-S<v<S$. Con igualdad de conteos en la frontera, un presupuesto inferior al residuo mínimo da $2d+1$ y su pareja no puede compensarlo. Si los dos alcanzan el mínimo y ambos residuos son mínimos, las dos correcciones son no positivas. Si solo uno de los residuos es mínimo, su presupuesto sobrante ha de absorber exactamente el exceso del otro residuo sobre su mínimo. El recorte en $2d$ no afecta a esa comparación. Si ninguno es mínimo, la suma de correcciones es positiva y (2) impide (1).

**Intercambio.** Para dos empalmes válidos con la misma pareja de anchuras, al menos uno de los dos empalmes cruzados también es válido. Las dos sumas originales son a lo sumo $B$ cada una y las dos cruzadas tienen el mismo total. Esto ordena las posibilidades en un corte. No implica que ambos ciclos cortos obtenidos al partir un ciclo sean válidos.

El límite importa. Para $r=3,t=8,d=64$ las palabras
$$
 (128,29,17,25,29,128),\qquad (128,25,30,17,25,30,21,128)
$$
son admisibles. Al cruzar las dos uniones $17,25$ se obtienen las listas
$$
 (128,29,17,25,30,21,128),\qquad(128,25,30,17,25,29,128).
$$
En la primera falla el centro 25 por dos unidades y en la segunda el 17 por tres. Se conservan las condiciones individuales de pareja. Por tanto ninguna comparación aditiva de un número de cada lado puede describir exactamente esas cuatro uniones. Los dos casos correctos y los dos fallos en el corte están en `Cedar.bothFail`. Las palabras enteras se comprueban además con el programa de contraste. Estos ejemplos carecen de déficit.


## 3. De los empalmes al precio de un corte

Pongamos $T=\lceil d/(4r-4)\rceil$, $K=8d+2+2T$. Para $d<4r^2$ no hay déficit si y solo si existe una función entera $H(a,x,n)$ entre $-K$ y $K$, no decreciente en $n$, con
$$
 H(a,x,n)=-H(x,a,B-n)
$$
y, para toda pieza,
$$
 H(a,x,B-Q(X,a,i))+H(b,x,B-Q(X,b,j))\le 2(x-rt).                       \tag{4}
$$
Es `Cedar.criterion`. En efecto, al sumar (4) por un ciclo, las dos contribuciones de cada unión suman al menos cero por (3), la monotonía y la simetría.

Para probar la necesidad, desde el estado $(a,x,n)$ se permite parar a coste cero o usar una pieza con $n+Q(X,a,i)\le B$, pagar $x-rt$ y llegar a $(x,b,Q(X,b,j))$. Los recorridos son finitos de cualquier longitud. Las piezas sucesivas satisfacen (1) por (3). Supongamos que no hay déficit. Entonces todo recorrido tiene coste al menos $-K$.

Para ver la cota, a un recorrido no vacío, con anchuras exteriores $a,b$ e interiores extremas $x,z$, se le añaden $(1,2d,a)$ por la izquierda y $(b,2d,1)$ por la derecha. Se toman unos como anchuras exteriores del tramo aumentado. La capa de anchura $a$ tiene exceso $d+a+x$ y conteo uno. Su holgura $d+x$ basta para los contactos. Sobre $X$ solo puede cobrar si $k=2r$, caso previsto en la pieza. El extremo derecho es análogo. Las capas de anchura $2d$ tienen conteo a lo sumo dos y los unos extremos tienen conteo uno. El coste adicional es a lo sumo $8d+2$. El tramo con cortes $(1,1)$ puede cerrarse con $(1,d+2T-2,1)$, de coste $2T-t$, como en CIII. Esto da incluso la cota $t-K$ para el recorrido no vacío. En Lean se usan `Cedar.chain`, `lower` y el cierre de `Quoin`. Un sufijo de coste cero puede omitirse.

Tomemos el mínimo $P(a,x,n)$ de esos costes, que existe por integralidad y está entre $-K$ y cero. Al aumentar $n$ disminuyen las opciones, de modo que el mínimo no disminuye. Ante una pieza,
$$
 P(a,x,B-Q(X,a,i))-P(x,b,Q(X,b,j))\le x-rt.
$$
Sumando la desigualdad para la pieza invertida se obtiene (4) con $H(a,x,n)=P(a,x,n)-P(x,a,B-n)$. Esta construcción del mínimo presupone el signo. Para demostrarlo sin tal hipótesis necesitamos exhibir un precio o un reparto.

## 4. Reparto entre vecinos sin cobrar dos veces

Una capa es baja si su conteo es a lo sumo $r$ y alta en otro caso. Dos altas nunca son consecutivas. Se buscan dos funciones enteras

* $F(x,y)=-F(y,x)$, con $|F|\le K$.
* $D(x,Y,i)\in[0,2K]$, nula para $Y$ baja. Es la cantidad que se pide a una capa de anchura $x$ para financiar a la alta $Y$, que tiene disponible $i$ en esa cara.

Las reglas son las siguientes.

**Alta.** En toda pieza centrada en una alta $Y=(y,q,m)$ con vecinos de anchuras $a,b$ y presupuestos $i,j$ debe cumplirse
$$
 D(a,Y,i)+D(b,Y,j)\ \ge\ [F(a,y)+F(b,y)-2(y-rt)]_+.                   \tag{5}
$$

**Baja.** Sean $X,Y,Z$ tres capas con $Y$ baja, $x+y+z=d+q$ y contacto conjunto satisfecho en $Y$. Pedimos también que $(X,y,\tau_X(Y))$ y $(Z,y,\tau_Z(Y))$ sean caras. Para todos estos datos se exige
$$
 F(x,y)+F(z,y)+D(y,X,\tau_X(Y))+D(y,Z,\tau_Z(Y))\le2(y-rt).           \tag{6}
$$
Ambos pagos deben caber a la vez en la baja, incluso si son para dos altas iguales. La información que se utiliza en una palabra ocupa cinco anchuras consecutivas.

**Suficiencia para todos los parámetros.** Sea
$$
 J(X,Y)=F(x,y)+D(y,X,\tau_X(Y))-D(x,Y,\tau_Y(X)).
$$
En cada centro $Y$ vale $J(X,Y)-J(Y,Z)\le2(y-rt)$. Para las bajas es (6). Para las altas es (5) aplicada a los dos cobros reales, usando que $X,Z$ son bajas. La suma se anula por los cortes de todo el ciclo y da $\Delta\le0$. Lean usa la misma desigualdad en recorridos de longitud arbitraria y la acotación de $J$ para excluir las repeticiones de una palabra deficitaria. Son `Cedar.move`, `passage` y `paid`.

**Necesidad si $d<4r^2$.** Bajo esta hipótesis, si no hay déficit, la sección 3 proporciona $H$. En (4) tomemos
$$
 F(x,y)=H(x,y,B/2),\qquad
 D(x,Y,i)=[F(x,y)-H(x,y,B-Q(Y,x,i))]_+
$$
para las altas, y $D=0$ para las bajas. Inmediatamente se obtiene (5). Para (6), la carga de la baja $Y$ sobre el lado de $X$ es a lo sumo $B/2$. En consecuencia
$$
 H(x,y,B-Q(Y,x,\tau_Y(X)))\ \ge\
 \max\{F(x,y),H(x,y,Q(X,y,\tau_X(Y)))\}
$$
por (3). Si $X$ es alta, esta última expresión vale $F(x,y)+D(y,X,\tau_X(Y))$ por simetría. Si es baja basta el primer término. La misma cota por el otro lado y (4) prueban (6). Esto completa `Cedar.sharing`.

**Relación con los intervalos.** En una palabra de parejas de CV se imponen los contactos por separado. Para el centro $Y$, con vecinos de excesos $p,h$, sean
$$
 C=2r-m,\qquad E=d-(m-1)q-C(p+h).
$$
Si $E>0$ se marca el intervalo de cinco posiciones centrado en esa capa. Si $E>C$ se marcan además sus dos subintervalos de cuatro. Si $E>2C$ se añade el interior de tres. Sea $\nu(a)$ el máximo número de marcas disjuntas enteramente contenidas en un periodo de origen libre, sobre la extensión periódica. Para $r\ge3$, $t\le r+2$, $d<4r^2$, el resultado de CV (`Birch.pack`) y `Cedar.dual` dan
$$
 \left[\forall a\text{ de parejas},\quad rtN-\sum_i a_i\le\nu(a)\right]
 \quad\Longleftrightarrow\quad
 \left[\exists F,D\text{ que cumplen (5) y (6) con las cotas y simetría}\right].
$$
La longitud individual de las marcas no limita la longitud de las cadenas de solapamientos ni la distancia que separa un coste de su compensación. El término $F$ permite trasladar saldo sin límite de distancia y el término $D$ contabiliza simultáneamente las dos demandas inmediatas.

## 5. Cuándo el presupuesto deja de importar

Si una alta $Y$ satisface
$$
 q\ge t,\qquad (2r-1)q+2(2r-m)\ge d,                                  \tag{7}
$$
se puede imponer que $D(x,Y,i)$ sea independiente de $i$. En efecto, en una terna con ambos contactos por separado, el fallo conjunto implicaría $E>0$ y $p+h\ge q+E+1$ por `Birch.shortage`. Así $E\le d-(2r-1)q-2(2r-m)\le0$, contradicción.

Para cada $x,Y$ de ese tipo tomamos el mínimo de $2K$ y todos los valores $D(x,Y,\tau_Y(X))$ para capas válidas $X$ de anchura $x$ con contacto de pareja admisible junto a $Y$. Es un conjunto no vacío de enteros no negativos por la opción $2K$. Sustituimos por ese mínimo todos los precios de la cara. La regla (6) se debilita. En (5), si uno de los mínimos es $2K$, basta $y>rq\ge rt$. En otro caso se eligen vecinos que alcancen ambos mínimos. La observación anterior asegura el contacto conjunto en $Y$ para esos vecinos, de modo que los cobros reales forman una pieza y la antigua (5) da la nueva (5). Son `Cedar.auto`, `flatten` y `reduced`.

En cualquier cara alta se cumple $(r-1)q\le d-3$, pues $y>rq$ y $y+2\le d+q$. También $0\le i<q$. Para cada par ordenado de anchuras, fijar $q$ determina el conteo de la alta. Por tanto

* En $t=9,r\ge16$ se tiene $q\le28$ y (7) vale a partir de $14$. Bastan a lo sumo $1+\cdots+13+15=106$ valores adicionales por par.
* En $(12,10)$ se tiene $q\le31$ y (7) vale a partir de $16$. Bastan a lo sumo $1+\cdots+15+16=136$ valores adicionales por par.

Son `Cedar.critical` y `Cedar.exceptional`. Solo se han contado los índices posibles. Sigue sin conocerse una fórmula que asigne los valores necesarios en los casos positivos. En el lado opuesto `Cedar.noTen` excluye cualquier reparto para $t=10,r\ge130$ por la construcción que sigue.

## 6. Una construcción de signo negativo para diez

En adelante $t=10$, $d=30r-10$, $r\ge130$. Reutilizamos la construcción simétrica con cierre de LXV. El nuevo paso es combinar una desigualdad de contacto más ajustada con un redondeo de los números de repeticiones que conserva la congruencia del cierre.

**Contacto.** Para $1\le p\le q$ y $x,y\ge1$ basta
$$
 qx+py+(p-1)(q-p)\le2rpq.                                             \tag{8}
$$
En efecto, con $k=\lceil x/p\rceil$ se tiene $kp\le x+p-1$. Como $p(x+y)+(q-p)kp\le p(x+y)+(q-p)(x+p-1)\le 2rpq$, al dividir por $p$ y reordenar se obtiene
$$
 x+y\le kp+(2r-k)q .
$$
Esto cubre el cobro en $x$. Como $x>(k-1)p$ e $y>(m-1)q$, con $m=\lceil y/q\rceil$, se deduce $k+m\le2r+1$. Si hay igualdad, el tope opuesto $mq+(2r-m)p$ supera al anterior en $q-p$. Si no la hay no hay cobros. Es `Fir.beside`. Frente a usar $q(p-1)$ en el miembro izquierdo se ganan $p(p-1)$ unidades.

**Paso.** Desde el corte de anchura anterior $b$ y actual $x$ se escriben
$$
 (x,y,z)=(x,d+p-x-b,b+q-p)
$$
y se llega al estado $(x+w-q,z)$, con la anchura actual como primera coordenada. Así los excesos son $p,q,w$. En la primera mitad se usará $w\le p$, $p+w\le q$ y ambos extremos de conteo a lo sumo $r$. La falta de contacto conjunto en el centro exigiría $p+w\ge q+2$ por `Birch.shortage`. Los extremos solo pueden recibir cobro desde el centro, porque la unión de dos pasos enfrenta dos bajas. Basta por ello (8) en ambas parejas de cada paso.

## 7. Fórmula uniforme de las multiplicidades

Usamos $L=100000$, la matriz entera $A$, la triangular inferior $U$ con diagonal $L$ y los vectores $\lambda,\mu$ que se especifican enseguida. Las filas indican los tipos de paso, en orden. Las constantes se buscaron con optimización lineal. Verificar el resultado solo necesita aritmética entera.

~~~
 i   p   q   w      lambda       mu
 1  11  17   1    13649943    99926
 2  12  16   1      116994     1545
 3  10  17   1    -1677792   -11508
 4  11  16   2     4288980    30134
 5   9  17   2     3949945    27652
 6   8  17   3    -3545446   -24562
 7   7  17   3    -3197161   -21472
 8   6  18   3    -2245520   -13747
 9   5  19   3    -3378889   -23019
10   6  17   4     1597994    11721
11   5  18   4   -19481707  -144906
12   5  17   5    -7693992   -58158
~~~

Matriz $A$ por filas.

~~~
-1  1 -1  0  0 -1  0  0 -1  0  0  1
 1 -1  1 -2  0  1  0  0  1  0 -1  2
 0  0  0  1  0  0  0  0  0  0  1 -2
 1  0  2  2  0  0  0  1 -1  0  1  0
-1  0 -1 -1  0  0  0 -1  1 -1 -1  0
 0  0  0  0  0  0  0 -1  1  1  0  0
 0  0  0  0  0  0  1  0 -1  0  0  0
 0  0  0  0 -1  0 -2  1  0  0  0  0
 0  0 -2  0  0  0  1  0  0  0  0  0
 0  0  2  0  0 -1  0  0  0  0  0  0
 0 -1  0  0  1  1  0  0  0  0  0  0
 0  1  0  0  0  0  0  0  0  0  0  0
~~~

Matriz $U$ por filas hasta la diagonal inclusive. Las entradas siguientes de cada fila son cero.

~~~
100000
16941 100000
-3484 22091 100000
-25088 -25150 19364 100000
23048 -29469 -93415 -2903 100000
-41216 35493 65740 7002 -95120 100000
-6968 36069 87083 6537 -33603 -55275 100000
-26720 42872 81822 10009 -13733 -62180 49485 100000
-42353 27480 41565 13459 -25858 -57966 54998 111140 100000
-29521 4431 -17827 5383 22009 -7647 -10006 -20219 10000 100000
-58489 -25457 151470 -94929 -81475 28308 37039 74849 95312 0 100000
-41788 -25391 85501 35184 -40748 14158 18524 37434 42349 0 30992 100000
~~~

Para $i=1,\ldots,12$ definimos sucesivamente
$$
 v_i=\frac{\lambda_i+(r-130)\mu_i+\sum_{j<i}U_{ij}\varepsilon_j}{L},
 \qquad z_i=\left\lfloor v_i+\tfrac12\right\rfloor,\qquad
 \varepsilon_i=z_i-v_i.
$$
Tomamos como vector de repeticiones
$$
 n=(r+2)e_1+Az,\qquad
 L n=L(r+2)e_1+A\big(\lambda+(r-130)\mu+U\varepsilon\big),              \tag{9}
$$
con $e_1$ el primer vector de la base canónica. La segunda igualdad es exacta y $|\varepsilon_i|\le1/2$. El uso de $U$ permite que los redondeos posteriores corrijan los anteriores.

Para estas multiplicidades, con los subíndices de los tipos omitidos dentro de cada sumando, sean
$$
 D=\sum_i(2q-p-w)n_i,\qquad G=\sum_i(30-p-q-w)n_i .
$$
Aquí $D$ es una distancia, independiente de la función de reparto de la sección 4. La fila de coeficientes de $D+14G$ empieza en $36$ y al multiplicarse por $A$ da $(-21,0,\ldots,0)$. Luego
$$
 D+14G=36(r+2)-21z_1 .                                                 \tag{10}
$$

Empezamos con $X_0=D+5$, $L_0=5$. Tras las $n_i$ repeticiones del tipo $i$ quedan
$$
 X_i=X_{i-1}-(q-w)n_i,\qquad L_i=L_{i-1}+(q-p)n_i .
$$
La definición de $D$ da $X_{12}=L_{12}$. Para las doce filas necesitamos que las siguientes formas sean no negativas, escribiendo $X=X_{i-1}, b=L_{i-1}$, $X'=X_i,b'=L_i$.
$$
 \begin{aligned}
 &n_i-1,\qquad pr-X,\qquad wr-b',\qquad d+p-X-b-1,\\
 &2rpq-qX-p(d+p-X-b)-(q-p)(p-1),\\
 &2rwq-qb'-w(d+w-X'-b')-(q-w)(w-1).
 \end{aligned}                                                       \tag{11}
$$
Para el cierre pedimos
$$
 D-56,\qquad 15r-12-D,\qquad D+14G-15r+74                              \tag{12}
$$
también no negativas.

**Comprobación algebraica para todo $r\ge130$.** Para cualquiera de las formas enteras $f$ anteriores, (9) da $Lf=a(r-130)+b_0+\sum_j c_j\varepsilon_j$. Si $a\ge0$ y $M=2(L+b_0)-\sum_j|c_j|>0$, entonces $f>-1$, que basta por integralidad. Los mínimos de $a,M$ dentro de cada familia son los siguientes. Pueden calcularse por sustitución directa de (9) sin redondeos, tomando las diferencias al incrementar en uno cada variable de la forma afín.

| Formas | Mínimo de $a$ | Mínimo de $M$ |
|---|---:|---:|
| Repeticiones | 1544 | 401 |
| Dos topes de conteo | 43436 | 10988956 |
| Altura central | 2313694 | 596622012 |
| Contacto izquierdo | 1530 | 2200 |
| Contacto derecho | 1542 | 2168 |
| Cierre | 1554 | 2394 |

El cálculo sobre estas formas fijas es independiente del rango. `controls113.py` reproduce los mínimos mediante fracciones exactas. Lean demuestra directamente las desigualdades, sin importar esos mínimos. `Fir.pick` escala el error de redondeo en el paso $i$ por $L^i$ y usa $L^{12}$ como denominador común. `Fir.active`, `q1` a `q12` y `closingCost` usan la banda de errores para probar el resultado sobre los enteros.

Dentro de cada serie, $x$ decrece, $b$ crece y la altura $y$ aumenta en $p-w\ge0$. Los extremos permanecen positivos porque al final de la primera mitad se encuentran en un valor al menos cinco. La altura es a lo sumo $d+12\le2d$. La condición izquierda de (8) es más exigente al principio, pues su holgura aumenta en $q(q-w)-p(p-w)\ge0$. La derecha es más exigente al final, ya que $z$ y la altura no disminuyen. Esto explica por qué (11) basta para cubrir el interior de las series.

## 8. Cierre y déficit

A la primera mitad de pasos se le añade la secuencia inversa, intercambiando $p,w$ en cada tipo. La inversión conserva la suma de demandas en cada centro y permuta los dos extremos. No se exige de nuevo $w\le p$ en la mitad reflejada. En el corte de simetría coinciden las dos coordenadas. Al final queda el estado $(5,D+5)$. Se escribe el cinco y se añaden
$$
 k=\frac{30r-24-2D}{14}=3z_1-3r-12+2G
$$
ternas de enlace, cada una de la forma $(d+1-5-b,b+14,5)$, empezando con $b=D+5$ y aumentando $b$ en catorce en cada terna. La igualdad se deduce de (10) y la no negatividad de (12). Tras las ternas, $2(D+5)+14k=d+1-5$ garantiza la vuelta al corte inicial. La regla incluye el caso $k=0$.

Los cincos aislados tienen exceso uno. Cada pareja entre cincos tiene excesos $15,15$ y suma de anchuras $30r$, por lo que sus dos contactos de pareja caben exactamente. Ninguna anchura de esa pareja supera $d+1-5-(D+5)\le(2r-5)15$ por $D\ge56$. No hay cobro contra un cinco. Las uniones a los extremos del tramo simétrico enfrentan capas de conteos a lo sumo $r$. Se han cubierto todos los contactos, incluidos los conjuntos y el último empalme.

El periodo tiene $N=6\sum_i n_i+3k+1$ capas. En toda palabra $3\Delta=\sum_i(t-u_i)$. Aquí
$$
 3\Delta=9+2G-k=\frac{D+14G-15r+75}{7}\ \ge\ \frac17>0.
$$
El paso final de Lean (`Fir.ten`) ensambla las doce series mediante `Lane.close` y prueba `Large.Counter r 10` para todo $r\ge130$. La fórmula de longitud se obtiene contando las capas escritas. La deducción para grafos usa la equivalencia previa citada al principio.

**Controles directos.** En $r=130$ se obtiene $n=(6,4,2,4,6,5,1,2,2,2,3,1)$, $D=874$, $G=73$ y $k=152$. El periodo de 685 capas tiene déficit uno y 142 parejas de suma de conteos $2r+1$. En $239$ y $1000$ los periodos resultantes miden 1267 y 5305 y también tienen déficit uno. Como contraste, en las construcciones de CI para $r=10,\ldots,16$ se recupera déficit uno excepto en $12$, donde se obtiene cero en un periodo de 122 capas. Este empate excluye una desigualdad estricta sobre todos los periodos de ese rango. No demuestra la ausencia de otro periodo mejor.

## Reproducción y alcance de la auditoría

El paquete de CVI contiene 78 módulos de prueba en Lean, de los que 21 son nuevos. La edición pública enlaza el contexto al principio de la nota. Con Lean 4.37.1 y Python 3.10 o posterior, ejecutar desde `notes-106-107` en un clon de la rama analítica.

~~~sh
python3 verify.py --export 106 nota-106
cd nota-106
sha256sum -c SHA256SUMS
sh reproduce113.sh
~~~

El guion recompila los módulos desde sus fuentes en un directorio temporal limpio. Compara las 93 consultas de `Audit113.lean` con `audit113.txt` y los controles con `examples113.txt`. Las 93 respuestas dependen solo de `propext`, `Classical.choice` y `Quot.sound`. Las comprobaciones de Python no se usan en las pruebas Lean. Los ejemplos numéricos, las cuentas de longitud y los mínimos de la sección 7 se distinguen de los enunciados formales. La cadena anterior de grafos a palabras no se vuelve a compilar en este paquete.

La tarea positiva pendiente es construir de forma analítica, sin suponer el signo, $F,D$ simultáneos para (5) y (6), o demostrar la desigualdad de CV por otro medio. El parámetro de la alta hace posible que dos piezas con el mismo corte de anchuras necesiten repartos distintos. Eliminarlo sin una prueba de compatibilidad podría perder precisamente la excepción de doce. La construcción negativa tampoco cubre los rangos de diez entre 17 y 129 ni las familias pendientes de otros multiplicadores. No se presupone monotonía en $t$.
