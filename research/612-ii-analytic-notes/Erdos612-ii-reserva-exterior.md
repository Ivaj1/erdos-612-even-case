# Erdős 612(ii) · Reserva exterior, cambios de fase y longitud del periodo

**Ivaj · Séptima nota analítica · Borrador para revisión.** Investigación, pruebas, redacción y verificación asistidas por IA. Continúa la sexta nota sobre ternas dominantes y la [rama analítica hasta la quinta nota](https://github.com/Ivaj1/erdos-612-even-case/tree/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes).

## Resultado y alcance

El contacto entero de la **alta intermedia** permite retirar media unidad de capacidad de **cada baja libre simultáneamente**, para todo $r\ge2$ y todo multiplicador. El reparto funciona en un ciclo arbitrario. Desaparece la condición $d\le 2r^2+3r$ de la sexta nota. La constante $1/2$ es óptima para este problema de capacidades. El valor de la reserva depende de las anchuras. Se da una fórmula simétrica garantizada y una forma orientada de reconstruir todo el saldo.

Para $t=9,\ r\ge16$, cualquier palabra deficitaria de periodo $N$ satisface

$$
\boxed{8N\ge29r+67,\qquad 80N\ge297r-157.}
$$

Además, debe haber un intervalo largo entre dos cortes consecutivos de suma pequeña. La sección 4 da una regla de pago válida para cualquier combinación de las tres clases de longitudes módulo tres. Prohíbe palabras deficitarias de longitud arbitraria si los cortes pequeños son suficientemente frecuentes. Ambas exclusiones son analíticas. No usan el potencial triangulado ni una enumeración de certificados.

**Queda abierto el cierre analítico.** Un intervalo largo puede incumplir la regla aun dentro de una palabra admisible que cumple holgadamente la cota global. En todo rango $r\ge16$, dos familias explícitas imponen exigencias incompatibles a cualquier precio proporcional a la diferencia de anchuras. Falta aprovechar a la vez el estado de entrada y el de salida de estos intervalos. La clasificación previa y el alcance híbrido de la quinta nota permanecen sin cambios.

## 1. Palabras, signos y contactos

Para enteros $r\ge2,\ t\ge1$ sea $d=t(3r-1)$. Se usa la equivalencia previa de Ivaj entre fallo de la cota eventual $\operatorname{diam}(G)\le |V(G)|/(rt)+C$ y existencia de la palabra deficitaria descrita abajo. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo **igual** a $d$. Tanto la constante como el umbral de orden se eligen antes del grafo. Véanse [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean). En particular, `Scalar.width_iff` y `list_iff` permiten cotas adicionales de extracción, mientras que `Word.refute` acepta una palabra deficitaria completa con los contactos. La equivalencia se cita del proyecto. El paquete autónomo prueba los enunciados sobre palabras.

Sean $a_i$ anchuras enteras positivas de periodo $N\ge1$ y

$$
u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le 2r.
$$

Exigimos, con $[v]_+=\max(0,v)$,

$$
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
+[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i. \tag{1}
$$

Llamamos deficitaria a la palabra si $\sum a_i<rtN$. Sean $b_i=a_i-r u_i$ y $g_i=b_i/u_i$. La suma de los $b_i$ es $(3r-1)(rtN-\sum a_i)$. Las desigualdades de pares $g_i+g_{i+1}\le0$ se deducen de (1). Para dos anchuras $x,y$ con excesos $p\le q$ y conteo $m$ en $x$, se multiplican $x\le mp$ y $x+y-(2r-m)q\le mp$ por $q-p$ y $p$ y se suman. Para $q<p$ se intercambian los papeles.

Una posición es alta si $b_i>0$ y baja si $b_i<0$. Cada alta tiene dos vecinas bajas. Seleccionamos las altas con $u_i\ge u_{i-1}+u_{i+1}$, conjunto $J$. Llamamos ordinarias a las otras altas. Una baja libre no es vecina de ninguna seleccionada. La contribución de la terna de una seleccionada con excesos $p,q,w$ es

$$
\delta_i=b_{i-1}+b_i+b_{i+1}=q-t-r(p+q+w-3t).
$$

## 2. Dos unidades de holgura

En esta sección las letras minúsculas $x,a,y,b,z,c$ son los **excesos** de seis posiciones alternas baja, alta, baja, alta, baja, alta. Las mayúsculas $X,A,Y,B,Z,C$ son sus anchuras. El símbolo $b$ sin índice es un exceso local. Restar ecuaciones de ternas da

$$
X=B+a-y,\qquad Z=A+b-y,\qquad Y=C+b-z.
$$

En particular $r(a-z)\le y-b-2$ y $r(b-x)\le y-a-2$. La condición adicional decisiva procede del conteo $m\ge r+1$ de la alta $B$. Al conservar el término de la izquierda de (1) se obtiene

$$
Y-ry\le (m-r)(b-y)-(B-rb).
$$

Por tanto, si $b<y$, entonces $Y-ry<b-y$. A la derecha, si $b<z$, se tiene $Z-rz<b-z$. Estos dos hechos también dan la versión **incondicional** de las desigualdades estrictas, ya que cuando $b\ge y$ o $b\ge z$ basta el signo negativo de la baja correspondiente.

**Lema.** Para las primeras cinco posiciones se tiene $a+b+2\le x+y+z$. Con seis posiciones se cumple

$$
\boxed{a+b+2\le x+y\qquad\text{o bien}\qquad
a+b+c+2\le x+y+z.} \tag{2}
$$

Para la primera afirmación, si $a+b\ge x+y+z-1$, la suma de las dos desigualdades con factor $r$ daría $r(y-1)\le 2y-a-b-4$, imposible para $r\ge2$. Para (2), supongamos $x+y\le a+b+1$. De $b-x\ge y-a-1$ y $r(b-x)\le y-a-2$ resulta $y\le a$. Si $z\le a$, entonces

$$
Z-rz>r(a-z)+b-y\ge b-z,
$$

en contradicción con el lado derecho del contacto. Así $z\ge a+1$. Si $x+y+z\le a+b+c+1$, entonces $c-y\ge x-b+z-a-1$. Por $X<rx$ y $B>rb$ tenemos $r(x-b)\ge a-y+2$. Por ello

$$
Y-ry\ \ge\ r(c-y)+1+b-z
\ge\ b-y+2+(r-1)(z-a-1),
$$

lo que contradice el lado izquierdo. La reflexión da el mismo lema por el otro extremo. No ha intervenido el tamaño de $d$.

### Cómo se evita usar dos veces una baja

Trabajemos sobre una cadena de excesos $L_0,H_0,L_1,\ldots,H_{k-1},L_k$ que empieza y termina en baja. Si $a\ge x+y$, las cotas de las cinco posiciones dan $b<x$ y $z\ge b+2$. Para lo segundo, $z\le b+1$ junto con $x>b$ implicaría $a-z\ge y$, imposible. Por (2) se tiene además $b+c+2\le z$ si existe la tercera alta. Se deducen la separación de seleccionadas y la disjunción de sus ternas. Esto permite reservarles por completo sus bajas vecinas.

Medimos en medias unidades. Definimos $D_j=2H_j$ en las altas ordinarias y cero en las seleccionadas. La capacidad $R_j$ es $2L_j-1$ en las bajas libres y cero en las reservadas. Para cada intervalo de altas $i,\ldots,i+n-1$,

$$
\sum_{j=i}^{i+n-1}D_j\le\sum_{j=i}^{i+n}R_j. \tag{3}
$$

Una seleccionada interior divide el problema en dos, sin compartir bajas. Para una ordinaria con ambos lados libres basta $H_i\le L_i+L_{i+1}-1$. Con un lado ocupado se usa la cota $z\ge b+2$ o su reflejo. No pueden estar ocupados los dos. Para dos ordinarias con los lados libres se usa la primera afirmación del lema. Si un extremo está ocupado, la baja central basta por la cota $b+c+2\le z$ aplicada desde la seleccionada que ocupaba ese extremo.

Con tres o más ordinarias, si la primera baja está ocupada se retiran las dos primeras altas con la baja común. Si está libre, (2) permite retirar las dos primeras parejas baja-alta o las tres primeras parejas. Las dos unidades de holgura pagan la reducción de capacidad en las bajas retiradas. La inducción prueba (3).

Para asignar cantidades ponemos $C_0=0$ y

$$
C_{j+1}=[C_j+D_j-R_j]_+.
$$

El desarrollo del máximo por sufijos y (3) dan $C_j\le R_j$. La baja $j$ entrega $C_j$ a la alta anterior y $D_j-C_{j+1}$ a la siguiente. Las cantidades son no negativas y la suma no supera $R_j$. En los extremos se omite la demanda inexistente.

**Memoria de dos parejas.** Se tiene exactamente

$$
C_{j+2}=\max(0,D_{j+1}-R_{j+1},D_j+D_{j+1}-R_j-R_{j+1}). \tag{4}
$$

En tres parejas sucesivas siempre se cubren las dos primeras con sus dos bajas o las tres con sus tres bajas. Para tres ordinarias ya se ha probado. Si la segunda es seleccionada se aplica (3) a la primera. Si la tercera lo es se aplica (3) a las dos primeras. Si solo la primera lo es, la tercera baja paga las dos ordinarias. Así el término de tres parejas al actualizar (4) queda dominado por cero o por el de la última pareja. Esto prueba (4) por inducción. En un ciclo totalmente alterno usamos (4) periódicamente. La actualización y la capacidad se leen en cualquier desarrollo lineal que contenga suficientes posiciones a ambos lados.

La constante uniforme $1/2$ es óptima si se conservan exactamente estas demandas y estas seleccionadas. En $t=9,r\ge16$, la palabra

$$
(2d,7,14,27r-23,14,8,2d)
$$

tiene una única alta ordinaria, con excesos de terna $(7,14,8)$. Los conteos laterales son dos y el central es a lo sumo $2r-2$. Los exteriores tienen conteo uno. Todas las sumas de conteos vecinos son a lo sumo $2r$. Descontar más de media unidad de cada lado dejaría menos de las catorce necesarias. La optimalidad concierne a la capacidad en unidades de exceso.

## 3. Saldo exterior explícito para cualquier multiplicador

En una baja libre de posición $i$ ponemos $p=u_{i-1}, q=u_i, w=u_{i+1}$, $f=-g_i$, $\ell=[g_{i-1}]_+$ y $h=[g_{i+1}]_+$. El precio simétrico de lo gastado y el crédito conservado son

$$
B_i=\min_{v\in\{0,\ell,h\}}\left((q-\tfrac12)v+p[\ell-v]_++w[h-v]_+\right),
\qquad W_i=qf-B_i.
$$

Fuera de las bajas libres ponemos $W_i=0$. Para todo $r\ge2$ y $t\ge1$,

$$
\boxed{(3r-1)(rtN-\sum_i a_i)+\sum_i W_i\ \le\ \sum_{i\in J}\delta_i.} \tag{5}
$$

En efecto, si una baja entrega $\lambda,\mu$ unidades a sus vecinas, entonces $\lambda+\mu\le q-1/2$, $\lambda\le p$ y $\mu\le w$. Para cada $v$ del mínimo, separar el precio $v$ de las dos tarifas acota $\lambda\ell+\mu h$ por el paréntesis. Tomar $v=\max(\ell,h)\le f$ da $W_i\ge f/2>0$. Cada alta ordinaria recibe exactamente su demanda, valorada a su propio precio $g$. Su importe es $b_i$. Al sumar se cancelan todos estos importes y quedan las ternas seleccionadas y los créditos exteriores. Las cadenas se separan entre posiciones no altas consecutivas. Una posición de saldo cero no es vecina de una alta. La versión periódica de (4) cubre el caso sin separación. En Lean, `Discharge.external` usa otra justificación del cierre, recorriendo vueltas enteras entre extremos no positivos y usando un denominador común $M$. Su función `keep` es $2MW_i$, con un desplazamiento cíclico de índices.

También se puede conservar el saldo **exacto**. Reemplazando $B_i$ por el importe realmente asignado $\lambda\ell+\mu h$ de (4), se obtiene $W_i^*\ge W_i$ y hay igualdad en (5) con $W_i^*$. En índices físicos, sea $D_i$ el doble del exceso de la alta ordinaria en $i+1$, o cero si no la hay. Sea $R_i=2u_i-1$ en las bajas libres y cero en las demás posiciones. Escribiendo $e_i=D_i-R_i$,

$$
C_i=\max(0,e_{i-2},e_{i-2}+e_{i-4}),\qquad
2\lambda=C_i,\qquad 2\mu=D_i-C_{i+2}.
$$

Al romperse una cadena, un hueco sin alta reinicia la cuenta por $C_i\le R_i$. En la fórmula local, si $D_{i-2}=0$ la cota $D_{i-4}\le R_{i-4}+R_{i-2}$ da lo mismo. La igualdad se obtiene sumando estos importes alrededor del ciclo. Los lemas `memory`, `accounting` y `cyclicService` verifican la memoria y la cancelación. El paso a la identidad global con $W_i^*$ se da aquí en papel. La desigualdad global (5) sí está verificada de extremo a extremo para la palabra escalar.

### Controles de alcance

* En la familia de seis capas $(2d,1,12,d-8,12,1)$ de la sexta nota, con $t=9,r\ge16$, los excesos son $(d+2,d+13,5,16,5,d+13)$. La única seleccionada aporta $r+7$. No hay altas ordinarias, luego $B_i=0$ en las bajas libres y $\sum W_i=(3r-1)d+r+7$. La igualdad en (5) recupera el superávit completo.
* Para la [palabra de 2446 capas](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/examples6.py) de $r=500,t=9$, las seleccionadas suman $-55\,728$, la reserva simétrica es $789\,000\,518/13$ y solo faltan $5180/13$ para el saldo exacto. El reparto orientado recupera esa diferencia.
* En el [periodo de 79 capas](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/check_612_arcs.py) de $r=16,t=10$, la contribución seleccionada es $234$. La reserva simétrica vale exactamente $187$. La resta da $47=3r-1$, el déficit de una unidad de anchura. Esto comprueba el signo y muestra por qué una cota universal para el reparto necesita información específica del multiplicador para decidir el signo final.

## 4. Tramos de cualquier longitud para nueve

En adelante $r\ge16,t=9$. La notación cambia a índices de la palabra original. En el corte $j$, justo antes de $a_{j+1}$, escribimos $A=a_{j+1}$, $B=a_j$, $S_j=A+B$ y $D_j=A-B$. En el corte final $j+n$ usamos $U=a_{j+n+1}$ y $V=a_{j+n}$. Escribimos

$$
E=\sum_{\nu=1}^n(a_{j+\nu}-9r),\qquad
G=26E-5(D_j-D_{j+n}).
$$

El coste $G$ se suma exactamente al yuxtaponer tramos, incluso si cambia la clase de la longitud módulo tres. Sean $\Delta=D_j-D_{j+n}$, $T=26(B+U)+5\Delta$ y $R=26(B+U)+10\Delta$. Ambas formas son a lo sumo $21(S_j+S_{j+n})$.

Un corte es pequeño cuando

$$
3S_j\le25r-50,\qquad 10S_j\le81r+109. \tag{6}
$$

De la tercera nota usamos `Cycle.forced`. Si la palabra es deficitaria, existe una ventana de anchuras $B,x,y,z,\ldots$ con $x=A$, $y=a_{j+2}$ y excesos $(p,q,w)$ en $x,y,z$ tal que

$$
p+q+w<27,\quad 3y\ge56r+56,\quad 10y>189r-90,\quad q\ge14.
$$

La última desigualdad usa `Seams.peak` en esa misma ventana. De $p\le11$ y $S_j=27r-9+p-y$ se deduce (6). No se selecciona una ventana distinta para cada desigualdad.

### Longitud $3k$

Para cualquier terna con anchuras $x,y,z$ y excesos $p,q,w$, las dos desigualdades de pares dan

$$
0<2rq-y,\qquad q(27r-9+q-y)\le(p+w)(2rq-y). \tag{7}
$$

Afirmamos que

$$
13y>120r+8\quad\Longrightarrow\quad 5(p+w)+16q\ge234. \tag{8}
$$

De fallar, tendríamos $q\le13$ y $5(p+w)\le233-16q$. Para $q\ge12$ esto implica $p+w\le q$, imposible por (7) pues $27r-9+q>2rq$. Para $q\le11$, sustituir la cota de $p+w$ y la cota estricta de $y$ en (7) exige

$$
(q-8)\big[(416q-3495)(r-16)+6721q-56153\big]<0.
$$

Es imposible para $q$ entero, mirando los lados de $8$. En el paso de tres posiciones los cortes satisfacen $A'=A+w-q,\ B'=B+q-p$. Así $G$ en ese paso es precisamente $5(p+w)+16q-234$. Si el coste total $G$ del tramo es negativo, algún centro $a_{j+3h+2}$ con $0\le h<k$ satisface $13a_{j+3h+2}\le120r+8$.

Definamos $P_i(k)=\sum_{v=0}^{k-1}u_{i+1+3v}$. La identidad de las ternas y el desplazamiento del origen dan

$$
P_i(k)=\sum_{\nu=0}^{3k-1}a_{i+\nu}-dk,\qquad
P_i(k)-P_{i+1}(k)=a_i-a_{i+3k}.
$$

Como $P_i(h)-h$ es no decreciente, para $0\le h\le k$ se tiene

$$
S_{j+3h}\le S_j+P_{j+2}(k)-k=8k+E+B+U.
$$

En el centro indicado, $S_{j+3h}\ge27r-8-a_{j+3h+2}$. Por tanto

$$
G<0\quad\Longrightarrow\quad 13(208k+T)>26(231r-112). \tag{9}
$$

### Longitud $3k+1$

Sea $p=u_{j+1}$. Al quitar las dos primeras anchuras y añadir $U$ se obtienen $3k$ posiciones. Así $P_{j+3}(k)=E-18r+9-p+B+U+9k\ge k$. Se sigue que

$$
G<0\quad\Longrightarrow\quad 208k+T>26(18r+p-9). \tag{10}
$$

### Longitud $3k-1$, con $k\ge1$

Sean $p=u_{j+1}, q=u_{j+2}$ y $h=k-1$. Los dos desplazamientos del origen dan

$$
P_{j+3}(h)=E-9r+B-p+9k,\qquad
P_{j+4}(h)=E-9r+U-q+9k.
$$

Para $0\le v\le h$, la anchura $a_{j+3+3v}$ está acotada por

$$
a_{j+3}+P_{j+4}(h)-h = E+8k+B+U-9r-p+1 .
$$

Si alguna excede $11r-9$, se obtiene la primera salida de (11). En caso contrario, para cada $v=1,\ldots,h$ las dos anchuras anteriores a $a_{j+3+3v}$ suman al menos $16r$. Sus excesos suman al menos diez. En efecto, si sumasen a lo sumo nueve, el mayor sería a lo sumo ocho y la desigualdad de pares limitaría la suma de anchuras a $2r$ veces el mayor exceso. Para alcanzar $16r$ los dos excesos tendrían que valer ocho por positividad de las anchuras. Resulta $P_{j+3}(h)+P_{j+4}(h)\ge10h$. Por tanto, si $G<0$,

$$
208k+T>26(20r+p-10)\qquad\text{o bien}\qquad
208k+R>26(18r+p+q-10). \tag{11}
$$

### Amortización entre cortes

Las tres alternativas implican para cualquier tramo de coste negativo

$$
78(231r-112)<13\big(208(n+1)+63(S_j+S_{j+n})\big).
$$

Si los extremos son pequeños, queda

$$
\boxed{52n>84r+305,\qquad 27040n>47502r-292942.} \tag{12}
$$

Para una palabra deficitaria empezamos en el corte pequeño que existe por (6). Al dar una vuelta la corrección de $G$ se cancela y el coste es negativo. Si hay un corte pequeño intermedio, una de las dos partes tiene coste negativo. La longitud disminuye estrictamente. Por ello existe un intervalo de coste negativo **entre cortes pequeños consecutivos** que cumple (12). Esta es la afirmación `escape`. Cualquier ciclo con cortes pequeños en el que todos los intervalos consecutivos violen al menos una de las desigualdades de (12) queda pagado, sin imponer un patrón a las ternas interiores.

## 5. Longitud mínima de una palabra deficitaria

Sea $y=a_{j+2}$ el centro elegido por `Cycle.forced`. Al recorrer el periodo completo, $S_j=27r-9+p-y$ y $T=R=26S_j$. Si $N=3k+1$, (10) implica $y<9r+8k$. Si $N=3k-1$, (11) da $y<7r+8k+1$ o $y<9r+8k+1-q$. Como $q\ge14$, en ambos tipos de periodo

$$
3y\le27r+8N-11.
$$

Junto con $3y\ge56r+56$ y $10y>189r-90$, esto da las dos cotas anunciadas, usando la integridad.

Queda $N=3k$. Para todo origen se cumple $P_i(k)<9k$ por déficit, luego

$$
a_i-a_{i+3h}=P_i(h)-P_{i+1}(h)<8k\qquad(0\le h\le k).
$$

Supongamos que alguna de las dos cotas anunciadas falla. Ninguna anchura $Y$ puede satisfacer $12Y\ge322r+70$. En efecto, $Y-8k>16r$ en cualquiera de los dos supuestos de longitud, para $r\ge16$. Todas las anchuras de esa fase superarían $16r$, de modo que los excesos de la fase serían al menos nueve, por (7). Esto contradice su suma.

Ahora vale la mejora local

$$
3y>26r+2,\quad 12y<322r+70
\quad\Longrightarrow\quad p+w+3q\ge45. \tag{13}
$$

En caso contrario $p+w\le44-3q$. Si $q=14$, necesariamente $p=w=1$ y (7) da $12y\ge322r+70$. Para $11\le q\le13$ se excluye $p+w\le q$ como en (8). Para $q\le10$, (7) y la primera cota estricta de (13) exigen

$$
(q-8)\big[(18q-143)(r-16)+291q-2299\big]<0,
$$

imposible para $q$ entero. Por tanto en cada fase hay un centro con $3y\le26r+2$, pues sumar (13) en una fase entera daría al menos $45k$ y las tres sumas de excesos son menores de $9k$. Por la oscilación, en el centro elegido al principio $3y\le26r+24k-1$. Esto contradice el fallo supuesto. Queda probado el teorema del periodo.

Por ejemplo, se excluyen todos los periodos hasta 66 en $r=16$, y hasta 2596 en $r=700$. No se presupone que el periodo dado sea mínimo. La prueba nunca recorre la lista de periodos.

## 6. Por qué no basta cambiar la pendiente

Se puede intentar cobrar $E-\alpha(D_j-D_{j+n})$ entre cualesquiera dos cortes pequeños. La aditividad haría suficiente que cada intervalo consecutivo tuviese coste no negativo. Demostramos que **ninguna pendiente constante**, incluso elegida para cada rango, satisface ese requisito para $r\ge16$.

El primer ejemplo es la palabra

$$
(2d,1,14,27r-21,14,1,2d).
$$

La terna interior tiene excesos $(3,16,3)$ y conteos laterales cinco. El central es a lo sumo $2r-5$ y las capas exteriores tienen conteo uno. Ambos cortes de suma quince son pequeños. La terna tiene $E=7$ y la caída de $D$ es $26$. De ahí $\alpha\le7/26$.

Para el segundo ejemplo tomamos

$$
k=\left\lfloor\frac{15r+16}{13}\right\rfloor,\quad b=13k-15r+9,\quad
B=6r-\lfloor b/2\rfloor,\quad C=6r-\lceil b/2\rceil.
$$

Se verifica $13\le b\le25$, $6r-13\le C\le B\le6r$ y $13k+B+C=27r-9$. Formamos una palabra cíclica concatenando estos tres segmentos, en el orden indicado.

1. $F(B)=(2d,B-15,8,27r-1-B,B)$.
2. Una anchura $1$ seguida, para $j=0,\ldots,k-1$, de las ternas $(X_j,Y_j,1)$ con $X_j=27r-9-B-13j$ y $Y_j=27r+4-X_j$.
3. $F(C)$ leído en orden inverso.

Los excesos de la sección central son $1$ seguido de $k$ copias de $(14,14,1)$. En efecto, $Y_j+X_{j+1}=27r-9$, $X_0+B=27r-9$ y $Y_{k-1}+C=27r-9$. Los tres últimos excesos de $F(B)$ son $(1,16,9)$ y los del otro flanco se invierten. Se verifican todos los contactos, incluidos los empalmes.

* Las anchuras $2d$ y las inmediatas a ellas tienen conteo uno. Las anchuras vecinas de cada $1$ en el tramo central tienen conteo a lo sumo $2r-1$. Para la pareja $(X_j,Y_j)$ se usa $X_j,Y_j\ge6r$ y $X_j+Y_j=27r+4\le28r$. Con excesos iguales basta esta última suma para cubrir la contribución mutua.
* En el flanco, sea $Y=27r-1-B$ y sean $m=\lceil B/9\rceil$, $n=\lceil Y/16\rceil$. Se tiene $7m\le5r+1$, por $9m\le6r+8$ e integridad. Se tiene también $n\le2r-8$. El único contacto restante es el de $B$ con $Y$. La primera desigualdad da $B+Y\le9m+16(2r-m)$. Si $m+n\le2r$, ambos términos se anulan. Si $m+n>2r$, entonces $9m+16(2r-m)\le16n+9(2r-n)$, lo que prueba también el otro lado. El argumento vale también para el flanco de $C$.

El tramo central, de longitud $3k+1$, empieza y termina en cortes pequeños $(1,B)$ y $(C,1)$ en el orden $(A,B)$. Su superávit es $E=5k+1-9r$ y

$$
26E+7(B+C-2)=3b-78<0.
$$

Como $B+C>2$, exigir el pago de este tramo requiere $\alpha>7/26$. Si contiene cortes pequeños intermedios, por aditividad al menos un intervalo consecutivo falla igualmente. Incluso hay ternas deficitarias de excesos $(1,16,9)$ y su reflejo inmediatamente a los lados del tramo. Los acolchados $2d$ pagan holgadamente el conjunto. Se refuta un criterio local concreto. Ninguna de estas palabras refuta la cota de diámetro.

El ejemplo exterior explica el problema al volver a (5). Un enlace largo puede necesitar saldo de tramos contiguos aun con los contactos exactos. El importe del enlace en la contabilidad de anchuras y la reserva de las bajas en la contabilidad de $b_i$ tienen escalas diferentes. No se pueden sumar como dos recursos independientes.

## 7. Un efecto aritmético en rango doce

Esta sección es independiente del argumento de nueve. Para un conector estacionario con separador de anchura $s$ y exceso uno, seguido por $k$ ternas de excesos $(q,q,1)$ cuya última anchura siempre es $s$, sean $B,C$ las anchuras exteriores. Por las ecuaciones de las ternas,

$$
(q-1)k=d+1-s-B-C,\qquad E=k(q-t)+s-rt.
$$

Eliminando $k$,

$$
(q-1)E=t(2q-3t+1)r-(t-1)(q-t)+(t-1)s-(q-t)(B+C).
$$

En presencia de una terna de ese tipo los pares fuerzan $2q\ge3t$ por `NineArc.flat` de la primera nota. Para el menor $q$ permitido el coeficiente de $r$ pasa de $18$ a $10$ y a $22$ al pasar por $t=9,10,11$. Este cambio es propio del enlace y no presupone monotonía de la clasificación.

### El patrón de nueve ternas

Tomemos $t=10,\ r=12$. Consideremos arcos con excesos centrales

$$
(16,17,17,18,17,18,17,17,16),
$$

con separadores de anchura cinco y exceso uno. Entre los arcos pueden aparecer $k\ge0$ ternas estacionarias de excesos $(15,15,1)$ por enlace. Si $x,f$ son las anchuras primera y última del arco y $x'$ la primera del siguiente, entonces

$$
f+x'+14(k+1)=360,\qquad E_{\rm bloque}=63+5k+5-120=5k-52.
$$

El bloque cuenta el arco, su separador final y el enlace hasta el arco siguiente. Se puede cambiar $k$ en cada enlace.

Usamos las seis exclusiones anteriores de [NineArc](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes/NineArc.lean). Ordenados los extremos de mayor a menor, no pueden dominar coordenada a coordenada ninguno de los pares

$$
(101,98),\ (104,93),\ (109,85),\ (117,71),\ (131,42),\ (160,1).
$$

Es la única parte de esta sección que recurre a certificados locales publicados. No se han generado otros nuevos. Resulta $x+f\le200$. Se obtiene además

$$
x\equiv6\pmod {14}\ \Longrightarrow\ x+f\le198,\qquad
x\equiv7\pmod {14}\ \Longrightarrow\ x+f\le199. \tag{14}
$$

En efecto, si $x+f\ge199$, el mayor extremo pertenece a $[100,100]$, $[102,103]$, $[107,108]$, $[115,116]$, $[129,130]$ o $[158,159]$, por los seis límites. El menor está acotado por el complemento a $199$ y a $200$ y por los mismos límites. Ninguno tiene resto seis. Si la suma vale $200$, el mayor solo puede ser $100,103,108,116,130,159$. Ninguno de los dos extremos tiene entonces resto siete.

Escribamos $e=200-x-f$. Introducimos el representante

$$
\phi(x)=\begin{cases}-1 & x\equiv6\pmod{14},\\ x\bmod7 &\text{en otro caso}.\end{cases}
$$

La congruencia del enlace da $x'-x\equiv e-1\pmod7$. Afirmamos que $e\ge1+\phi(x')-\phi(x)$. Si fallara, la diferencia a favor del segundo miembro sería al menos siete. Como $-1\le\phi\le6$, tendríamos $e\le1$. Por (14) se excluye $\phi(x)=-1$. Quedan necesariamente $e=0,\phi(x)=0,\phi(x')=6$. Esto implica $x'\equiv13\pmod{14}$ y $x'-x\equiv6\pmod{14}$, de donde $x\equiv7\pmod{14}$, contradicción.

Finalmente, para $H(x)=x-\phi(x)$,

$$
14 E_{\rm bloque}=2+5e+5(x-x')\ge7+5(H(x)-H(x')).
$$

En un ciclo de $m$ arcos el superávit total de anchuras es **al menos $\lceil m/2\rceil$**. La cota por el coste local sin la corrección era $\lceil m/7\rceil$. Se permite toda mezcla de longitudes de enlace compatible con las hipótesis. El nuevo argumento desde las seis exclusiones es aritmético y está formalizado en `Pattern12.lean`.

El mismo patrón admite coste local $-8$ en los ejemplos de rangos 11 y 13 de la primera nota. La mejora para rango doce explica una incompatibilidad adicional en el cierre. No excluye otros patrones ni otras anchuras de separador, y no ofrece una demostración de todas las excepciones de $t=10$.

## 8. Verificación, procedencia y trabajo pendiente

El paquete incluye 25 módulos de pruebas, `Audit8.lean` con 49 consultas de axiomas, controles enteros y racionales y las salidas de referencia. Los módulos anteriores de `Seams` a `Cycle` se incluyen para la deducción independiente del centro forzado. `HalfCore` adapta las partes necesarias de la sexta nota, sin la hipótesis de grado. `Pattern12` conserva la parte de `NineArc` hasta `action` para reutilizar los seis límites originales. Se verifica con Lean 4.37.1 y `Std`. La auditoría de las declaraciones consultadas solo usa `propext`, `Classical.choice` y `Quot.sound`.

* `StrictBlocks`, `Halves`, `Allocation`, `Credit`, `Tariff` y `External` prueban (2), (3), la no duplicación y (5) desde los contactos. `Memory` demuestra (4) y la identidad de servicio. La extensión al crédito orientado $W_i^*$ sobre la palabra completa se explica en la sección 3.
* `ArcPrice`, `Residues`, `Gaps` y `PeriodBound` prueban las reglas de tramos y las cotas del periodo. `Joint` reúne las tres condiciones necesarias para una **misma** palabra deficitaria. La cota de periodo, el hueco y la insuficiencia de la reserva simétrica deben darse a la vez.
* `Connectors` verifica los límites de los parámetros, los contactos locales indicados y la contradicción de coeficientes tras eliminar denominadores positivos. El ensamblaje de las familias cíclicas y la conclusión para toda pendiente real se dan en papel. `controls8.py` comprueba instancias completas con cierre y las dos palabras históricas. Sus resultados no son hipótesis de las demostraciones.
* `Pattern12` comprueba el resultado condicional de la sección 7 desde `NineArc.Arc` y las ecuaciones de enlace. La traducción del patrón físico a esas hipótesis es la de la primera nota. Este archivo es independiente de `Joint`.

Desde la carpeta descomprimida, con Lean 4.37.1 y Python 3 disponibles, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce8.sh
```

El script compila en una carpeta temporal limpia y compara la auditoría y los controles. No necesita red, tablas de rangos, superficies ni la compilación global. Para la clasificación con los certificados previos véase el [informe v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md).

La cuestión pendiente para nueve es el **saldo conjunto** de los intervalos largos que escapan a (12) con sus tramos adyacentes. Las dos familias de la sección 6 muestran por qué fijar una pendiente independiente del estado no sirve. (4) permite conservar el reparto de las dos últimas parejas al cambiar de tramo. Aún falta una desigualdad que conecte ese reparto con el coste de los tramos largos sin volver a descontar el mismo recurso. No se ha eliminado la dependencia de certificados para la clasificación general ni se ha vuelto a ejecutar la compilación histórica.
