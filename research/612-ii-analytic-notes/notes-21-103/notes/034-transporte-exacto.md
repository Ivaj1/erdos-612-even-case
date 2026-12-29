# Erdős 612(ii) · Transporte exacto entre ventanas y veinticinco posibilidades por terna

**Ivaj · Nota XXXIV.** Investigación y redacción asistidas por IA. La equivalencia previa de Ivaj entre grafos y palabras se cita como en XXXII. La nueva prueba parte de las condiciones escalares. Las fórmulas y el ensamblaje se comprueban con Lean 4.37.1. Ningún resultado requiere la clasificación computacional ni su inventario de certificados.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 34`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 34 --export nota-34` y entre en `nota-34`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Enunciado

Sean $r\ge2$, $t\ge1$ enteros, $d=t(3r-1)$. En una palabra cíclica de periodo $n\ge1$ ponemos $1\le a_i\le2d$ enteros, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $k_i=\lceil a_i/u_i\rceil$. Se exigen
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Escribimos $C(r,t)$ si existe una palabra de saldo $\sum_i(a_i-rt)<0$. Los dos vecinos se cuentan con multiplicidad. La reducción de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica $C(r,t)$ con el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ para grafos finitos simples conexos sin $K_{2r+1}$ de grado mínimo igual a $d$.

Utilizamos ventanas $T=(A,B,C,D,E)$, donde la letra $C$ en una ventana indica la anchura central. Los cinco valores están entre 1 y $2d$. Los excesos
$$
 p=A+B+C-d,\qquad q=B+C+D-d,\qquad w=C+D+E-d
$$
deben ser positivos. Una ventana es **localmente válida** si admite algún entero $1\le m\le2r$ que cumpla
$$
 \begin{aligned}
 C&\le mq,& C+B&\le mq+(2r-m)p,\\
 C+D&\le mq+(2r-m)w,& C+B+D&\le mq+(2r-m)(p+w).
 \end{aligned}\tag{1}
$$
No se exige aquí que $m$ sea el techo efectivo. Por `Boxes.exactRelax` de XXXII, el sistema simultáneo en todos los centros de un ciclo equivale a los contactos enteros. La distinción entre una ventana local y todos los contactos de una palabra es importante.

Una ventana es **mínima** si es localmente válida y no se puede disminuir ninguna de las dos anchuras $A,E$ manteniendo la otra fija y la terna $B,C,D$ intacta. Por monotonía esto equivale a minimalidad en el orden producto. Para $V=(A',B',C',D',E')$ ponemos
$$
 \tau(x)=2[x]_++[-x]_+,\quad
 J(T,V)=3[A'-B]_++\tau(B'-C)+\tau(D-C')+3[E-D']_+.
$$

**Teorema de transporte.** Son equivalentes

1. $C(r,t)$.
2. Hay una sucesión cíclica no vacía de ventanas mínimas, sin exigir igualdad de las coordenadas comunes, que cumple
$$
 \boxed{\sum_i(q_i-t+J(T_i,T_{i+1}))<0.}\tag{2}
$$
3. No existe una función entera $H$ de las ventanas mínimas tal que para cualesquiera dos de ellas
$$
 \boxed{H(V)-H(T)\le q_T-t+J(T,V).}\tag{3}
$$

Cuando existe $H$ se puede imponer $-36d\le H\le0$. Para cada terna central fija, las ventanas mínimas tienen un índice entero inyectivo que empieza en cero y usa a lo sumo
$$
 \begin{cases}
  1 & (2r-1)q\ge d,\\
  2q-1 & (2r-1)q<d .
 \end{cases}\tag{4}
$$
En particular, para $t=9,\ r\ge16$ bastan **25 índices por terna**. Esta cota es óptima para todo $r\ge141$. Para $(12,10)$ bastan 29. El número de ternas todavía depende de $d$. El teorema resuelve cómo expresar exactamente el transporte a través de todos los empalmes. No demuestra la existencia de los precios (3) en los rangos positivos.

## 2. Unión de ventanas sin coincidencia de los extremos

Sea $X_T=(A,B,C,D)$, $Y_T=(B,C,D,E)$ y
$$
 N(X,Y)=\sum_{j=1}^4[X_j-Y_j]_+,\qquad
 M(T,V)=E-rt+N(X_V,Y_T).
$$
La función $N$ satisface la desigualdad triangular dirigida. Para una sucesión periódica de ventanas localmente válidas formamos la anchura
$$
 a_i=\max(A_i,B_{i-1},C_{i-2},D_{i-3},E_{i-4}).
$$
Esta fórmula vale también en periodos menores que cinco. Cada ventana real domina a la propuesta. Las cuatro desigualdades de (1) se mantienen con los mismos testigos. En efecto, $q$ aumenta por toda la variación de $B,C,D$, $m\ge1$ y los términos de los excesos laterales tienen coeficiente no negativo. Las anchuras reales siguen dentro de la caja. El periodo por tanto satisface los contactos efectivos.

En cada columna se empieza por $E_{i-4}$ y se pagan solo los aumentos de la sucesión $E_{i-4},D_{i-3},C_{i-2},B_{i-1},A_i$. Se cubre el máximo. La suma cíclica da
$$
 \sum (a_i-rt)\le \sum M(T_i,T_{i+1}).
$$
Cada una de las cuatro diferencias en un empalme se cobra una sola vez. En la otra dirección, las ventanas reales de una palabra se solapan exactamente, luego los cargos $N$ son cero.

Para $\Phi(T)=B+2C+3D$ la identidad exacta es
$$
 3M(T,V)=q_T-t+J(T,V)+\Phi(V)-\Phi(T).\tag{5}
$$
Se comprueba con $3[x]_+=\tau(x)+x=\tau(-x)+2x$ y $[D'-E]_+=D'-E+[E-D']_+$. La última diferencia de (5) se cancela en toda vuelta.

Por descenso entero se puede reducir $A,E$ hasta una pareja mínima, sin cambiar $B,C,D$. En el cargo $J$ la letra $A$ solo aparece en la entrada y $E$ solo en la salida. Las reducciones simultáneas nunca aumentan ningún cargo. De aquí resulta la equivalencia entre las dos primeras afirmaciones, incluso con patrones mezclados y empalmes arbitrarios. Al partir de una palabra física, las ventanas reducidas conservan todos los cargos $J$ iguales a cero. También se recupera la misma palabra al tomar los máximos, porque las tres anchuras centrales no se tocaron.

## 3. Una función de cuatro coordenadas con incrementos cero o uno

Suponemos que ningún ciclo tiene saldo negativo. Para $X\in\mathbb Z^4$ consideramos como ofertas el valor cero y todas las cantidades
$$
 \sum_{i=0}^{n-1}M(T_i,T_{i+1})+E_n-rt+N(X,Y_{T_n})
$$
para cadenas no vacías de ventanas localmente válidas, con $n\ge0$. Cerrando cada cadena sobre el inicio y usando $N(X_{T_0},Y_{T_n})\le8d$ se obtiene que las ofertas valen al menos $-8d$. Al ser enteras hay un mínimo $P(X)$. Se tiene
$$
 -8d\le P(X)\le0,\quad P(X)-P(Y)\le N(X,Y),\quad
 P(Y_T)-P(X_T)\le E-rt.\tag{6}
$$
La primera comparación entre dos precios viene de la desigualdad triangular y la segunda de añadir $T$ al final de una cadena óptima para $X_T$, empezando una cadena si se utilizó la oferta cero. Cuando se sube una coordenada en una unidad, el incremento de $P$ es cero o uno. En particular esta propiedad es necesaria en el sentido de que siempre existe una elección del precio con dicha propiedad.

Por (5) y (6) se puede tomar
$$
 H(T)=3P(X_T)-\Phi(T).
$$
Entonces (3) se cumple y $-36d\le H(T)\le0$. Recíprocamente cualquier solución de (3) impide (2) al sumar alrededor de la vuelta. Se prueba así la tercera equivalencia sin apelar a un listado de ciclos.

### Versión antisimétrica

Con $X^*$ la inversión de las cuatro coordenadas, $F(X)=P(X)-P(X^*)$ cumple $F(X^*)=-F(X)$ y
$$
 |F(X)-F(Y)|\le\|X-Y\|_1,\qquad
 \boxed{A+F(A,B,C,D)+E+F(E,D,C,B)\ge2rt.}\tag{7}
$$
Para (7) se utilizan (6) en $T$ y en su inversión. En particular $F(a,b,b,a)=0$ y $|F(X)|\le |X_1-X_4|+|X_2-X_3|$. Con $B,C,D$ fijos, $A+F(A,B,C,D)$ tiene incrementos enteros entre cero y dos. Basta exigir (7) en los extremos mínimos. Si se parte de tal función $F$, se recuperan las dos desigualdades de comparación de (6) usando
$$
 P_1(X)=\left\lfloor\frac{F(X)+\sum_jX_j}{2}\right\rfloor .
$$
En efecto $N(X,Y)-N(Y,X)=\sum_j(X_j-Y_j)$ y el lado derecho de cada cota es entero. Para este sentido no se necesita que $P_1$ tenga el mismo rango de valores que $P$.

## 4. Reducción de la pareja de extremos

Fijamos $B,C,D$ y $q=B+C+D-d\ge1$. Sea
$$
 L=d-(2r-1)q.
$$
Los extremos son $A=D+p-q$, $E=B+w-q$. Retenemos siempre $p,w\ge1$ y $1\le A,E\le2d$.

Si $L\le0$ sirve $m=2r$ en (1). La pareja mínima única es entonces
$$
 p=\max(1,q+1-D),\qquad w=\max(1,q+1-B).
$$
Las dos anchuras correspondientes están en la caja, pues $D,B\le2d$ y $q\ge1$.

Si $L>0$ escribimos $j=2r-m$. En (1) no sirve $j=0$. El sistema queda exactamente
$$
 1\le j\le N=\left\lfloor\frac{B+D-L}{q}\right\rfloor,\qquad
 L-D\le j(p-q),\qquad L-B\le j(w-q),\qquad L\le j(p+w-q).\tag{8}
$$
En efecto, $B+D-L=2rq-C$ y por tanto $N\le2r-1$. Si $N<1$ la terna no tiene continuación. En otro caso (8) obliga a $p+w>q$ y a $(2r-1)(p+w)\ge d$.

### Dos lados

Pongamos $d_X=\min(q-1,[X-L]_+)$. Si $p<q$, en (8) se exige $q-p\le d_D$. En cada valor de $p$ solo puede haber una pareja mínima, pues dos parejas con el mismo $p$ son comparables. En las parejas restantes con $w<q$ se tiene $q-w\le d_B$ y a lo sumo una por cada valor de $w$.

Hay una fórmula corta para el primer lado. Si $p<q$ sea
$$
 M=\min\left(N,\left\lfloor\frac{D-L}{q-p}\right\rfloor\right).
$$
Basta tomar los valores que caen en $[1,M]$ de
$$
 j=M,\quad j=\lfloor B/p\rfloor,\quad j=\lceil B/p\rceil,
$$
y considerar
$$
 w=\max\left(1,\ q+\max\left(\left\lceil\frac{L-B}{j}\right\rceil,
        \left\lceil\frac Lj\right\rceil-p\right)\right).\tag{9}
$$
En efecto, si $w\ge q$ se puede subir $j$ hasta $M$ sin perder (8). Si $w<q$ y $jp\le B$, la última desigualdad implica la de $w$ y se puede subir $j$ hasta $\min(M,\lfloor B/p\rfloor)$. Si $w<q$ y $jp>B$, la de $w$ implica la última y se puede bajar $j$ hasta $\lceil B/p\rceil$. Con ese $j$, (9) conserva las condiciones de (8) y también la positividad de la anchura $B+w-q$, pues $j\ge1$ y $L>0$. La minimalidad obliga a la igualdad en (9) para alguna de las tres elecciones. Se comprueba la cota superior de anchura y se descartan las parejas dominadas. El otro lado se obtiene por inversión.

### Centro y cuenta conjunta

Cuando $p,w\ge q$, podemos llevar $j$ hasta $N$ en todas las condiciones. Definimos
$$
 a=\lceil L/N\rceil,\qquad b_X=\max(0,\lceil(L-X)/N\rceil),\qquad
 g=[a-q-b_D-b_B]_+ .
$$
La región se escribe
$$
 p\ge q+b_D,\quad w\ge q+b_B,\quad p+w\ge 2q+b_D+b_B+g.
$$
En una pareja mínima la última desigualdad se cumple con igualdad. En caso contrario, se podría disminuir una de las dos coordenadas respetando las cotas inferiores. Los candidatos se indexan por $p-q-b_D=0,\ldots,g$.

Asignamos intervalos consecutivos de índices. Para $p<q$ se usa $q-p-1$, para $p\ge q>w$ se usa $d_D+q-w-1$ y en el centro $d_D+d_B+p-q-b_D$. De esta forma hay como máximo $d_D+d_B+g+1$ índices. Si $g=0$, esto es a lo sumo $2q-1$.

**Si $g>0$, la cota conjunta baja a $q$.** En efecto,
$$
 d_X\le X-L+Nb_X,\qquad B+D-L<(N+1)q,\qquad
 N(q+b_D+b_B+g-1)<L.
$$
Como todas las cantidades son enteras se deduce
$$
 d_D+d_B\le q-2-N(g-1),\qquad
 d_D+d_B+g+1\le q-(N-1)(g-1)\le q.
$$
Esto prueba (4), incluyendo los casos frontera. Se trata de una cuenta de parejas mínimas posibles para una terna. La prueba no presupone que todas se puedan realizar sin coste adicional en cualquier palabra física.

## 5. Optimalidad para nueve

En $r\ge16$, $t=9$, la condición $L>0$ obliga a $q\le13$. Por tanto $2q-1\le25$. Para $r\ge141$ usamos
$$
 q=13,\qquad B=D=r+16,\qquad C=25r-28,\qquad L=r+4.
$$
Una de las veinticinco parejas es $(13,13)$, con $j=\lceil L/13\rceil$. Si se disminuye una coordenada sin subir la otra, se tendría $j\le12$ por (8) y $p+w-13\le12$, lo que implicaría $L\le144$. Es imposible.

Para $s=1,\ldots,12$ tomamos
$$
 j_s=\lfloor12/s\rfloor,\qquad (p,w)=\big(13-s,\ s+\lceil L/j_s\rceil\big)
$$
y añadimos las doce parejas invertidas. Las fórmulas respetan las anchuras y $w>13$. En (8) se usan $j_ss\le12$ y $13j_s\le156\le L+24$. Para cualquier pareja dominada por la propuesta se requiere $j\le j_s$ y entonces $p+w\ge13+\lceil L/j_s\rceil$. La pareja propuesta ya tiene exactamente esa suma, luego es mínima. El código recorre todos los enteros de 0 a 24. El umbral 141 es suficiente para este ejemplo.

Para $r=12,t=10$ se obtiene $L=350-23q$, de donde $q\le15$ si $L>0$. La cota de 29 se sigue sin ningún inventario de palabras. No se afirma su optimalidad.

## 6. Controles y reproducción

En una extracción limpia con Python 3 y Lean 4.37.1 en la ruta se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce39.sh
```

El paquete contiene seis dependencias, catorce módulos nuevos y 84 consultas de axiomas. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. La demostración no utiliza búsquedas de periodos.

* `TileBase`, `TileSeam`, `TileEnd` y `TileDual` comprueban los contactos, el máximo de columnas, los costes de cadenas y la existencia del precio entero.
* `TileMirror` da (7). `TileLoad`, `TileRound`, `TileCount`, `TileIndex`, `TileTight` y `TileChoice` demuestran (4), (8), los índices, su optimalidad en nueve y la fórmula de los lados.
* `TileFinal` prueba la reducción de (7) a extremos mínimos. `TileBill` y `TilePrice` contienen `E612.Fold.compressed`, `priceIff` y `labels`. Incluyen las sucesiones arbitrarias, los dos sentidos de (2), la cancelación en el ciclo y el uso de un precio indexado por $(B,C,D,\mathrm{índice})$.

Los controles independientes `controls39.py` comparan dos formas de obtener las parejas mínimas en los ejemplos y reconstruyen las cinco palabras negativas de XXXII con $t=10$. En cada una se obtiene $\sum(q-t)=-3$, $\sum J=0$ y saldo físico $-1$. Al reordenar las ventanas del rango diez, tomando primero los índices pares y luego los impares, la suma central sigue en $-3$, mientras que $\sum J=77184$.

Es indispensable el término de empalme. Para $r=16,t=9$ se puede tomar una sola ventana mínima $(147,143,144,144,146)$, con $(p,q,w)=(11,8,11)$. Repetirla sin cargo daría $q-t=-1$, pero en el enlace consigo misma se tiene $J=19$. La palabra obtenida por máximos es la constante de anchura 147, con saldo positivo. Este caso muestra además que la operación de máximos puede dejar holgura.

**Alcance.** El criterio sirve para todos los parámetros y las mezclas de ventanas. Para probar positividad en nueve desde $r=16$ queda construir una familia de funciones que cumpla (3) o (7) para todas las ternas y todos los índices indicados, o demostrar de otra manera que (2) es imposible. Definir el precio por un mínimo de caminos sin probar previamente su acotación sería circular. La nota deja abierta la clasificación analítica completa.
