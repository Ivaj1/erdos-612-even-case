# Erdős 612(ii) · Tres proyecciones y reordenamiento con contactos exactos

**Ivaj · Nota LXXXII.** Asistencia de IA en investigación, exploración, formalización y redacción. Se usan el modelo de LXVII, la reserva de LXXVIII y la idea de proyección de XLIII. Ninguna prueba de esta nota utiliza el inventario v30 ni comparaciones externas de polígonos.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 82`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 82 --export nota-82` y entre en `nota-82`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y alcance

Para $t=9$, $r\ge16$ se construye un potencial algebraico que paga todas las ventanas de saldo no negativo y recupera una fracción
$$
 \boxed{\gamma=5187/15625=0.331968}
$$
de cada pérdida en la mitad superior. La cota es exacta para esta función, incluso en tramos de longitud arbitraria. Se determina también una forma normal de seis bloques para las mezclas de tres ternas de saldo cero o uno y se identifican sus condiciones de empalme. Una obstrucción cuantitativa explica por qué las pendientes de un precio completo deben cambiar según el corte. Sigue pendiente compensar el resto de las pérdidas junto con los extremos y el cruce.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos en cortes $(x,L)$ con coordenadas enteras positivas y
$$
 x+L\le14r-9,\quad 2x+L\le27r-9,\quad x+2L\le27r-9.
$$
Un paso con excesos positivos $(p,q,w)$ tiene centro $y>0$ y corte de salida $(R,z)$ en el mismo sector. Se requiere
$$
 \alpha=q-w,\quad \beta=q-p,\quad m=p+q+w-27,\quad
 R=x-\alpha,\quad z=L+\beta,\quad y=27r-9+q-x-z,
$$
$$
 qx\le p(2rq-y),\qquad qz\le w(2rq-y).
$$
El modelo de ventanas exige además los contactos. Para una anchura $X$ y exceso $u$ ponemos $i=\lceil X/u\rceil$. Se requiere $i\le2r$ y
$$
 X+\sum_{(Y,v)}[Y-(2r-i)v]_+\le iu .
$$
En una ventana se exigen los dos vecinos en $y$ y solo el vecino $y$ en cada una de las capas $x,z$. En la palabra se exigen ambos vecinos en cada capa. Llamamos superior al camino si $L\le x$ en cada corte. La extracción de ventanas y caminos a partir de palabras está en `Bank.full` y `Bank.path`.

## 2. Un orden que admite todas las mezclas de tres ternas

Escribimos $H=(13,14,1)$, $N=(12,14,1)$, $G=(14,13,1)$ y
$$
 C_H(x,L):\quad x\le13(r-4+L),\qquad
 C_N(x,L):\quad 2\lceil x/12\rceil\le r-3+L.
$$
Para $H,N$ tomamos respectivamente $u=1,0$. Desde un corte superior son necesarias y suficientes las condiciones
$$
 C_{H\text{ o }N}(x,L),\qquad L+2-u\le x-13,\qquad
 13(L+2-u)\le x+r-5 .
$$
La salida es $(x-13,L+2-u)$. Para $G$ la salida es $(x-12,L-1)$ y las dos condiciones exactas son
$$
 x+14L\ge14r+70,\qquad x-12L\ge r-8 .
$$
En los dos primeros casos se despeja el contacto de $x$ y en el tercero el contacto central. La última capa, de exceso uno, carece de holgura. En la dirección recíproca se sustituye en los tres contactos el techo de la anchura dividida por el exceso. Los detalles de enteros están en `CoralGate` y `CoralTurn`.

Sea $D(x,L;h,n)$ la condición siguiente. El corte está en el sector, $h,n\ge0$, $14h+15n\le x-L$, y se cumplen
$$
 \begin{aligned}
 h+n>0&\ \Longrightarrow\ C_H(x,L),\quad 13L+26h+39n\le x+r+8,\\
 n>0&\ \Longrightarrow\ C_N(x-13h,L+h).
 \end{aligned}
$$
En la primera línea se exigen las dos conclusiones cuando $h+n>0$. Esta condición equivale a la existencia de una mezcla superior de $h$ letras $H$ y $n$ letras $N$. El límite de salida solo se endurece, la primera $N$ encuentra las mejores condiciones si la preceden todas las $H$, y $C_N$ implica $C_H$. Por inducción se obtiene el orden $H^hN^n$.

Si hay $g>0$ letras $G$, existe alguna mezcla si y solo si hay enteros $0\le a\le h$, $0\le b\le n$, $0\le c<g$ con $C_H(x,L)$ y
$$
 \begin{aligned}
 x-12L&\ge r-8+25a+37b,\\
 x+14L+a+15b&\ge14r+70+26(g-1),\\
 c>0&\ \Longrightarrow\ x+14L+a\ge14r+70+26(c-1),\\
 b>0&\ \Longrightarrow\ C_N(x-13a-12c,L+a-c),\\
 &D(x-13a-12g-13b,L+a-g+2b;h-a,n-b).
 \end{aligned}
$$
En efecto, $a,b$ cuentan las letras $H,N$ antes de la última $G$. Antes de la primera de esas $N$ hay $c$ letras $G$, con $c=0$ permitido si no hay $N$ allí. Las $G$ conservan $x-12L$ y consumen 26 unidades de $x+14L$. Las $H$ y $N$ consumen respectivamente 25 y 37 de la primera cantidad y añaden 1 y 15 a la segunda. Esto da las restricciones en la última $G$ y en la última $G$ anterior a la primera $N$. Adelantar las $H$ hasta el comienzo solo facilita el primer $C_N$. Recíprocamente, las restricciones dan por sustitución los seis tramos
$$
 \boxed{H^aG^cN^bG^{g-c}H^{h-a}N^{n-b}.} \tag{1}
$$
`Coral.mix_iff` y `Coral.normal` verifican las dos direcciones. `Coral.packed_iff` reemplaza cualquier número de tramos de estas tres ternas, separados por pasos de otros tipos, en un camino superior de ventanas. Conserva los extremos, el saldo total y la suma de pérdidas. El saldo del tramo es $h+g$ y la caída de $2x+13L$ es $13h+37g$.

### Contactos de empalme

Supongamos que la capa $L$ tiene exceso uno y satisface el contacto unilateral con su vecino anterior. El contacto completo equivale a $x\le(2r-L)p$. Para las tres ternas, en presencia de las condiciones de ventana, esto equivale a
$$
 x+13L\le26r. \tag{2}
$$
Para $H$ es inmediato. Para $N$ se deduce $L\le r-7$ de las dos cotas sobre $x$. Para $G$ las desigualdades del sector y $x-12L\ge r-8$ dan $L\le r-1$. En los dos últimos casos se satisfacen ambas desigualdades. La expresión del lado izquierdo de (2) cambia en $0,13,-25$ respectivamente. En $N$ la cota $L\le r-7$ y $x\le6(r-3+L)$ absorben las 13 unidades. Así (2) se conserva. Además $\lceil x/p\rceil\le2r-L$, con lo que incorporar el vecino $L$ al contacto de $x$ no añade ningún término positivo.

Esto permite conservar la primera ventana de un tramo real y ordenar el resto según (1). En la entrada del resto se tiene (2) por el contacto original. La última capa del tramo mantiene su anchura y exceso uno. Su vecino siguiente de anchura $A$ y exceso $u$ cumple $A\le(2r-B)u$ por el contacto original en esa última capa de anchura $B$. Por tanto ambos empalmes son posibles. Las identidades de sumas de tres anchuras se conservan porque los cortes coinciden y cada ventana satisface sus tres sumas. Los resultados `seam`, `fit`, `boundary` y `joinRight` verifican en Lean las condiciones de borde y la secuencia ordenada con contactos. La sustitución de un tramo en la palabra periódica se argumenta aquí en papel. No se presupone que otras permutaciones de ventanas arbitrarias preserven esos contactos.

## 3. Una condición de curvatura para cualquier precio

Sea $P$ un precio racional en los cortes enteros que satisface $2P\le-j$ a la entrada de todo corte superior, $P(A,A)\ge0$ y $P(R,z)-P(x,L)\le m$ en toda ventana superior. Aquí $j$ es `Reef.tag` de LXXVIII. El primer resultado de esta sección obliga a un cambio de pendiente de tamaño independiente del rango.

Tomemos $r=165k+e$, $k\ge20$, $0\le e\le2k$. Esto incluye todos los $r\ge13530$, tomando el cociente y el resto por 165. Sean
$$
 x=1910k+14e-3,\qquad z=159k+e-3,\qquad n=62k+e.
$$
Desde $(2222k+14e-3,11k-e-3)$ se llega a $(x,z-2n)$ mediante $24k$ letras $H$. El corte inicial tiene $2A+B=27r-9$ y $j\ge6$ por la cota superior de reserva de LXXVIII. Desde $(x-13n,z)$ se llega a la diagonal en $511k+e-3$ mediante los tramos
$$
 (11,14,2)^{10k}(8,16,2)^{5k}(10,14,3)^{9k}
 (7,16,3)^{9k}(6,16,4)^{11k}(5,16,5)^{5k}.
$$
Los exponentes indican repeticiones. El saldo del segundo camino es $-30k$. Se comprueban las ventanas parametrizando cada tramo por su índice entero. Las familias son caminos del modelo auxiliar. El enlace por $N^n$ entre los dos caminos falla ya en la primera letra, pero sí existe una ventana $N$ desde $(x,z-2)$.

Por tanto, con $D_i=P(x-13i,z)-P(x,z-2i)$,
$$
 D_1\le0,\qquad D_n\ge6k+3 .
$$
Como $n\le64k$, existe $1\le i<n$ con $D_{i+1}-D_i>3/32$. Alguna de las dos cantidades
$$
 P(x-13(i+1),z)-P(x-13i,z),\qquad
 P(x,z-2i)-P(x,z-2(i+1))
$$
supera en más de $3/64$ su valor para $i=0$. Esto excluye en particular un precio simultáneamente cóncavo en la primera variable y convexo en la segunda. Los cortes de la comparación permanecen en el sector superior. `Coral.defect`, `ranges` e `inside` verifican la afirmación para el modelo indicado. La ausencia del enlace impide interpretar la comparación como un camino deficitario.

## 4. Una función algebraica para todos los pasos

Para $I_j=2x+jL$ y
$$
 c_1=(50r-10)/3,\qquad c_2=(33r-22)/2,\qquad c_3=12r-36,
 \qquad T_{b,k}(s)=\min(s,(ks+(25-k)b)/25)
$$
definimos
$$
 \begin{aligned}
 F_1(s)&=T_{c_1,13}(s),\\
 F_2(s)&=\max(T_{c_2,13}(s),F_1(T_{c_2,21}(s))),\\
 F_3(s)&=\max(T_{c_3,13}(s),F_2(T_{c_3,19}(s)),F_1(T_{c_3,17}(s))),\\
 U(x,L)&=\max(I_1,F_1(I_5),F_2(I_7),F_3(I_{13})).
 \end{aligned}
$$
La función entera `shell` es $93750U$. Se usa el precio $-U/25$ hasta una constante aditiva. A diferencia del perfil completo de XLIII, aquí solo se proyecta en tres direcciones. Se ajustan los desplazamientos de cada recta a los contactos enteros.

Las pendientes de $F_1,F_2,F_3$ están entre $13/25,273/625,5187/15625$, respectivamente, y 1. Para las dos primeras a partir de $17r$ y para la tercera a partir de $19r+12$ son como máximo $13/25$. Esto se obtiene aplicando la fórmula de $T$ sucesivamente. Las tres comparaciones de caras se deducen distribuyendo los mínimos y usando monotonía.
$$
 \begin{aligned}
 3x\le25r+5L-5&\implies F_1(I_5)\ge I_1,\\
 4x\le33r+11L-22&\implies F_2(I_7)\ge\max(I_1,F_1(I_5)),\\
 x\le6r+6L-18&\implies U=F_3(I_{13}).
 \end{aligned}
$$
En la desigualdad contraria a la última, $F_3$ se puede omitir. Por ejemplo en la tercera cara se tiene $T_{c_3,19}(I_{13})\ge I_7$ y $T_{c_3,17}(I_{13})\ge I_5$.

**Saldo cero.** Si $m\le0$, se tiene $q\ge14$ por las cotas de pareja de XXXI, y para $p\le k\le12$ se obtiene
$$
 qx\le k(x+L+(2q-27)r+9-k)
$$
por comparación de los valores en $p$ y $k$. Con $k=26-q$ se obtiene para $q=14,15,\ge16$ respectivamente la tercera, segunda y primera condición de cara. Las formas activas $I_j$ tienen incremento $j\beta-2\alpha\ge0$. Así $U$ no disminuye.

**Saldo positivo.** Cada caída de una forma $I_j$ es $2\alpha-j\beta$. Para $j=1$ es $27+m-3w\le25m$. Por las cotas de `Hill.low` y la linealidad en $j$, si $2\alpha-13\beta\le25m$ basta la pendiente máxima uno. En caso contrario, las mismas cotas dejan $9\le q\le12$ con $p\le53-3q$ o bien $(14,13,1)$. Aplicando $qx\le p(2rq-y)$ con la cota superior de $p$ y, para la última terna, también la desigualdad de $z$, resulta
$$
 2R+13z\ge19r+12,\qquad 2R+7z\ge17r,\qquad
 2R+5z\ge17r\ \text{ o bien }\ x\le6r+6L-18 .
$$
Para $j=5,7$ se cumple $13(2\alpha-j\beta)\le625m$. Para $j=13$ solo pueden fallar $(17,11,1)$ y $(15,12,1)$, en las que las dos parejas dan $x>6r+6L-18$. Las cotas de pendiente en la salida o la exclusión de la cara en la entrada dan en todos los casos
$$
 U(x,L)-U(R,z)\le25m . \tag{3}
$$
La prueba entera de las eliminaciones está en `CoralRare` y `CoralCharge`.

## 5. Pérdidas y constante óptima de esta función

Sea $v=-m\ge1$ y $L\le x$. La forma $I_{13}$ tiene incremento
$$
 13\beta-2\alpha=13v+24(q-14)+15(w-1).
$$
Si es al menos $25v$ la cota inferior de pendiente da para la tercera cara un incremento de al menos $25\gamma v$. Si es menor se tiene
$$
 8(2x+13z)\le141r .
$$
En efecto, al sumar y combinar las dos desigualdades de pareja se elimina $x+z$ y queda
$$
 (q-p-w)(2x+13z)\le (2p+13w)(2q-27)r.
$$
En este caso $14\le q\le17$ y $8(2p+13w)(2q-27)\le141(q-p-w)$ salvo posiblemente $(2,15,4)$. En esa terna se usa además $L\le x$ en la primera desigualdad. Estos cuatro valores de $q$ y la excepción se verifican por aritmética lineal en `lowSide`. Así, las dos abscisas $I_{13}$ son como máximo $141r/8$, donde $F_3=T_{c_3,19}$. La pendiente mínima $19/25$ ya basta, pues $(19/25)13>25\gamma$.

Si $x>6r+6L-18$, la cota de pareja con $k=24-q$ excluye $p\le24-q$. Quedan $q\ge15$, $p=25-q$, $w=v=1$. La segunda cara domina las dos primeras expresiones del máximo. Para $q\ge16$ se tiene $\Delta I_7\ge19$ y $19\cdot273/625=25\gamma$. Para $q=15$, la cota $x\le6r+2L-2$ fuerza $L\le3$. La fórmula $F_3=T_{c_3,19}$ en la salida permite comparar directamente contra $F_2(I_7)\le I_7$ en la entrada. Esto demuestra
$$
 U(R,z)-U(x,L)\ge25\gamma v .
$$
Por telescopado, si $M=\sum m$, $V=\sum[-m]_+$ en un camino superior arbitrario de $(x,L)$ a $(A,B)$, se obtiene
$$
 \boxed{U(x,L)-U(A,B)\le25M+25(1-\gamma)V.} \tag{4}
$$
`Coral.upperRoad` y `folded` admiten cualquier número de cambios de patrón. No hace falta ordenar los pasos para aplicar (4).

**Igualdad.** Para $k\ge20$, $1\le n\le k/20$, $r=100k$, tómense $n$ repeticiones de $(9,15,1)$ desde $(534k,59k-6)$. La salida es $(534k-14n,59k-6+6n)$. Los contactos de cada ventana se cumplen y $I_{13}$ crece 50 en cada paso. Toda la familia está en la cara de pendiente $5187/15625$. Así $M=-2n$, $V=2n$ y (4) es una igualdad. `Coral.repeated` lo verifica en Lean. Este ejemplo impide sustituir $\gamma$ por una constante mayor manteniendo la misma función. No prueba la optimalidad entre otros potenciales.

## 6. Reproducción y límite

En una carpeta limpia con Lean 4.37.1 y Python 3 en el PATH ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce89.sh
~~~

El guion recompila 128 módulos, 26 de ellos nuevos, y reproduce 130 consultas de axiomas. De ellas, 123 usan únicamente los tres axiomas estándar `propext`, `Classical.choice` y `Quot.sound`, una usa solo el primero y seis no usan axiomas. Se conserva la modificación de `BeamSlack` de LXXVIII. `controls89.py` comprueba ejemplos por sustitución entera y no forma parte de la demostración general.

El orden (1) es específico de tres letras. La desigualdad (4) admite todos los pasos, pero no descarta que un camino tenga saldo negativo. Faltan una estimación del término $25(1-\gamma)V$, los precios de entrada y el pago del cruce. Las condiciones suficientes de LXXX siguen vigentes. La clasificación analítica de todos los parámetros sigue abierta.
