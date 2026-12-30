# Erdős 612(ii) · Cadenas de reservas y reparto por las dos capas interiores

**Ivaj · Nota CXVI.** Con asistencia de IA en investigación, programación, verificación y redacción. La [nota CXV](115-reflexion-y-transporte.md) contiene la definición de los contactos, la construcción de los intervalos y las pruebas iniciales de reflexión.

## Resultado

Sea $r\ge2$ y $1\le t\le r$. Se elimina el límite artificial de pared de CXV y se obtiene un criterio exacto con una sola desigualdad sobre cadenas. Cada deuda se puede dividir en el par de capas interiores que la causa. La división ha de servir simultáneamente para todas las uniones exteriores que admita ese par. Hay una fórmula explícita que conserva cada deuda y cubre una clase de cadenas de longitud arbitraria. Todavía falta demostrar el resto de las desigualdades o hallar otra división que las satisfaga.

La cota conjunta $q+s\ge2t$ de CXV se mejora a $q+s\ge 2t+1$ y se extiende a todo $t\le r$. Así cada demanda interior aporta al menos dos unidades netas tras sumar los términos de las dos fronteras que la rodean. Si falla la cota de diámetro, hay una cadena con $n$ demandas en la que
$$
 n + \sum_{\text{uniones mixtas}}(q-t)\ \le\ t-2.                       \tag{1}
$$
La suma puede tener ambos signos. La desigualdad (1) por sí sola no detecta un déficit ni limita $n$ o el periodo.

[Guía de esta entrega](../README.md) · [Auditoría y fuentes](../AUDIT.md)

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se eligen las constantes $C,N$ en función de $r,t$ antes de cuantificar sobre los grafos de orden al menos $N$. Se cita la equivalencia anterior, en particular `eventual_iff`, `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Notación y enunciado sin paredes

Escribimos $d=(3r-1)t$. Una capa $X=(x,p,k)$ tiene anchura $1\le x\le2d$, exceso $p\ge1$ y conteo $k=\lceil x/p\rceil\le2r$. Usamos $T_X(A)=[a_A-(2r-k)u_A]_+$ para el cobro que hace $A$ en $X$, donde $a_A,u_A$ son la anchura y el exceso de $A$. La prueba $C(A,X,Y)$ incluye los límites de $X$, $a_A+x+a_Y=d+p$ y $x+T_X(A)+T_X(Y)\le kp$.

Un extremo $(A,X)$ está activo si $A$ satisface los límites y existe una terna entera $Y$ con $C(A,X,Y)$. En esta definición el testigo auxiliar $Y$ no tiene que cumplir por separado los límites de una capa. Dos extremos $(A,X),(B,Y)$ son compatibles si una capa $Q$ de anchura $a_A=a_B$ cumple $C(X,Q,Y)$ sin aumentar ninguno de los cobros $T_X(A),T_Y(B)$. Un extremo activo compatible consigo mismo es reflejable. Al menos un lado de cualquier unión compatible entre activos es reflejable por CXV. Los vértices serán estos extremos reflejables.

Recordemos las operaciones de CXV en unidades ordinarias. Un paso $A,X,Y,B$ tiene coste $p+w-2t$, donde $p=u_X$ y $w=u_Y$. Se exigen $C(A,X,Y),C(X,Y,B)$ y los límites de $A,B$. Los extremos son $(A,X),(B,Y)$.

* Con dos extremos reflejables hay una reserva no negativa por el coste del paso.
* Si sólo el primero es reflejable, se traza un paso mixto del primero a cada vértice compatible con el segundo, por el mismo coste. Si sólo el segundo es reflejable se invierte la dirección.
* Si ambos fallan y el coste es negativo, hay demanda $b=2t-p-w$ entre cada par de vértices compatibles con los respectivos extremos.

El fondo $W(I,J;z)$ se forma por dos rutas mixtas, desde $I,J$, que acaban en los dos extremos de una reserva. El importe $z$ es la suma de los dos costes de ruta y el de la reserva. Puede ser negativo. Las rutas admiten cualquier longitud, incluso cero. Un paso, una demanda y un coste de ruta se codifican en `edge`, `need` y `Trail` en unidades dobles. El fondo, las cargas de `Due` y las sumas de `Series` usan unidades ordinarias.

**Teorema.** La ausencia de palabras deficitarias equivale a la siguiente condición. Para toda lista finita no vacía de fondos $W(I_j,J_j;z_j)$, $j=0,\ldots,n$, y demandas $b_j$ entre $J_{j-1}$ e $I_j$, $1\le j\le n$, se tiene
$$
                       \sum_{j=0}^n z_j\ \ge\ \sum_{j=1}^n b_j.           \tag{2}
$$
El caso $n=0$ exige que cada fondo tenga importe no negativo. Se permiten todas las repeticiones, incluidas vueltas completas. La prueba se da en `Oak.exactSeries`. La necesidad sigue de sumar el reparto de CXV. Al final quedan los dos precios exteriores no negativos. Para la suficiencia se usan los siguientes argumentos.

### Una sola carga por comparación

En cada vértice se admite la carga cero. Si se ha obtenido $y$ en $K$, hay un fondo $W(J,K;z)$ y una demanda $b$ entre $I,J$, se admite en $I$
$$
                      x=b-z+y\qquad\text{si }0\le z-y<b .                \tag{3}
$$
Es la única regla inductiva. No se inicia carga en una pared. Se pide
$$
           x\le z\qquad (x\text{ admitido en }I,\ W(I,J;z)).             \tag{4}
$$
Toda violación se convierte en una de (2). Por inducción en la derivación de $x$, al añadir el fondo final queda una cadena de saldo $z-x$. La regla (3) añade exactamente una demanda y un fondo. Véase `realize`.

De (4) se deduce incluso $x+y\le z$ para dos cargas en los vértices de un fondo común. Se induce sobre la primera derivación. Si $x=b-w+v$ procede de un fondo anterior $w$ y $z-y\ge b$, basta $x\le b$. Si $z-y<b$, por (4) se puede transmitir $b-z+y$ hacia el fondo anterior. La hipótesis inductiva da $v+b-z+y\le w$. Este razonamiento admite que una ruta vuelva al mismo vértice.

Las cargas están entre cero y $2t-2$. Cada uso de (3) necesita un fondo de $0$ a $4t-5$. En la comprobación final de (4) basta considerar $z\le 2t-3$, incluidos todos los negativos. En nueve los dos límites superiores de fondo son 31 y 15. En doce con diez son 35 y 17. Son `joint`, `sizeDue`, `shortPool`, `firstNine` e `inTwelve`.

### Por qué esto basta en cualquier mezcla

Una petición de valor $v$ en $I$ significa que alguna carga $x$ llega a $I$ por una ruta de coste $u$ con $v\le x-u$. Un crédito de valor $v$ en $I$ significa que hay un fondo $W(I,J;z)$ y una carga $y$ en $J$ con $z-y\le v$. Todo crédito es no negativo por (4). Las cuatro reglas siguientes son `append`, `prepend`, `give` y `demand`.

1. Una petición $v$ se transmite por un paso mixto de coste $c$ como petición $v-c$.
2. Un crédito $v$ se transmite en sentido inverso por el paso mixto como crédito $c+v$.
3. Una petición $v$ ante una reserva $c$ deja crédito $c-v$ en el otro lado.
4. Un crédito $v$ ante una demanda $b$ produce una petición $b-v$ en el otro lado. Si $b>v$, se aplica (3) con el fondo del crédito. Si $b\le v$, basta la carga cero.

El enunciado inductivo de `across` compara un valor de entrada con el coste de todo el intervalo que queda. En una entrada reflejable se lleva una petición $x$. En una no reflejable se lleva un vecino compatible con crédito $-x$. El paso de coste $c$ da crédito $c-x$ en una salida reflejable o una petición $x-c$ en cada vecino de una salida no reflejable. Si ninguno se refleja y $c\ge0$, la petición cero basta porque $x\le0$. En una unión con ambos lados reflejables se reinicia con una petición no positiva, pues el crédito que se deja es no negativo. Los otros empalmes siguen por compatibilidad y la alternativa. Son `move` y `turn`.

Entrando con cero y terminando en un extremo reflejable se obtiene coste total no negativo. Todo ciclo negativo da tal intervalo negativo por `Ash.test`, que repite el ciclo y sólo usa paredes para obtener un testigo con interior de longitud adecuada. La condición (2) no contiene esas paredes ni cuantifica sobre precios auxiliares.

## 2. Reparto exacto en el interior de un paso

Una orientación $P=(X,Y)$ de una demanda conserva sólo sus dos capas interiores. Sean $\bar P=(Y,X)$ y $b_P=2t-p-w>0$. Una salida de $P$ es un vértice $I$ compatible con algún extremo no reflejable $(A,X)$ con $C(A,X,Y)$ y $A$ dentro de los límites. Se exige también que exista una salida del otro lado. Las elecciones exteriores son independientes, ya que las dos pruebas interiores ya incluyen los dos cobros de cada centro. Se añade $\varnothing$ con pérdida cero, inversa igual y todos los vértices como salidas.

**Criterio de división.** La ausencia de déficit equivale a que exista un mismo reparto en semienteros $h(P)\ge0$ con
$$
 \begin{aligned}
 h(P)+h(\bar P)&=b_P,\\
 h(P)+h(Q)&\le z
 \quad(I\text{ salida de }P,\ J\text{ salida de }Q,\ W(I,J;z)).
 \end{aligned}                                                        \tag{5}
$$
Se incluyen los pares con una o dos orientaciones vacías. La segunda condición es automática para $z\ge b_P+b_Q$. Para cada par de anchuras, los únicos parámetros interiores adicionales son $p,w\ge1$ con $p+w\le2t-1$. Los conteos se deducen de los techos. La misma división sirve para todas las cargas y todas las continuaciones. Se exige el criterio en orientaciones realizables.

Para la necesidad sea $H(P)$ el máximo entre cero y todas las cargas que puede exigir (3) al atravesar la demanda desde una salida de $\bar P$. Esa carga se aplica a **cada** salida de $P$. Se tiene $0\le H(P)\le b_P$ y, en las condiciones de (5),
$$
 H(P)-H(\bar Q)\le z-b_Q .
$$
En efecto, (4) da $H(P)\le z$. Si $z-H(P)<b_Q$, se transmite la diferencia al lado opuesto. Promediando con la comparación invertida se obtiene
$$
 h(P)=\frac{b_P+H(P)-H(\bar P)}{2}.
$$
Recíprocamente, toda carga admitida se cubre en su vértice por alguna cuota de (5). Para el paso inductivo, si $y$ se cubre por $h(Q)$ y el fondo une su salida con una de $\bar P$, se tiene $b_P-z+y\le b_P-h(\bar P)=h(P)$. En (4) se toma el otro lado vacío. Véanse `represent`, `actual`, `choosePrice`, `division` y `pure`. El código de `divide` y `part` usa el doble de $h$.

## 3. Cada demanda interior deja al menos dos unidades

Tomemos $X=(x,p,k_X)$, $Y=(y,w,k_Y)$ en una demanda. Las anchuras de sus centros exteriores son $A=d+p-x-y$ y $B=d+w-x-y$. Sean $q,s$ los excesos efectivos en esos centros tras las dos uniones. Escribimos
$$
 S=p+w,\quad \alpha=x/p,\quad\beta=y/w,\quad \sigma=\alpha+\beta,\quad
 R_P=p+x-y.
$$
Se cumple $\sigma\le 2r$, $A\le (2r-\alpha)q$, $B\le(2r-\beta)s$ por las parejas. Además $R_P<2q$ y $R_{\bar P}<2s$. De fallar una de las dos últimas condiciones se podría reflejar el centro por ese lado con al menos el doble de su exceso, lo que basta para los contactos, como prueba `Ash.small`.

**Lema estricto.** Para $r\ge2$ y $1\le t\le r$, estas comparaciones, los límites de las capas y $S\le2t-1$ implican $q+s\ge2t+1$.

Supongamos $p\ge w$ y $q+s\le2t$. Pongamos $D=(p-w)(\alpha-\beta)$ y $a=4t-3-p$. Entonces $x-y\le a$ y $D\le a$. Para esto último, si $\alpha>\beta$ se tiene $x-y=(p-w)\alpha+w(\alpha-\beta)\ge D$, y si no se tiene $D\le0$. Las parejas exteriores dan $B(q+s)\le (4r-\sigma)qs$. Aplicando $4qs\le(q+s)^2$ y sustituyendo $2(x+y)=S\sigma+D$ se obtiene
$$
                4rt-4t+4w\le (2S-2t)\sigma+2D .                       \tag{6}
$$

Si $S\le 2t-2$, el miembro derecho se acota por $2r[2S-2t]_++2a$. Como $[2S-2t]_+\le S-2\le 2t-4$, podemos acotar el primer sumando por $2r(2t-4)-2(2t-2-S)$. La diferencia entre el miembro izquierdo y la cota ampliada es $8r-8t+2+2w>0$.

Resta $S=2t-1$, que exige $t\ge2$. Por (6) y $\sigma\le2r$ se tiene $D\ge2r-2t+2w\ge2w$. También $\sigma>2r-2$, pues sustituyendo $2r-2$ y $D\le a$ en (6) faltan al menos $2w$ unidades. Así $\alpha>\beta$ y $\alpha>r-1$. De
$$
   (p-w)(r-1)<x-y\le4t-3-p\le3t-3
$$
resulta $p-w<3$. Esta diferencia es impar positiva, luego $p=t$ y $w=t-1$. Pero $D=\alpha-\beta\le(x-y)/p\le 3(t-1)/t<2w$, contradicción. Se formaliza multiplicando por $pw$ en `strictEnd`, `harmonicFull`, `shorter` y `extraMargin`.

Para $I=(A,X')$ definimos la cantidad de frontera
$$
                  m_I=a_A+2a_{X'}-d-t .
$$
Es al menos $1-t$ porque el vértice se refleja. En las dos salidas de la demanda se tiene $m_I=2q-R_P-t$ y $m_J=2s-R_{\bar P}-t$. Queda la ganancia comprobada por `stronger` y `gain`
$$
              m_I+m_J-b_P=2(q+s-2t)\ \ge\ 2 .                          \tag{7}
$$
Esta mejora prescinde de la hipótesis $4t-4\le3r$ de la cota de CXV.

## 4. Suma a lo largo de rutas de longitud libre

En una reserva de cuantía $c$ entre $I,J$ se tiene $c=m_I+m_J$. En un paso mixto $I\to J$ de coste $c$ con exceso efectivo $q$ en la unión se tiene
$$
                 c+m_J=m_I+2(q-t).
$$
Ambas identidades se verifican por las ecuaciones de anchura. Al sumar en las dos rutas de un fondo obtenemos
$$
          z=m_I+m_J+2D_W,\qquad D_W=\sum_{\text{uniones mixtas de ambas rutas}}(q-t).
                                                                         \tag{8}
$$
En particular $D_W$ queda determinado por los dos vértices y $z$. Para una cadena de (2), sumando (7) en las $n$ demandas interiores, resulta
$$
 \boxed{\sum z_j-\sum b_j\ \ge\
        m_{I_0}+m_{J_n}+2\biggl(n+\sum_j D_{W_j}\biggr).}               \tag{9}
$$
De aquí y de $m_I\ge1-t$ se obtiene (1). En particular el saldo es no negativo para toda cadena con $n+\sum D_{W_j}\ge t-1$, aun si las rutas se cruzan o se cierran. Las pruebas `drift`, `telescopes`, `value`, `total` y `obstruction` incluyen la extracción de los excesos de las uniones a partir de los contactos y el paso desde una palabra negativa.

## 5. Una división explícita y los casos restantes

Para cada orientación realizable calculamos, sin parámetros exteriores,
$$
 q_P=\max\left\{\left\lfloor\frac{R_P}{2}\right\rfloor+1,\
      \left\lceil\frac{(d+p-x-y)p}{2rp-x}\right\rceil\right\}.
$$
El denominador es positivo porque $A>0$ y $A\le(2r-\alpha)q$. En particular $1\le q_P\le q$. Las comparaciones del lema estricto valen con $q_P,q_{\bar P}$ en lugar de $q,s$, luego $q_P+q_{\bar P}\ge2t+1$. Sea
$$
 e_P=\min\{b_P,[2q_P-R_P-t-1]_+\},\qquad
 h_0(P)=\frac{b_P+e_P-e_{\bar P}}{2},\qquad h_0(\varnothing)=0.           \tag{10}
$$
Los términos sin recortar suman al menos $b_P$. El recorte individual a $[0,b_P]$ conserva esa cota. Se tiene $h_0(P)+h_0(\bar P)=b_P$ y $0\le h_0(P)\le e_P$. En particular
$$
 h_0(P)>0\quad\Longrightarrow\quad h_0(P)+1\le m_I
 \quad\text{para toda salida }I\text{ de }P .                            \tag{11}
$$
Así se conserva una unidad por salida con cuota positiva. Para los dos ejemplos donde la asignación de CXV gastaba siete unidades de una reserva de seis, (10) da uno en el lado ensayado. En ambos son demandas simétricas de dos.

Por (8) y (11), si las dos cuotas son positivas y $D_W\ge-1$, se cumple (5). Si sólo una es positiva, basta $2D_W\ge t-2$. Si ambas son cero basta $z\ge0$. Estas afirmaciones no dependen de la longitud de las rutas. Son `leastQok`, `bothLow`, `allocated`, `mixedBound` y `oneBound`.

**Qué queda.** El teorema `Oak.remains` prueba que la existencia de una palabra deficitaria con $t\le r$ exige un fondo con $z<b_P+b_Q$ y $z<h_0(P)+h_0(Q)$ en una de las tres clases siguientes.

| Cuotas positivas | Condición necesaria | Nueve | Diez |
|---|---|---|---|
| Ninguna | $z<0$ | $z\le-1$ | $z\le-1$ |
| Una | $2D_W<t-2$ | $D_W\le3$ | $D_W\le3$ |
| Dos | $D_W\le-2$ | $D_W\le-2$ | $D_W\le-2$ |

Una infracción de (5) para el reparto (10) descarta ese reparto concreto. Para refutar la cota de diámetro hay que justificar un saldo negativo en (2) o dar otro testigo equivalente. En particular, un fondo con $z<0$ ya aporta ese testigo con $n=0$. Todavía no se ha excluido ninguna de las tres clases en toda su extensión en nueve o en doce con diez. Tampoco se han establecido nuevos umbrales para los demás multiplicadores. La restricción $t\le r$ sigue presente en la alternativa de reflexión y en el lema estricto.

## 6. Controles y reproducción

En las palabras de CI con $t=10$, las rutas de CXV dan $(z,D_W)=(-3,-9)$ para $r=11$, $(0,-9)$ para $r=12$ y $(2,-5)$ para $r=16$. En 11 hay un fondo negativo sin demanda. En 16, dos copias del fondo de dos, la primera invertida para unir los extremos correctos por la demanda de diez, dan saldo $2-10+2=-6$. La cuenta de doce es exactamente cero. Estos ejemplos muestran por qué el control de los pasos mixtos importa con independencia del pago de las demandas. El caso de igualdad de doce no es una prueba de su signo universal.

El paquete recompila 49 módulos Lean, 14 nuevos en `E612.Oak`. Se incluyen los controles en Python y las salidas de auditoría. Con Lean 4.37.1, Python 3.10 o posterior, un intérprete POSIX y las utilidades de verificación, ejecutar desde `notes-115-116`

~~~sh
set -e
python3 verify.py --export 116 nota-116
cd nota-116
sha256sum --quiet -c SHA256SUMS
sh reproduce123.sh
~~~

La recompilación limpia comprueba 74 consultas de axiomas. De ellas 69 usan sólo `propext`, `Classical.choice` y `Quot.sound`, una sólo `propext` y cuatro no dependen de axiomas. Los valores de los ejemplos y de la división concreta en las siete palabras se contrastan en `controls123.py`, sin servir de premisas para Lean. Las rutas explícitas de 11, 12 y 16 están formalizadas en el paquete de CXV. En éste se comprueban los teoremas de transporte y el análisis general de la división, desde las palabras. La equivalencia anterior con grafos se cita y no se vuelve a compilar.

El [módulo de auditoría](../checks/AuditChains.lean) combina ambas notas y verifica en Lean los tres saldos con sus sumas de excesos mixtos.
