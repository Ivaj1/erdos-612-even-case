# Erdős 612(ii) · Un potencial cóncavo y la suma de los superávits de toda la vuelta

**Ivaj · Decimoctava nota analítica · Borrador para revisión.** Investigación y verificación asistidas por IA. Se usan la reducción de Ivaj, la descomposición en marcas y el transporte entre ternas de la undécima nota. Esta es una aportación parcial para $t=9$.

## Alcance

Para **todo $r\ge16$** se da un potencial de altura acotada que controla cualquier concatenación de pasos marcados, sin excluir laterales unitarios ni contactos de igualdad. Se demuestra que el saldo $J$ de un tramo marcado satisface
$$
 \boxed{31500J\ \ge\ -50159(r-1).} \tag{1}
$$
El factor $50159/31500<8/5$ mejora la cota $7/4$ de la décima nota. El beneficio principal viene de comparar el mismo potencial con las reservas de los enlaces que contienen uno o más huecos. Se obtiene un presupuesto para toda la vuelta.

En una palabra deficitaria habría al menos una terna roja. Sea $b$ el número de enlaces entre ternas rojas consecutivas que contienen algún hueco, contando el cierre. Denotemos por $\Sigma$ el superávit no negativo de la sección 5. Necesariamente
$$
 \boxed{\quad b\ge1,\qquad 0\le\Sigma\le
 \left(\frac35(r-1)+11\right)b-3.\quad}\tag{2}
$$
El coeficiente de $b$ se cobra una sola vez por enlace, cualquiera que sea su longitud, número de tramos intermedios o clase módulo tres. La prueba conserva el excedente de los dos lados de cada terna y del interior de cada enlace. La desigualdad (2) restringe las posibles palabras deficitarias. **Falta demostrar que todas las palabras escapan a ese presupuesto** o aprovechar los valores exactos de las cargas de extremo. El teorema no establece la clasificación analítica completa.

## 1. Datos y notación

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $t=9,\ d=27r-9,\ N=r-1$. Las anchuras $a_i$ son enteras positivas de periodo $n>0$. Escribimos $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $k_i=\lceil a_i/u_i\rceil$. Se exige
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Los índices se entienden módulo $n$. El saldo $J$ del intervalo entre cortes $i,j$, desenrollado hacia delante, es $\sum_{i<s\le j}(u_s-9)$. En una vuelta $J=3(\sum_{i=0}^{n-1}a_i-9rn)$.

Se marca el corte $X=(A,B)=(a_{i+1},a_i)$ si $A+B+9<14r$ y $A+B+\max(A,B)<d$. Entre dos marcas separadas por tres posiciones se tiene un paso
$$
 (L,x,y,z,R)=(a_i,\ldots,a_{i+4}),\qquad(p,q,w)=(u_{i+1},u_{i+2},u_{i+3}),
$$
$$
 X=(x,L),\quad X'=(R,z),\quad R=x-(q-w),\quad L=z-(q-p),\quad m=p+q+w-27.
$$
Es rojo si $m<0$. Un tramo marcado es una sucesión de pasos de este tipo. Los contactos implican
$$
 qx\le pY,\qquad qz\le wY,\qquad
 Y=2rq-y=x+z+(2q-27)N+q-18>0.\tag{3}
$$
Usamos `Seams.sum_pair`, `minimum_cap` y `peak` de las notas anteriores. Se tiene $q\ge7$, y para $m\le0$ se tiene $q\ge14$. Las marcas distan al menos tres posiciones. Una distancia superior a tres entre marcas sucesivas es un hueco.

## 2. El precio y el origen de las pendientes

Sea $\eta$ decreciente en sentido amplio, con valor $3/7$ en $[0,2/15]$, $3/8$ en $(2/15,2/7]$ y $1/3$ en $(2/7,3/8]$. Desde $3/8$ es la interpolación lineal de estos puntos, y vale cero desde 6 en adelante
$$
\begin{aligned}
 &(3/8,1/3),\ (3/4,7/25),\ (6/5,5/21),\ (5/3,4/21),\ (2,4/25),\\
 &(3,1/10),\ (4,2/35),\ (5,1/40),\ (6,0).
\end{aligned}
$$
Definimos
$$
 g(v)=\int_0^v\eta(t)\,dt,\qquad
 G(X)=N g(X/N),\qquad P(A,B)=G(A)-G(B).
$$
La integral es solo una forma de escribir una función racional cuadrática a trozos. Los puntos de la poligonal se eligen sobre la curva convexa
$$
 \eta_{15}(t)=\frac{6-t}{5(3+t)}
$$
salvo dos elevaciones en $6/5$ y $5/3$ que pagarán las excepciones del apartado 3. Para $v\ge0$ se tiene
$$
 \frac{\min(72v,44v+13,100)}{200}\le g(v)\le g(6)=\frac{50159}{63000}.\tag{4}
$$
La cota superior se obtiene sumando áreas de trapecios. La inferior se sigue de la concavidad y las evaluaciones en $0,1/2,2$, usando $g(1/2)\ge 9/50$, $g(2)\ge101/200$ y la monotonía para $v\ge2$.

El objetivo local es
$$
 P(R,z)-P(x,L)\le m.\tag{5}
$$
Por la tangente superior a una función cóncava basta
$$
 (q-w)\eta(x/N)+(q-p)\eta(z/N)\ge -m.\tag{6}
$$
Se usa la derivada izquierda en los dos saltos. La tangente vale en ambas direcciones. No se presupone que las coordenadas cambien con signos fijos.

## 3. Las ternas rojas

Sean $k=-m$, $e=2q-27$ y $D=q-p-w=e+k>0$. Si $14\le q\le18$, de (3) se deduce $DY\le qeN$, luego
$$
 Dx\le peN,\qquad Dz\le weN.\tag{7}
$$
Para $t\ge0$ introducimos
$$
 \eta_q(t)=\frac{e(27-q-2t)}{2q(e+t)}.
$$
Es decreciente. Si $\eta(x/N)\ge\eta_q(x/N)$, la primera mitad de (6) se paga por
$$
 2q(q-w)\eta(x/N)\ge 2q(q-w)\eta_q(pe/D)
    =qk+e(w-p).\tag{8}
$$
En el otro lado $p,w$ se intercambian. Se cancela el término antisimétrico. Esta identidad de dos lados determina la curva de referencia.

Para $3/8\le t$ o $7t\le2$, la pendiente propuesta domina $\eta_{15}(t)$. Se comprueba por las secantes y los dos escalones iniciales. Al poner sobre denominador común $\eta_{15}-\eta_q$, el numerador resulta ser
$$
 3(q-15)\{6t^2+(2q-63)t+18q-243\}.
$$
Para $16\le q\le18$ el segundo factor es positivo por $6t^2-31t+45>0$. En el intervalo restante $2/7<t<3/8$ basta $1/3\ge\eta_q(2/7)$ para esos tres valores de $q$. Para $q=14$ el segundo factor es no positivo en $[3/8,11/2]$, y $x/N\le11/2$ por (7).

Quedan dos casos de recuento entero.

* Para $q=14,\ 8x<3N$, basta $45p+11w\ge154$ para que la pendiente $1/3$ dé (8). Si $9p+2w\le28$ y $6p+w\ge14$, se tiene $7x\le2N$ y basta $3/8$. Si $17p+2w\le28$, entonces $15x\le2N$ y basta $3/7$. Como $p,w\ge1,\ p+w\le12$, solo quedan los pares ordenados $(3,1),(2,1),(1,6),(1,7)$.
* Para $q=15,\ 2N<7x,\ 8x<3N$, basta $9p+w\ge15$ con $1/3$. Si falla, se tiene $p=1$ y $w=4$ o $5$ por (7).

En estos seis casos, y en sus reflejos, se suman directamente ambos términos de (6) usando (7). Para $q=14$ las parejas de pendientes inferiores que bastan son $(1/3,3/7)$, $(3/8,3/7)$ y $(3/8,5/21)$ en los dos últimos casos. Para $q=15$ son $(1/3,5/21)$ y $(1/3,4/21)$, respectivamente. La suma da exactamente 7 y 6 en estos dos casos. Los cálculos están en `ArcProfile`, `ArcDual` y `ArcPair`.

Si $q\ge19$ se usa $x+z\le(p+w)N$. En efecto $D(x+z)\le(p+w)(eN+q-18)$ y $q-18\le N\le kN$. Para todo $t\ge0$ se tiene $20\eta(t)\ge 5-t$ por las mismas rectas. Por tanto basta
$$
 5(2q-p-w)-q(p+w)\ge20k.
$$
Al sustituir $k=27-p-q-w$, la diferencia es $30-4(p+w)+(q-19)(30-p-w)\ge0$ pues $p+w\le7$. Esto termina (6) para todos los rojos.

## 4. Coste no negativo y tramos completos

Reflejamos para que $w\le p$. Si $p\le q$ ambos sumandos de (6) son no negativos. Si $w\le q<p$ basta $3(p-q)\le7m$ pues $\eta\le3/7$. Si $q<w$ basta $3(p+w-2q)\le7m$.

Las cotas elementales de `Spine.lowSum` se reproducen localmente en `ArcRise`. Para $q=7,8,9,10,11,12$ se tienen, respectivamente, $p+w\ge40,38,26,21,18,16$. Se obtienen sustituyendo una unidad menos en $q(x+z)\le(p+w)Y$ y usando $x+z\le14r+q-11$. Para $q\ge13$ basta $m\ge0$ y, cuando $q=13$, $m\ge1$. Las únicas excepciones a los dos criterios anteriores son
$$ (p,q,w)=(20,10,1),\ (16,11,2),\ (17,11,1),\ (15,12,1). $$
En cada una se tiene $w\le q,\ p-q\le3m$. De $qx\le pY,\ 2x+L<27r-9$ y $z=L+q-p$ se deduce $7z>2N$, de modo que $\eta(z/N)\le1/3$. Esto prueba (6) también en esos pasos.

Al sumar (5) en un tramo de $X$ a $Y$ resulta $J\ge P(Y)-P(X)$. La altura (4) da (1) sin restricción sobre sus extremos. No se ha recortado el precio por la reserva. La obstrucción de la decimocuarta nota impide justificar tal recorte de manera automática.

## 5. Del precio al presupuesto de toda la vuelta

Retenemos los pasos rojos. Desde el final de cada rojo al comienzo del siguiente se tiene un enlace, que puede ser vacío. Si todas las marcas intermedias siguen la progresión de paso tres, el enlace entero es un tramo marcado. De lo contrario contiene al menos un hueco. Sea $X^*=(B,A)$ para $X=(A,B)$.

Denotemos por $B_0$ la reserva efectiva de la undécima nota, en las unidades de $J$. Es `Loop.feeAt` dividida por 42700. Para un enlace $X\to Y$ con al menos un hueco se demostró
$$
 J\ge B_0(X^*)+B_0(Y).\tag{9}
$$
En particular $B_0\ge0$. Si $Y=(x,L)$ es la entrada de un rojo, el lema `Loop.chosen` y la definición de `dock` dan
$$
 B_0(x,L)+\frac{11}{2}\ \ge\
 \frac{579r-428-28x-182L}{854}+\frac{[27r-9-2x-26L]_+}{140}.
$$
En un rojo, $2x\le15N$. Para $q\le18$ se usa (7) con $p\le25-q$, y para $q\ge19$ se tiene $x+z\le7N$. Al sustituir esta cota y separar los tres términos de la envolvente inferior en (4), se obtiene
$$
 400 B_0(x,L)+2\min(72L,44L+13N,100N)\ge199N-2200.
$$
En efecto basta comprobarlo con $B_0\ge0$ en el último término. En los otros dos se sustituye la expresión precedente con $2x\le15N$ y se distingue $26L\le11N+18$ de su complemento. Por (4) y $400g(6)<319$ concluimos
$$
 P(x,L)-B_0(x,L)\le\frac{3N}{10}+\frac{11}{2}.\tag{10}
$$
Al reflejar el paso rojo precedente se tiene $-P(X)-B_0(X^*)\le3N/10+11/2$ en el otro extremo de (9). La orientación es necesaria.

Definimos $\Sigma$ sumando, una sola vez por pieza, las cantidades siguientes.

* En cada rojo y en cada enlace sin hueco $X\to Y$, sumamos $J-P(Y)+P(X)$, no negativo por (5).
* En cada enlace con huecos $X\to Y$ sumamos $J-B_0(X^*)-B_0(Y)$, no negativo por (9).

Al completar la vuelta, las diferencias del potencial se cancelan y queda la identidad
$$
 \Sigma=3\left(\sum a_i-9rn\right)+
 \sum_{\text{enlaces con huecos }X\to Y}
 \big(P(Y)-B_0(Y)-P(X)-B_0(X^*)\big).\tag{11}
$$
No se sustituye por cero ningún sumando negativo de esta última suma. La cota superior de cada par de extremos es $3N/5+11$ por (10). El déficit entero obliga a (2). La existencia de una terna roja y de un enlace con huecos, si hay déficit, viene de `Loop.circuit`. La formalización `Slice.orbit` prueba la desigualdad obtenida de (11), y `forced` y `adequate` conectan el resultado con los contactos y la periodicidad. La identidad con las cargas exactas se da aquí en papel.

## 6. Comprobación del alcance

Para excluir un déficit basta demostrar $\Sigma>(3N/5+11)b-3$. Se puede emplear cualquier estimación inferior rigurosa de las contribuciones. Evaluar $\Sigma$ con todos los saldos efectivos de una palabra particular no prueba el criterio para todas las palabras.

Por ejemplo, en la palabra admisible de 982 capas de la novena nota se tiene $r=200$, $b=1$ y $\sum a_i-9rn=13$. El umbral es $637/5$. Con el superávit interior del enlace,
$$
 \Sigma=19701209443/127459500>637/5.
$$
Si se sustituye el saldo del enlace por el pago de (9) redondeado por la fase módulo tres como en la undécima nota, solo se garantiza $14730288943/127459500<637/5$. Por tanto, usar únicamente ese pago y la cota uniforme (10) no basta ni en esta palabra. No se infiere que falle (2) ni que el criterio con el saldo íntegro sea universal.

El paso pendiente consiste en recuperar superávit adicional en los enlaces con huecos o en conservar la reducción de deuda que da el valor exacto de cada par de extremos en (11). La desigualdad final buscada sería que la suma de las contribuciones no negativas alcance la suma de cargas de (11), contando cada pieza una sola vez. Esta nota no demuestra dicha desigualdad ni extiende el precio a otros multiplicadores.

## 7. Reproducción

Con una terminal POSIX, Lean 4.37.1 y Python 3, desde la extracción del archivo

```sh
sha256sum -c SHA256SUMS
sh reproduce19.sh
```

Se incluyen once módulos nuevos y 78 dependencias locales. Las 49 consultas de axiomas dan únicamente `propext`, `Classical.choice` y `Quot.sound`. En Lean `Slice.H N x` usa la escala $444528000N$ para $\eta(x/N)$ y `Slice.G N x` usa $373403520000N$ para $G(x)$. El superávit de `Book` se expresa en unidades de $42700\cdot373403520000N$ por unidad de $\Sigma$. Las funciones se representan por dos términos truncados lineales y ocho rampas cuadráticas. La aritmética de enteros prueba las tangentes, la altura, las transferencias, la concatenación y la cota cíclica. Las pruebas en Python calculan ejemplos con fracciones exactas y no intervienen en la demostración Lean.
