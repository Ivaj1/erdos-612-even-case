# Erdős 612(ii) · Una fórmula para los periodos de multiplicador diez

**Ivaj · Decimoséptima nota analítica · Borrador para revisión.** Investigación, redacción y verificación asistidas por IA. La clasificación previa de Ivaj ya incluye el signo negativo de estos casos. Aquí se da una construcción uniforme independiente de los certificados de rango.

## Teorema

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

**Para cada entero $r\ge500$ y $t=10$ existe una palabra cíclica deficitaria dada por una fórmula explícita.** Su longitud es $3(a+2C_{11})+1$, con $a,C_{11}$ definidos abajo. El coste computacional de determinar sus repeticiones es constante en operaciones aritméticas enteras. Se comprueban en Lean todas las condiciones escalares, incluso la periodicidad y la desigualdad estricta, en `E612.Ten.cyclic`. En particular, la demostración no necesita consultar ejemplos por rango.

Tomamos $d=30r-10$. Las anchuras $a_i$ son enteros en $[1,2d]$. Para $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $k_i=\lceil a_i/u_i\rceil$ se pide
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Una palabra de $n$ letras es deficitaria si $\sum a_i<10rn$. En un ciclo se tiene $\sum_i(u_i-10)=3(\sum a_i-10rn)$.

## 1. Los parámetros de la fórmula

Un paso de tipo $(p,q,w)$ escribe tres letras $(x,y,z)$ con excesos $(p,q,w)$. Si el estado actual es $(x,B)$, donde $B$ es la letra anterior, el paso escribe y actualiza según
$$
 y=d+p-x-B,\quad z=B+q-p,\qquad
 (x,B)\longmapsto(R,z)=(x-(q-w),z).
$$
Con esto las tres ecuaciones de exceso se cumplen exactamente, incluida la que usa la primera letra del paso siguiente. Sean $\alpha=q-w,\ \beta=q-p,\ v=\alpha+\beta,\ k=30-p-q-w$. Por paso, la diferencia de las coordenadas cae en $v$ y el saldo de los excesos es $-k$.

Los once tipos interiores, en orden, son
$$
\begin{aligned}
 &(11,17,1),(12,16,1),(9,18,1),(9,17,2),(7,18,2),(8,17,3),\\
 &(7,17,3),(6,18,3),(5,19,3),(5,18,4),(5,17,5).
\end{aligned}
$$
Sea $c=(36,97,114,166,180,207,220,239,254,284,292)$. Partimos de $C_0=0$ y $C_i=\lfloor(c_i r+500)/1000\rfloor$. Definimos provisionalmente $D_0=\sum_i v_i(C_i-C_{i-1})$. Aumentamos $C_1$ en
$$ j=((5(r+2-D_0)+3)\bmod 7)-3.$$
El resto se toma entre 0 y 6. Tras esta única corrección ponemos
$$ n_i=C_i-C_{i-1},\qquad D=\sum_i v_i n_i,\qquad g=\sum_i k_i n_i,\qquad
 a=\frac{15r-12-D}{7}.$$
En efecto $v_1-v_2=3$, por lo que $D=D_0+3j\equiv r+2\pmod 7$. Las repeticiones $n_i$ son positivas porque $|1000 C_i-c_i r|\le500$ salvo en la primera, donde la cota es 3500. El incremento más pequeño entre pendientes consecutivas después de la segunda es 8.

Para cualquier forma $F=\sum_i f_i n_i$ usamos una sola regla. Escribiendo $\ell_i=f_i-f_{i+1}$ con $f_{12}=0$,
$$
 \left|1000 F-r\sum_i\ell_i c_i\right|\le3500|\ell_1|+500\sum_{i>1}|\ell_i|.\tag{1}
$$
En particular
$$ |1000D-6865r|\le38000,\quad
 |1000g-586r|\le3500,\quad
 |1000(D+14g)-15069r|\le87000.$$
La última cota aprovecha los errores conjuntos. Como $69r\ge33000$ para $r\ge500$, se sigue que $D+14g\ge15r-54$. Así $D\ge70,\ a\ge2$ y
$$ a-2g\le6.\tag{2} $$

## 2. Construcción y cierre

Sea $h=\lfloor a/2\rfloor,\ h'=a-h$. Se escribe una sola letra inicial 5 de exceso 1. Con estado $(5+D+14h,5)$ se escriben, por orden,

1. $h$ pasos $(15,15,1)$.
2. Un tramo interior que repite $n_i$ veces cada tipo $i$ en el orden dado.
3. El reflejo invertido de todo el tramo interior. Se recorre en orden inverso y se cambia $(p,q,w)$ por $(w,q,p)$.
4. $h'$ pasos $(1,15,15)$.

El primer tramo interior empieza en $(5+D,5)$ y acaba en $(M,M)$, donde $M=5+\sum_i\beta_i n_i$. Invertir un paso desde el estado $(z,R)$ escribe $(z,y,x)$ y termina en $(B,x)$. Por eso el empalme central es exacto. Tras los dos tramos interiores el estado es $(5,5+D)$ y el estado final es $(5,5+D+14h')$. Las dos letras contiguas a la letra inicial suman
$$ (5+D+14h)+(5+D+14h')=30r-14=d-4.$$
La letra inicial tiene por ello el exceso anunciado. El saldo total es
$$ 3\left(\sum a_i-10rn\right)=-9+a-2g\le-3. $$
Para $r=500$ se obtiene $(n,a,D,g)=(2620,581,3421,292)$ y $\sum a_i-10rn=-4$. En este ejemplo se necesitan longitudes exteriores distintas.

## 3. Contactos enteros en los tramos interiores

Para que el par $(x,y)$ no cobre ningún término de contacto en ningún sentido, basta $\lceil x/p\rceil+\lceil y/q\rceil\le2r$. Se deduce de
$$ q(x+p-1)+p y\le 2rpq . $$
En efecto $\lceil x/p\rceil\le(x+p-1)/p$ y $2r-\lceil x/p\rceil$ es entero. La pareja $(z,y)$ admite la misma condición sustituyendo $x,p$ por $z,w$. Eliminando $y$ ambas condiciones se escriben
$$
\begin{aligned}
  (q-p)x-pB&\le p((2q-30)r+10-p-q)+q,\\
  (q-w)z-wR&\le w((2q-30)r+10-w-q)+q.
\end{aligned}\tag{3}
$$
Para una serie de $n_i$ pasos iguales, la primera es más exigente al principio y la segunda al final. Los estados tras el tipo $i$ son
$$ X_i=5+D-\sum_{j\le i}\alpha_j n_j,\qquad
 B_i=5+\sum_{j\le i}\beta_j n_j. $$
Se usan $(x,B)=(X_{i-1},B_{i-1})$ y $(z,R)=(B_i,X_i)$ en las dos líneas de (3), respectivamente. Se tiene $1\le X_i,B_i$ y $X_{i-1}+B_i\le10r$ por (1). En efecto $X_{i-1}\le5+D,\ B_i\le M$ y aplicar (1) a $D+\sum_j\beta_j n_j$ da margen suficiente. Por tanto $y\ge rq$ pues $q\le19$. Así ambos laterales tienen recuento a lo sumo $r$. Los laterales consecutivos de dos pasos distintos son compatibles y los empalmes por reflexión también.

Para detallar la comprobación de (3), se multiplica por 1000 la diferencia del lado derecho menos el izquierdo. La regla (1), incluyendo el término constante de cada estado, da una cota inferior $ur-v$. El menor coeficiente $u$ entre las 22 desigualdades es 474. A $r=500$ el mínimo de $500u-v$ es 3000, en la segunda desigualdad del tercer tipo, donde se obtiene $664r-329000$. Estos cálculos se reproducen por sustitución en `TenCuts.lean` y `TenArm.lean`. Cada pasada del lema `coreRun` emplea solo las dos desigualdades de sus extremos y la monotonía dentro del tramo. Son once tipos fijos de una construcción, sin partición del conjunto de rangos.

## 4. Tramos exteriores y pegado

En un paso exterior directo $B=z=5$ y $x+y=30r$. El ancho $x$ está entre $75$ y $15r$ porque $D\ge70$, $|h-h'|\le1$ y la suma de las anchuras extremas es $30r-14$. También $y\le30r-75$. Los dos recuentos son a lo sumo $2r-5$. La letra 5 con exceso 1 tiene recuento 5, así que en las dos aristas que la tocan los términos de contacto valen cero. En la arista central se permite que la suma de los dos techos exceda $2r$. Si $k_x=\lceil x/15\rceil$, el contacto cobrado en $x$ es
$$ [y-(2r-k_x)15]_+=15k_x-x, $$
justo la holgura disponible. Se verifica igual en $y$.

La interfaz `Port` permite un recuento mayor que $r$ únicamente si la letra opuesta tiene ancho 5 y el recuento propio no supera $2r-5$. Cualquier letra de ancho 5 tiene recuento a lo sumo 5. Esto garantiza en ambos sentidos los contactos de todas las uniones. La prueba `Segment.realize` da una lista no vacía. `Failure.counter` la transforma en sucesiones periódicas con las condiciones de `HalfCore.Checks` y la suma estricta. La traslación circular incluye el primer y el último índice.

## 5. Por qué importa la paridad

Para $r,t\ge2$ consideremos una porción de cuatro anchuras $(H,x,y,H)$ con excesos $(1,p,p,1)$. Los contactos de las dos letras exteriores se saturan con su propio ancho. Por tanto $x,y\le(2r-H)p$. El contacto entre $x,y$ da $x+y\le2rp$. Escribamos
$$ H_0=t(3r-1)+p-2rp .$$
Como $H+x+y=t(3r-1)+p$, se tiene $H_0\le H$, y también $H_0\le H+2p(r-H)$. Se deduce $H_0\le r$ distinguiendo $H\le r$ y $H>r$. Si $2p<3t$, entonces
$$ H_0-r=(3t-2p-1)r+p-t\ge5t-3p-2>0, $$
una contradicción. El coste $2p+1-3t$ de la terna es al menos $1+(t\bmod 2)$. Los lemas `parity` y `outerCost` formalizan la deducción a partir de las tres desigualdades de contacto y la ecuación de anchuras.

Así el coste uno de los exteriores utilizados para $t=10$ es imposible para $t=9$ en ese mismo patrón. La prueba no generaliza este coste a secuencias con excesos interiores distintos, ni a enlaces arbitrarios. Tampoco decide $t=10$ para $r<500$, en particular el caso positivo $r=12$. La cifra 500 es una condición suficiente de esta construcción. La clasificación analítica completa permanece pendiente.

## Reproducción

Desde el directorio extraído, con Lean 4.37.1, Python 3 y una terminal POSIX

```sh
sha256sum -c SHA256SUMS
sh reproduce18.sh
```

Se incluyen nueve módulos nuevos y el módulo local previo `HalfCore`. Las 46 consultas de axiomas dan tres teoremas sin axiomas, uno con `propext` y `Quot.sound` y 42 con los tres axiomas estándar `propext`, `Classical.choice` y `Quot.sound`. La elección exploratoria de las pendientes se hizo por separado. Las comprobaciones en Python calculan ejemplos directamente con la definición escalar y no se usan como premisas en Lean.
