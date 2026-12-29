# Erdős 612(ii) · Precio cuadrático del descenso y obstrucción para precios separados

**Ivaj · Nota LXXIII.** Asistencia de IA en investigación, experimentación, programación, verificación y exposición. Se utilizan las reducciones de LXI–LXIX, LXXI y LXXII. Esta nota no usa los certificados de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 73`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 73 --export nota-73` y entre en `nota-73`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $t=9$ y $r\ge16$, si $K$ es la pérdida neta desde un máximo del saldo de un camino superior hasta el corte anterior al cruce, se prueba
$$
 K\le F(X)-F(Y)-F(C)+F(D)\le \frac{22287}{28000}n,\qquad
 n=\begin{cases}r-1&16\le r<50,\\ r-2&r\ge50.\end{cases} \tag{1}
$$
Aquí $(X,Y)$ es el máximo, $(C,D)$ el último corte superior y $F$ una función cuadrática por tramos. La prueba incluye todas las devoluciones. El mismo precio reparte el cruce entre ambos lados y se obtiene una implicación formal hasta la palabra cíclica para $r\ge26$, condicionada al pago de la entrada.

**El pago de entrada así planteado es falso.** Damos una familia infinita que lo refuta para cada $r$ par desde 80. Después se demuestra que ninguna sustitución por una función creciente arbitraria en $F(x)-F(L)$ cumple las tres exigencias de esta estrategia en todos los rangos. Se da incluso una obstrucción para $f(x)-g(L)$ con $g$ completamente libre, bajo una condición en un solo punto diagonal y con $f$ no decreciente. Las dos obstrucciones usan únicamente pasos negativos de centro 15 para comparar los precios dentro del descenso.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.

## 2. Ventanas y etapas

Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$, ponemos
$$
 \alpha=q-w=x-R,\quad \beta=q-p=z-L,\quad
 m=p+q+w-27.
$$
Se tiene $x+y+z=27r-9+q$ y $qx+py\le2rpq$, $qz+wy\le2rqw$. La ventana auxiliar exige además el contacto en $y$ y los dos contactos laterales con $y$.
En esta nota $n$ es la escala de (1). Un camino superior satisface $x\ge L$ en todos los cortes. La suma de $m$ es su saldo. Se usa el modelo auxiliar `Bank.Window`. Los contactos exteriores adicionales que exige la palabra se pueden descartar en esta dirección de la reducción.

Una etapa de LXXI comienza con una ventana de saldo $-v\le0$, seguida de un camino cuyo saldo $u$ está entre 0 y $v$ y cuyas sumas parciales no exceden $u$. Con extremos $(x,L),(U,V)$ y pérdida neta $k=v-u$, LXXI prueba
$$
 a=x-U\ge0,\quad b=V-L\ge0,\quad va\ge k\alpha,\quad vb\ge k\beta .
$$
El tramo posterior a un máximo puede dividirse en etapas tomando cada vez un máximo del saldo restante a partir del corte siguiente. Esta división se realiza en `Lake.splitPath`. No limita la longitud ni los cambios de signo de las devoluciones.

## 3. Comparación local de las pendientes

Para $(a_i,c_i)$ iguales a
$$
 (1,3600),(3,625),(6,400),(9,280),(13,216),(18,154),(24,350)
$$
se definen
$$
 f(x)=\frac{\sum_i c_i[a_i n-4x]_+}{52500n},\qquad
 F(x)=\frac{\sum_i c_i((a_i n)^2-[a_i n-4x]_+^2)}{420000n}.
$$
Así $F'=f$ y $f$ es no negativa y decreciente en sentido amplio. En particular $F(0)=0$, $f(0)=13/28$ y $F$ vale $22287n/28000$ desde $6n$.

Si $t'=x/n\ge0$, la poligonal satisface
$$
 f(x)\ge\frac{6-t'}{5(3+t')},\qquad
 f(x)\ge\frac{13-2t'}{28(1+t')}\quad\text{si }t'\le11/2 .
$$
Para la primera basta comparar en los extremos de cada tramo hasta 6 por convexidad de la fracción. Para la segunda se compara directamente hasta $3/4$. Entre $3/4$ y $11/2$ la primera fracción domina la segunda, pues $6t'^2-35t'+9\le0$. Véase `TideRate`.

Afirmamos que, si $v=27-p-q-w>0$, entonces
$$
 \boxed{v\le (q-w)f(x)+(q-p)f(z).} \tag{2}
$$
Por las dos parejas y las marcas, $14\le q\le24$. Con $d'=q-p-w$ y $E=2q-27$ se tiene $v=d'-E$. Las parejas dan $qx\le p(x+z+Er+9-q)$ y su reflejo. Sumando y sustituyendo se obtiene
$$
 d'x\le p(Er+9-q),\qquad d'z\le w(Er+9-q).
$$
Para $q=14$, $d'\ge2$ y $p,w\le11$. Resulta $x/n\le p/d'\le11/2$ y lo mismo para $z$ con $w$. Al aplicar la segunda fracción, con pesos $d'+p$ y $d'+w$, la cota es $(26d'-2p-2w)/28=d'-1=v$.

Para $q\ge15$, sea $u'=33q-447\ge48$. Se cumple $16(Er+9-q)\le u'n$. Con $n=r-2$ la diferencia es $(q-15)(r-50)$. Con $n=r-1$ es esa misma expresión más $u'$, no negativa en los rangos en que se usa. En consecuencia $x/n\le pu'/(16d')$, con una desigualdad análoga para $z$. Escribamos $A=48d'+pu'$, $B=48d'+wu'$ y $S=A+B$. Por la primera fracción,
$$
 5A f(x)\ge96d'-pu',\qquad 5B f(z)\ge96d'-wu'.
$$
El resto se deduce de dos identidades. En ellas se abrevia $d'$ por $b$ y $u'$ por $u$.
$$
\begin{aligned}
 &S\big((b+p)(96b-pu)B+(b+w)(96b-wu)A\big)\\
 &\quad -(q+b)(192b-(p+w)u)AB=144b^2 u(u-48)(p-w)^2,\\
 &(q+b)(192b-(p+w)u)-5Sv\\
 &\quad=3(q-15)\big(66b^2+(1629-165q)b+99q^2-1341q\big).
\end{aligned}
$$
El discriminante del último trinomio en $b$ es $9(121q^2-20394q+294849)$, negativo para $16\le q\le24$. En $q=15$ el factor exterior se anula. Esto prueba (2) sin recorrer las ternas. Véanse `TideAverage` y `TideLocal`.

## 4. Etapas, cruce y entrada

Escribimos $P(x,L)=F(x)-F(L)$. Por concavidad, $F(x)-F(U)\ge a f(x)$. Para $v>0$ tenemos $F(V)-F(L)\ge(k/v)\beta f(z)$. En efecto, si $V\le z$ basta usar $b\ge(k/v)\beta$ y $f(V)\ge f(z)$. Si $V>z$ se integra solo hasta $z$ y se usa $k\le v$. Luego
$$
 P(x,L)-P(U,V)\ge (k/v)(\alpha f(x)+\beta f(z))\ge k.
$$
Para $v=0$ basta la monotonía, ya que $k=0$. La suma telescópica da (1). La formalización entera usa la escala $420000n$ en `Tide.potential` y `Tide.allStages`.

Un cruce lleva $(x,L)$ con $x\ge L$ a $(R,z)$ con $R\le z$. Para $m<0$, la misma estimación da
$$
 -m\le P(x,L)+P(z,R),\qquad 0\le 2P(z,R)\le z-R . \tag{3}
$$
La segunda parte usa $f(0)<1/2$. En la primera desigualdad se suman los precios de los dos cortes.

Para $r\ge26$ considérese la siguiente hipótesis de entrada, con $j(A,B)$ el precio entero de LXIV. Para todo camino superior de una marca $(A,B)$ a $(X,Y)$ cuyo saldo total $H$ sea máximo entre los saldos parciales, incluido el inicial cero, y para el que en $(X,Y)$ esté disponible alguna ventana negativa, se pide
$$
 2P(X,Y)\le2H-j(A,B). \tag{4}
$$
Si se paga (4), para todo prefijo superior hasta el cruce, de saldo $M$, se tiene
$$
 b=2M-j(A,B)\ \ge\
 \begin{cases}
 2P(x,L)&m<0,\\
 -m&m\ge0.
 \end{cases} \tag{5}
$$
En efecto, se elige el máximo como en `Basin.lastPeak`, pasando al prefijo las etapas iniciales con $k=0$. Si queda alguna etapa, su primer paso tiene saldo negativo y (1) da $b\ge2P(x,L)\ge0$. Si se agotan y el cruce tiene saldo negativo se aplica (4) en el cruce. Si se agotan y $m\ge0$, un incumplimiento de (5) contradiría `Lake.noRefund`, pues implicaría $\min(r-4,3r-78)<0$.

Por (3) y (5), $b+2m+z-R\ge0$. Si el cruce queda entre dos prefijos superiores, el segundo leído en orden inverso con las anchuras intercambiadas, $b+2m+b'\ge0$. El primer caso se concatena con el resto usando $2M_{\rm resto}\ge\Delta(x-L)$, consecuencia de `Bank.coast`. En el segundo se cancela el precio del mismo cruce. El ensamblaje con los tramos unilaterales y los huecos de LXIV, LXVI está formalizado en `TidePay` y `TideComplete`. El teorema `Tide.criterion` da $\sum_i a_i\ge9rN$ **bajo (4)**. Esta hipótesis se refuta a continuación.

## 5. Una llegada que impide (4)

Sea $r=2k$, $k\ge40$. Desde $(26k-9,2k-1)$ usamos $k-3$ veces $(p,q,w)=(14,13,1)$ y dos veces $(13,14,1)$. Todas tienen saldo uno. En el tramo de centro 13, para $k+3\le L\le 2k-1$ se tiene
$$
 x=12L+2k+3,\quad y=52k+2-13L,\quad z=L-1,\quad R=x-12.
$$
Los índices de contacto son $\lceil x/14\rceil,4k+1-L,L-1$. Sustituyendo en los contactos laterales y central se comprueba la admisibilidad. Para el contacto central la contribución derecha es cero y la izquierda a lo sumo 11, justo la holgura disponible. El tramo termina en $(14k+27,k+2)$. Tras los dos pasos siguientes se alcanza
$$
 X=14k+1,\qquad Y=k+4,\qquad H=k-1.
$$
En esa marca está disponible $(9,16,1)$ hacia $(14k-14,k+11)$, de saldo $-1$. Para verificar los centros de al menos 14 se usa el criterio de LXVII, que equivale al modelo auxiliar con las marcas, positividad e identidades de la ventana. Las dos desigualdades son
$$
 (q-p)\lceil x/p\rceil\le(2q-27)r+9-q+z,\qquad
 (q-w)\lceil z/w\rceil\le(2q-27)r+9-q+x .
$$
En el inicio el término `Beam.reach` se anula y la reserva es a lo sumo $2k-1$. Por tanto $j(26k-9,2k-1)\ge0$. La entrada (4) obligaría a $P(14k+1,k+4)\le k-1$. Sin embargo
$$
 420000(2k-2)P(14k+1,k+4)=1022820k^2-3383640k+3170820
 >420000(2k-2)(k-1).
$$
Véanse `TideExample` y `TideLimit`. En $r=80$ el precio es $8357429/182000$ y el saldo 39. La llegada se comprueba dentro del modelo de ventanas, sin afirmar que sea el tramo inicial de una palabra periódica deficitaria.

## 6. Obstrucciones para funciones arbitrarias

La siguiente comparación ya no usa la fórmula cuadrática. Sea $P$ un precio sobre marcas y supóngase que se le exige (4) y, para cada ventana negativa con $q=15$, $x\ge L$ y $R\ge z$,
$$
 12-p-w\le P(x,L)-P(R,z). \tag{6}
$$
Son casos especiales del pago de una etapa, sin devolución. Si $P(x,L)=f_0(x)-g_0(L)$, para una familia con
$$
 x_i=x-i(15-w),\quad z_i=z-i(15-p),\quad 0\le i<h,
$$
se toman $R_i=x_{i+1}, L_i=z_{i+1}$. Entonces (6) implica
$$
 h(12-p-w)\le f_0(x)-f_0(x_h)+g_0(z)-g_0(z_h). \tag{7}
$$
Aquí los $z_i$ **decrecen** al aumentar $i$. Los pasos son pruebas independientes de (6). No se concatenan las ventanas de esta familia en un descenso.

### 6.1. Una sola función

Sean $a\ge1$ entero y $r=860a+2$. Tomamos las siguientes cinco familias en (7).

| $p$ | $w$ | $h$ | $x$ | $z$ |
|---|---|---|---|---|
| 6 | 2 | $20a-1$ | $2100a$ | $610a$ |
| 7 | 2 | $30a$ | $2945a$ | $850a$ |
| 5 | 3 | $25a$ | $1840a$ | $1100a$ |
| 7 | 3 | $55a$ | $3605a$ | $1540a$ |
| 7 | 4 | $55a$ | $4405a$ | $2540a$ |

La admisibilidad para todo índice y todo $a$ se demuestra por desigualdades lineales enteras en `TideChain`. En las dos comparaciones con techos basta comprobar el primer índice, pues $15-w\ge p$ y $15-p\ge w$. Ambos techos bajan por lo menos una unidad por índice. Las marcas y la positividad se comprueban en los extremos.

Poniendo $f_0=g_0$, los diez intervalos de (7) tienen interiores disjuntos dentro de $[430a+5,6020a+15]$. Los huecos tienen extremos
$$
 (430a+5,430a+9),\quad(1840a,1840a+13),\quad(2540a,2555a),\quad
 (3605a,3800a),\quad(4405a,6020a+15).
$$
Cada hueco es una marca superior con las coordenadas en orden inverso. Si el precio es no negativo en las marcas superiores, al sumar resulta $P(6020a+15,430a+5)\ge435a-4$. Para $k=430a+1$, (4) exige a lo sumo $430a$. Esto es imposible. La prueba formal `Tide.noDifference` no exige regularidad de $f_0$.

### 6.2. Dos funciones independientes

Ahora $a\ge4$, $r=190a+4$. Usamos las seis familias siguientes, verificadas en `TideSecond`.

| $p$ | $w$ | $h$ | $x$ | $z$ |
|---|---|---|---|---|
| 9 | 1 | $3a-1$ | $1012a$ | $113a$ |
| 6 | 2 | $5a$ | $485a$ | $158a$ |
| 8 | 2 | $9a$ | $903a$ | $221a$ |
| 6 | 3 | $6a$ | $557a$ | $275a$ |
| 7 | 3 | $8a$ | $786a$ | $339a$ |
| 6 | 4 | $9a$ | $656a$ | $420a$ |

Los intervalos de $g_0$ cubren sin huecos $[95a+6,420a]$. Los de $f_0$ cubren $[420a,656a]$, $[690a,903a]$ y $[970a+14,1012a]$. La suma de los miembros izquierdos de (7) es $96a-2$. Con $k=95a+2$, (4) da $P(1330a+29,95a+6)\le95a+1$. Por tanto, si $P(420a,420a)\ge0$, necesariamente
$$
\begin{aligned}
 a-3 &\le f_0(656a)-f_0(690a)+f_0(903a)-f_0(970a+14)\\
     &\quad + f_0(1012a)-f_0(1330a+29).
\end{aligned}
$$
Así queda descartada toda $f_0$ no decreciente, aun dejando $g_0$ libre. Por ejemplo, para $a=4$ los dos presupuestos son 382 y 381. Las funciones pueden depender del rango. La formalización `Tide.reversal` y `Tide.noSeparated` usa precios racionales. La suma escrita aquí vale también para reales.

## 7. Alcance y reproducción

(1) y (3) valen sin la condición de entrada. Las obstrucciones prueban que hay que usar información adicional para aprovechar simultáneamente el descenso y la entrada. En particular, los intervalos de (7) se pueden sumar para un precio separado porque se cancelan los extremos de cada coordenada por separado. Su orden puede ser incompatible con el orden que exige un camino real. No se ha descartado un precio genuinamente bivariado, una regla dependiente de la historia o un reparto conjunto que reemplace (4). Sigue abierta la demostración analítica completa.

El paquete incluye 14 módulos Lean nuevos y 180 dependencias. Se usan Lean 4.37.1 y Python 3 con las aserciones habilitadas. Las 74 consultas de axiomas de los módulos nuevos devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. Las pruebas no dependen de la exploración por optimización lineal que ayudó a localizar las familias, ni de los ejemplos ejecutables de `controls80.py`. Tras extraer el paquete en una carpeta vacía, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce80.sh
```
