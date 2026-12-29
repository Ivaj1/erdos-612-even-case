# Erdős 612(ii) · Seis en todos los rangos

**Ivaj · Nota LV.** Investigación, exploración, redacción y formalización con asistencia de IA. Las formas de los precios se buscaron mediante optimización. La prueba usa directamente expresiones explícitas y desigualdades elementales, sin precios tabulados por corte ni el inventario de la v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 55`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 55 --export nota-55` y entre en `nota-55`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y alcance

Sean $r\ge2$, $1\le t\le6$, $d=t(3r-1)$ y $n\ge1$ enteros. Sean $a_i,u_i$ enteros positivos de periodo $n$. Con $k_i=\lceil a_i/u_i\rceil$ y $[v]_+=\max(0,v)$, supongamos
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad k_i\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Las dos posiciones vecinas se cuentan incluso si coinciden módulo el periodo. Entonces
$$
 \boxed{\sum_{i=0}^{n-1}a_i\ge rtn.}
$$
El caso constante $a_i=rt$ da igualdad. La prueba formal conjunta es `E612.Piers.throughSix`. El paso nuevo es `Piers.six` para $t=6$, $r=3,4,5$. Se une a LIV para $6\le r\le15$, a XXVI para $r\ge16$, al rango dos de XXX y a los argumentos de los cinco multiplicadores anteriores. La cota no requiere restringir superiormente cada anchura.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

En adelante $t=6,\ 3\le r\le5$. Todo el paso desde contactos hasta suma cíclica está formalizado, incluidos los cuatro pagos más ajustados. Quedan pendientes otros multiplicadores. En particular esta nota no demuestra el caso $t=9$ desde $r=16$ ni reemplaza la clasificación completa por una demostración puramente analítica.

## 2. Precios y contactos

Usamos las definiciones de LIV. En una ventana $L,x,y,z,R$ sean $p,q,w$ los excesos interiores, $m=p+q+w-18$, $c=rm+6-q$. Entonces
$$
 x+y+z=18r-6+q,\quad L=z+p-q,\quad R=x+w-q,\qquad
 qx\le p(2rq-y),\quad qz\le w(2rq-y). \tag{1}
$$
Las parejas proceden de `HalfCore.fromChecks`. En $r=4$ retenemos también, para algún entero $j$,
$$
 x\le jp,\qquad x+y\le jp+(8-j)q \tag{2}
$$
y su reflejada en $z,w$. Se obtiene (2) descartando uno de los dos sumandos positivos del contacto en $x$ y tomando $j=k_x$.

El corte $(A,B)$ está marcado si $A+B<9r-3$. Con $D=A-B\ge0$ ponemos
$$
\begin{array}{c|c|c}
r&F(A,B)&V(A,B)\\\hline
3&\min(D/6,3/2)&[7-A/3-B]_+\\
4&\min(2D/3,2)&[(34-A-4B)/3]_+\\
5&\min(5D/8,D/3+(14/33)[22-A-3B]_+)&[(142-3A-12B)/12]_+
\end{array}
$$
Sea $P(A,B)=\min(F(A,B),V(A,B))$ en este sector y prolonguemos $P$ por antisimetría. La expresión de $V$ se usa sin ordenar las variables. En Lean `tent` y `reserve` son $264P$ y $264V$.

## 3. Transferencia con dos marcas

En una ventana con $(x,L),(R,z)$ marcados se cumple
$$
 P(R,z)-P(x,L)\le c. \tag{3}
$$
Por reflexión y cambio de signo tomamos $w\le p$. De (1) y las marcas se deducen $q\ge5$ y las implicaciones $m\le5,1,0\Rightarrow q\ge7,8,10$ respectivamente, como en `Dock.low`.

**Débitos.** Si $c<0$, se tiene $10\le q\le20$, $2\le p+w\le9$. Sean $T=q-p-w>0$ y $E=(2q-18)r+6-q$. La eliminación de cada pareja en (1) da
$$
 Tx\le pE,\qquad Tz\le wE,\qquad T(q-p+1)\le wE .
$$
La última se sigue de $L\ge1$. Las posibilidades para $(q,p+w,w)$ se reducen de la siguiente forma. En cada línea $w$ está entre el mínimo indicado y $\lfloor(p+w)/2\rfloor$.
$$
\begin{array}{c|l}
r&(q,p+w,\min w)\\\hline
3&(10,9,2),(11,8,3)\\
4&(10,8,3),(11,7,3),(11,8,2),(12,7,3)\\
5&(10,8,2),(11,6,3),(11,7,2),(12,6,3),(12,7,2),(13,6,3)
\end{array}
$$
Esto se obtiene con $w(T-E)\le-T(T+1)$ y las cotas anteriores, véase `PiersShrink`. Al sustituir en (3), cada posible cara de los mínimos se impone junto con las desigualdades que la hacen activa. Tras eliminar $L,R,y$ por (1), basta la aritmética lineal entera en $x,z$ y, en el rango cuatro, los enteros de (2). La separación en $j\le3$ o $j\ge4$ basta para los casos donde se necesita. `PiersRed` contiene las comprobaciones exactas. La comprobación no enumera valores de las anchuras en estos pasos.

**Créditos.** Para $c\ge0$ necesariamente $m\ge1$. Escribamos $\alpha=q-w,\ \beta=q-p,\ b=p+w-2q$. El cambio de $D$ es $b$. Las pendientes iniciales por $b$, respectivamente $b/6,2b/3,5b/8$, son a lo sumo $c$ por las cotas inferiores de $q$. En el rango cinco, salvo la terna $(10,8,1)$ tratada directamente más abajo, también $(11b+14(\alpha-3\beta))/33\le c$. Así cada rama de $F$ paga el cambio, incluido un posible cruce en sentido creciente por la diagonal gracias a la pendiente inicial. Si se cruza en sentido decreciente basta $c\ge0$. Para $V$ falta
$$
 \alpha-3\beta\le3c\quad(r=3),\quad
 \alpha-4\beta\le3c\quad(r=4),\quad
 \alpha-4\beta\le4c\quad(r=5).
$$
Si el paso está en el sector negativo se usan las desigualdades reflejadas, más débiles por $w\le p$. Para reproducir las salvedades, fijar $p=18+m-q-w$ en la comparación correspondiente. Usar $w\ge1$, $q\ge5$ y las tres implicaciones para $q$. Solo hay que tratar directamente las siguientes ternas $(p,q,w)$.
$$
\begin{array}{c|l}
3&(10,8,1),(9,8,2),(8,8,3),(9,9,1),(8,9,2),\\
 & (12,7,1),(11,7,2),(11,8,1),(10,9,1)\\
4&(10,8,1),(9,8,2),(9,9,1),(8,10,1),(12,7,1),(11,8,1)\\
5&(10,8,1)
\end{array}
$$
En estas ternas se aplica directamente la fórmula del mínimo con (1), las marcas y (2) si procede. La prueba `PiersGain` realiza estas sustituciones. `PiersStep` reúne ambos signos y ambas orientaciones.

El contacto adicional es relevante. En $r=4$, la ventana $(6,13,51,13,6)$ con $(p,q,w)=(4,11,4)$ cumple (1), las dos marcas y $c=-1$. Los dos precios son cero. En (2) se necesitarían simultáneamente $13\le4j$ y $64\le88-7j$, imposibles con $j$ entero. Es una obstrucción local a prescindir de (2) con este precio.

## 4. Entrada con una sola marca

Tomamos $e=1/r$, $X=ex,Y=ey,Z=ez$, $g=1-X/p$, $h=Y/q-1$, $b_0=1-Z/w$, $v=Y-9+3e$. La entrada con solo $(R,z)$ marcado cumple
$$
 we\le v\le pe,\quad -1\le h\le\min(g,b_0)\le1,\quad
 X+Y+Z=18+(q-6)e,\quad q\ge5,\quad p+q+w\ge19 .
$$
La última cota sigue de sumar las parejas si $p+w\le18-q$ y usar $9r-3+w<y\le9r-3+p$. Para $5\le q\le16$, sustituyendo $p\le17-q$ las desigualdades son incompatibles, como demuestra `Piers.enough`.

Escribamos el coste de entrada del reparto de XXVI,
$$
 J=pg^2/2+(X+v)(g-h)+(3q/2+2w)h^2-2(v-we)h+
      2w(1+e+h)(b_0-h).
$$
Poniendo $\delta=p(g-h)+w(b_0-h)=(p+w-q)(1-h)+2q-18-(q-6)e$, se tiene
$$
\begin{aligned}
 2J&\ge ph^2+(1+h)\delta+(3q+4w)h^2-4(v-we)h,\\
 2J&\ge p+q-18-(q-6)e+(18-2q-(q+6)e)h+4w(1+e)-(3+3h+4e)Z.
\end{aligned}\tag{4}
$$
En efecto $pg^2+2X(g-h)=ph^2+p(g-h)(2-g+h)$ y $0\le g-h\le1-h$. Para la primera se retiene $(1+h)w(b_0-h)$ del último término y para la segunda se sustituye $wb_0=w-Z$.


**Signo.** La primera cota de (4) da $J\ge0$ para $h\le0$ o $q\le8$ como en LIV. Para $h>0$, $q\ge9$, da
$$
 2J\ge p+w+q-18-(q-6)e+(18-2q+(4w-q-6)e)h+3wh^2 .
$$
Para $q\ge11$ basta $p\ge3+3(q-9)+3qh$ y $w\ge1$. Para $q=10$ se tiene $p+w\ge10$. En efecto, con $p+w=9$ se sustituye $1\le w\le4$ en (1) y $10r<y\le9r-3+p$, con contradicción por integridad. Así, para $h\le1/9$ basta $2/3-6h\ge0$ y después se usa $p\ge6+30h$.

En $q=9$, si $p+w=11$ se usa $h\le7/27$, y si $p+w\ge12$ basta $2-(11/3)h+3h^2>0$. Si $p+w=10$ la suma de las parejas excluye $r=3$. En $r=5$ se usa $h\le2/15$. En $r=4$ con $w\ge2$ basta $1/4-7h/4+6h^2>0$ y con $w=1$ se tiene $z\le3$ y $y\le42$, de modo que se usa la segunda de (4). Véase `PiersFree`.

**Pago.** Escribimos $V(R,z)=[K-aR-bz]_+/12$ y $R=18r-6+w-y-z$. La segunda cota de (4), multiplicada por $r^2q$, es
$$
 L_*=(p+3q-36)r^2q+12rq+(18r-6)y-(2r+1)qy+4wr(r+1)q-(3y+4q)z .
$$
Para probar $J\ge2(1+e)eV(R,z)$, dado $J\ge0$, basta
$$
 0\le12L_*-4(r+1)q(K-aR-bz). \tag{5}
$$
La expresión de la derecha es
$$
 Uq(p+w-1)+Aq^2+Sq+(O-Tq)y+Wq(w-1)+(Mq-36y)z
$$
donde
$$
\begin{aligned}
 U&=12r^2,\quad A=3U,\quad T=12(2r+1)+4(r+1)a,\quad O=12(18r-6),\\
 W&=48r(r+1)-U+4(r+1)a,\quad M=4(r+1)(b-a)-48,\\
 S&=-36U+144r+48r(r+1)-4(r+1)(K-a(18r-5)).
\end{aligned}
$$
Sea $k=23,31,38$ para $r=3,4,5$ respectivamente. Entonces
$$
 Wq(w-1)+(Mq-36y)z\ge
 2Uq(w-1)+\min(0,(2rM-k^2)q+(12k-M-72r)y).
$$
Si $Mq\ge36y$ es inmediato. En caso contrario usamos $qz\le w(2rq-y)$. La contribución de una unidad de $w$ se acota por la tangente indicada al completar el cuadrado $(6y-kq)^2$. Para el resto basta $144(W-2U)\ge(72r-M)^2$ al completar el cuadrado $(72y-(72r+M)q)^2$. Lo verifica `PiersSlope`.

En la expresión resultante se usa
$$
 p+w-1\ge\max(18-q,y-9r+3),\qquad 9r-1\le y\le18r+q-8 .
$$
Para $q\ge15$ basta expandir y usar que son no negativos $(q-15)^2$, $(q-15)(y-9r+1)$ y $(q-15)(18r+q-8-y)$, junto con $q(p+3(w-1)+9r-3-y)$. Para $5\le q<15$ ambas alternativas son lineales en $y,p,w$ a $q$ fijo. Si (5) falla, las cotas dejan $w=1,\ 9\le p\le14$ y
$$
 \begin{array}{c|c|c}
 r&q&\min y\\\hline
 3&7,8,9&32\\
 4&8,9&42\\
 5&8&52
 \end{array}
$$
Ahora $qz\le2rq-y$ implica $z\le2$ en el primer rango y $z\le3$ en los demás. Al usar de nuevo (1) y (5) quedan exactamente cuatro ventanas, todas con $r=3,\ q=9,\ w=1$. La sustitución en el valor exacto de $J$ da
$$
\begin{array}{c|c}
 (x,y,z,p)&J/(2(1+e)e)-V(R,z)\\\hline
 (22,34,1,10)&3/80\\
 (21,34,2,10)&1/1440\\
 (20,35,2,11)&95/176\\
 (19,36,2,12)&187/192
\end{array}
$$
Se comprueba en `PiersMinor`, `PiersPoints`, `PiersNormal` y `PiersEdge`. Las cuatro sustituciones se verifican con `decide +kernel` y se reproducen independientemente con fracciones en `controls62.py`. Aquí `fine` es 22 veces el lado derecho de (5).

## 5. Cierre y reproducción

Sea $T_0(x,p;y)=pg^2+(2(X+Y)-18+6e)g$, $U_0(x,p)=2(1+e)(p-X)$ y $E_0(x,y)=T_0(x,p;y)+T_0(y,q;x)$. La suma de las dos contribuciones de una capa es $U_0(x,p)$ y las aristas no marcadas tienen $E_0\ge0$ por las parejas. En la entrada,
$$
 J=E_0(x,y)/2+T_0(y,q;z)+U_0(z,w).
$$
Se asigna $2(1+e)eP$ a los cortes marcados y cero a los demás. Con dos marcas el coste disponible es $U_0(x,p)+U_0(y,q)+U_0(z,w)=2(1+e)ec$. Con solo una se usa $J$ o el reflejo. Las marcas tienen separación al menos tres. Cada arista marcada entrega sus dos contribuciones una sola vez, cada vecina su coste entero una vez y las demás a lo sumo dos mitades. La suma telescópica anula el precio, por lo que
$$
 0\le\sum_i E_0(a_i,a_{i+1})=2(1+e)(3-e)(\sum_i a_i-6rn).
$$
La suma se comprueba en `PiersLedger`, `PiersCycle` y `PiersFinal` sin hipótesis sobre la sucesión de tipos ni el residuo del periodo.


Para la comprobación conjunta, `PiersAll` analiza $t\le5$ por `Analytic.throughFive`. Si $t=6$ distingue sucesivamente $r=2$, $3\le r\le5$, $6\le r\le15$ y $r\ge16$. Las cotas no dependen de un supuesto de monotonía.

Con Lean 4.37.1, Python 3 y herramientas POSIX ejecutar desde la carpeta extraída

```sh
sha256sum -c SHA256SUMS
sh reproduce62.sh
```

Se incluyen 97 dependencias, 16 módulos nuevos y 50 consultas de axiomas de los nuevos lemas públicos, todas con `propext`, `Classical.choice` y `Quot.sound`. Los controles de Python son independientes. La equivalencia previa con grafos se cita y no se recompila la v30.
