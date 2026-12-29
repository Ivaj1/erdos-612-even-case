# Erdős 612(ii) · Cuatro planos de contacto y compensación de los presupuestos pequeños

**Ivaj · Nota LXXIX.** Asistencia de IA en investigación, exploración, formalización y redacción. Los teoremas nuevos se apoyan en la descomposición de LXIV y LXXI, en el reparto del cruce de LXXIV y en la reserva de LXXVIII. Las demostraciones de esta nota son independientes de las comparaciones de perfiles de LXXV y de la certificación de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 79`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 79 --export nota-79` y entre en `nota-79`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sea $t=9$. En el modelo superior se considera una llegada cuyo saldo terminal $H$ es máximo entre sus sumas parciales, con una ventana negativa disponible en el extremo. Escribamos $b=2H-j(A,B)$ para el presupuesto doble tras descontar el precio inicial de LXXVIII. Se prueba en `Breaker.lowBudget` que, si
$$
 \boxed{r\ge300,\qquad 100b\le19r-900,} \tag{1}
$$
se paga **cualquier descenso posterior y su parte del cruce**. No se restringen la longitud, el número de cambios de centro ni la posición de las pérdidas y devoluciones. El valor 300 es un límite suficiente de la prueba. No se propone como umbral del problema.

El argumento usa el mínimo de cuatro planos y un ajuste por el coste aún disponible. La igualdad en cada cambio de plano procede de un contacto con centro 14. Una vez alcanzada la región de la prueba, las únicas primeras ventanas de etapa de saldo negativo son $(6,15,5)$ y $(5,16,5)$. La conclusión incluye los cruces negativos en esa región.

Se obtiene también una desigualdad cuadrática para todos los caminos superiores desde $r=16$, con un término positivo por la variación total de sus saldos. Se dan criterios de pago que dependen de la diferencia y del producto de las anchuras. Ambos argumentos se reúnen en `Breaker.remaining`, que comienza en una palabra cíclica hipotéticamente deficitaria. **La clasificación analítica completa sigue abierta.**

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$ ponemos
$$
 \alpha=x-R=q-w,\quad\beta=z-L=q-p,\quad m=p+q+w-27,\quad
 x+y+z=27r-9+q.
$$
Para los pasos de la llegada se imponen los contactos de las ventanas de LXVII y las dos marcas, $(x,L)$ y $(R,z)$. El inicio es $(A,B)$ con $A\ge B$. Todo saldo parcial a partir de él, incluido el inicial cero, es a lo sumo el saldo final $H$. En `Lake.Below` el coste del camino y la cota de los saldos parciales son ambos $H$, y $N$ denota allí la suma de las partes negativas con signo cambiado. La ventana negativa disponible en el extremo no se incluye en la llegada.

Ponemos $E=2q-27$, $s=\alpha+\beta$, $D=x-L$, $v=-m$. Las parejas de una ventana dan
$$
 (q-p)x\le p(Er+9-p+L),\qquad (q-w)z\le w(Er+9-q+x).
$$
Para $m\le0$ se tiene $q\ge14$, $\alpha,\beta\ge2$ y $x\le p(r-1)$ por el contacto entero. Para $m<0$ se añaden
$$
 14\le q\le24,\qquad e=q-p-w=E+v,\quad F=Er+9-q,\qquad
 ex\le pF,\quad ez\le wF,\quad 2x\le15r. \tag{2}
$$
Toda ventana superior satisface $\alpha+m=p+2q-27\ge2$.

Una etapa toma una ventana de saldo $-v\le0$ y un camino de devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. La etapa completa tiene sus saldos parciales a lo sumo cero. La primera coordenada disminuye y la segunda aumenta. Si $k>0$, la caída de $D$ es al menos $ks/v$ por LXXI. Un descenso es una concatenación de etapas. En el cruce $R\le z$ el cargo doble es $2vD/(D+z-R)$ si $v>0$ y $v$ en otro caso. En el primer caso el denominador es $s$. Ambos lados del cruce pagan en total exactamente $2v$ en unidades dobles. Decir que un presupuesto financia el descenso significa que, para cualquier descenso de pérdida $K$ y cualquier cruce al final, el cargo doble es a lo sumo $b-2K$.

## 2. Cuánto presupuesto exige la entrada

Supongamos $r\ge80$. Del precio de LXXVIII sabemos que $j\le7$ y
$$
 A+B\ge14r-58+j\quad\text{o}\quad
 2A+B\ge27r-64+j\quad\text{o}\quad
 A+2B\ge27r-103+2j. \tag{3}
$$
Tomemos el origen $(x,L)$ de la primera ventana de saldo no positivo, eventualmente la ventana posterior a la llegada. Escribamos $I$ para el saldo de la parte anterior, estrictamente positiva paso a paso. Se tiene $0\le I\le H$. Como $p-w\le14m$ y $2\alpha-\beta\le25m$ en cada paso positivo, se obtiene
$$
 A+B\le x+L+14I,\qquad 2A+B\le2x+L+25I. \tag{4}
$$
La segunda desigualdad procede de LXXVIII. Para la primera se sustituye $p=27+m-q-w$ con $w\ge1$. Las cotas de `Hill.low` para $q=7,8,9,10,11,12,13$ son, respectivamente, $p+w\ge99,38,26,21,18,16,15$. Para $q\ge14$ basta $m\ge1$.

El primer contacto de saldo no positivo da
$$
 x\le12(r-1),\quad x+L\le13r-15,\quad 2x+L\le25r-27 . \tag{5}
$$
En efecto $x+z\le(p+w)(r-1)$ y $\beta\ge2$. Por (3)–(5), $B\le A$, $I\le H$ y $j\le7$,
$$
 \boxed{b\ge1,\qquad 7b\ge r-85.} \tag{6}
$$
Para la tercera rama se puede usar $2(A+2B)\le3(A+B)$. Las pruebas son `Shoal.firstCost` y `Shoal.available`. En particular el cruce de presupuesto cero de la sección 6 de LXXVIII queda excluido como máximo de una llegada.

## 3. Cuatro planos enlazados por contactos

Pongamos $c=r+8$ y definamos
$$
 V(x,L)=\min\left\{x+2L,\ \frac{68x+187L-9c}{77},\
                  \frac{17x+68L-5c}{22},\
                  \frac{578x+3757L-280c}{858}\right\}. \tag{7}
$$
Se usa `Breaker.value` $=6006V$. Las pendientes, expresadas como razón del coeficiente de $L$ al de $x$, son $2,11/4,4,13/2$. Las tres últimas anulan el cambio en el paso neutro de centro $14$ y $w=3,2,1$ respectivamente. Los planos contiguos coinciden en $11L=3(x+c)$, $6L=x+c$ y $13L=x+c$. Estas rectas son precisamente los límites en el extremo final de la pareja derecha
$$
 (14-w)z\le w(R+r-5+14-w)
$$
con la relajación común $14-w-5\le8$.

Sea $T=(35r-100)/3$ y definamos
$$
 \lambda(x)=8+9\,\mathbf1_{2x>15r},\qquad
 Q(x,h)=8h+9\big([x+h-15r/2]_+-[x-15r/2]_+\big).
$$
En una llegada al máximo, $h$ es el saldo total que aún falta para alcanzarlo. Las dos condiciones que se conservan son
$$
 100(x+h)\le1203r,\qquad V(x,L)-Q(x,h)\ge T. \tag{8}
$$

**Inicio.** En el primer contacto de la sección 2, bajo (1), se cumple (8) con $h=H-I$. La comprobación de `Breaker.certify` es lineal. Para hacerla, la última alternativa de (3) implica la primera en este rango, pues $j=2H-b\ge-b$. Usamos $S=x+L$ y $U=2x+L$. De (3) y (4) resulta
$$
 14r-58+j\le S+14I \quad\text{o}\quad 27r-64+j\le U+25I.
$$
Al sustituir $2H=b+j$, $j\le7$ y (1) se deduce $100(x+h)\le1203r$ por (5). Por el contacto de LXXII,
$$
 \min\{U-12r+36,2U-33r+22,3U-50r+10\}\le13L .
$$
En cualquiera de las dos alternativas, esto da $x\le6L+6r-18$. En efecto para que $x>6L+6r-18$ se tendrían $S<7x/6-r+3$ y $U<13x/6-r+3$. Las cotas inferiores en $S$ o $U$ implican entonces $U\ge21r+14$, de modo que el mínimo es su primer término. Finalmente se sustituyen $L=S-x$ o $L=U-2x$ en cada plano. Su coeficiente de $x$ en estas coordenadas es negativo, de manera que basta tomar
$$
 x\le\min(12(r-1),(6S+6r-18)/7)
 \quad\text{o}\quad
 x\le\min(12(r-1),(6U+6r-18)/13)
$$
respectivamente. Con $S\le13r-15$, $U\le25r-27$ y $0\le I\le H$ se obtiene $V\ge T+17(H-I)$. Como $Q(x,h)\le17h$ para $h\ge0$, queda probado (8). En el código se usan las formas enteras sin redondear los cocientes.

## 4. Conservación y pago hasta el cruce

Para $r\ge300$, $100x\le1203r$, $L\le x$ y $V(x,L)\ge T$, se tiene
$$
 V(x,L)\le V(R,z)+\lambda(x)m . \tag{9}
$$

**Pasos neutros.** Si $q+w\ge18$ entonces $2\beta\ge\alpha$ y ninguno de los planos disminuye. Quedan $q=14$ con $w\le3$, $q=15$ con $w\le2$ y $q=16$ con $w=1$. Por (7), $x\ge T/3$. La pareja derecha en el extremo final permite tomar un plano de pendiente al menos $\alpha/\beta$ al calcular el mínimo allí. Para $q=14$ se usa directamente el límite de la sección 3. Para $(q,w)=(15,1),(15,2),(16,1)$, la pareja da, respectivamente,
$$
 14z\le R+3r+8,\quad 13z\le2(R+3r+7),\quad 15z\le R+5r+8.
$$
Con $R\ge T/3-15$ se deduce $6z\le R+c$ en el primer caso y $11z\le3(R+c)$ en los otros dos. Los planos activos tienen pendiente al menos $4,11/4,11/4$, respectivamente. El plano escogido en el extremo final no baja y su valor inicial domina al mínimo inicial. Es `Breaker.still`.

**Pasos positivos.** Para cada plano $ax+lL+d$ basta
$$
 a(q-w)-l(q-p)\le\lambda(x)(p+q+w-27). \tag{10}
$$
Se dan los detalles de la reducción a desigualdades lineales en `Breaker.gainAux`. Para $2x>15r$ se sustituye $\lambda=17$. Con las cotas de `Hill.low` de la sección 2 y $p,w\ge1$ solo falta excluir $(p,q,w)=(15,12,1)$. Esa terna exigiría $11(L-3)\le x-3r-3$. Al usar $100x\le1203r$ en el cuarto plano de (7) se obtiene un valor estrictamente inferior a $T$.

Para $2x\le15r$ se sustituye $\lambda=8$. Si $q\ge14$ solo falta $(13,14,1)$, imposible por $13(L+1)\le x+r-5$ y $x+2L\ge T$. Si $q\le13$ y $q<w$, las cuatro desigualdades siguen de `Hill.low`. Si $w\le q\le9$ las parejas darían $x\ge(27-2q)r+q-9>15r/2$. Para $10\le q\le13$ y $w\le q$ se utiliza además
$$
 2p(27-2q)<15(p+w-q),
$$
de `Lake.line`. Sustituyendo los cuatro valores de $q$ en (10) solo hace falta excluir $q=13,w\le2,p\le16$. En ese caso $(13-w)z\le w(x-r-4)$ y $z\ge L-3$ contradicen $x+2L\ge T$. El argumento no impone un máximo al saldo positivo.

**Pasos negativos.** La cota de la sección 5 para $v\ge2$ exigiría $7(x+L)\le45(r-1)$, imposible porque $3(x+2L)\ge35r-100$ y $L\le x$. Por tanto $v=1$. Para $q\ge19$ basta $x+z\le(p+w)r\le7r$ y para $q=14$ basta $x+z\le6(r-5)$. En $15\le q\le18$ usamos sucesivamente
$$
 ex\le pF,\qquad e(x+2z)\le(p+2w)F,\qquad z=L+q-p .
$$
Con $q=15$, la primera desigualdad excluye $p\le5$ y la segunda $p\ge7$. Para $q=16$ quedan excluidos $p\le4$ y $p\ge7$. Si $p=6,w=4$ entonces $3(x+2L)\le35r-109$, que tampoco basta. Para $q=17,18$ se excluyen $p\le4$ y $p\ge5$. Así solo quedan
$$
 (p,q,w)=(6,15,5)\quad\text{o}\quad(5,16,5). \tag{11}
$$
En ambos casos $2x\le9r$, $s\ge19v$ y el mínimo de (7) en ambos extremos lo da el primer plano. Su aumento es $8$ u $11$. Esto demuestra (9) por `Breaker.rigid` y `Breaker.loss`.

**Caminos.** Con $0\le h$ y $m\le h$ se tiene $R\le x+m-2$ y
$$
 Q(R,h-m)\le Q(x,h)-\lambda(x)m.
$$
La última desigualdad se obtiene escribiendo $Q$ como integral de la función no decreciente $\lambda$ y desplazando el intervalo de longitud $h-m$ hacia la derecha hasta que su extremo sea $x+h$. Se compara con la integral de $x$ a $x+h$. La misma comparación vale para $m<0$. Por (9) se conserva (8), hasta $h=0$ en el máximo. Por (11), en el máximo $2X\le9r$. Luego $2(X-Y)\le11r/6+100/3\le19b$ por (6) y $r\ge300$.

Cada etapa empieza en (8) con $h=0$ y termina en (8) con $h=k\ge0$. Por $Q\ge0$ puede volver a tomarse $h=0$ y disminuir el presupuesto doble en $2k$. Si $k=0$ la diferencia $D$ no aumenta. Si $k>0$, por (11) y LXXI su disminución es al menos $19k$. Sigue valiendo $2D\le19b$ para el presupuesto restante. Un cruce negativo tiene cargo doble $2vD/s\le2D/19$, y un cruce no negativo tiene cargo no positivo. Esto concluye la demostración de (1) sin condición sobre el número de etapas ni sus devoluciones.

## 5. Una cota de anchura que solo usa el tamaño de la pérdida

En lo que sigue basta $r\ge16$. Para una ventana negativa, de (2) se deduce
$$
 (E+v)(x+z)\le(27-q-v)(Er+9-q).
$$
Si $v\ge j$ para $j=1,2,3,4$, son válidas respectivamente las cuatro cotas
$$
 x+L+v+2\le K_j(r-1),\qquad (K_1,K_2,K_3,K_4)=(25/3,45/7,5,35/9). \tag{12}
$$
En efecto, para $K_j=a/c$ basta demostrar $c(27-q-v)E\le a(E+v)$. El exceso del segundo miembro sobre el primero es creciente en $v$. En $v=j$ se factoriza, en el mismo orden, como
$$
 (q-16)(6q-91),\quad(q-16)(14q-225),\quad
 (q-16)(2q-33),\quad(q-16)(18q-299).
$$
Son no negativos por integridad de $q$. Si $q\le18$, $F\le E(r-1)$ y $\beta=E+v+w\ge v+2$. Si $q\ge19$, usamos $F\le Er$ y $\beta\ge v+11$ con $K_j\le9$. Véase `ShoalSpan`.

Más generalmente `Shoal.limit` pide $n\ge2$, $1\le c\le a\le9c$ y
$$
 q\ge14,\ v\ge1,\quad 3q-27+v<nv
 \quad\Longrightarrow\quad c(27-q-v)E\le a(E+v). \tag{13}
$$
En este caso la cota $c(x+L+v+2)\le a(r-1)$ vale cuando $s<nv$, pues $s=3q-27+v$. En particular sirven los pares $(n,a/c)=(7,35/9),(10,5),(19,45/7),(22,33/4)$, así como $(n,25/3)$ para cualquier $n\ge2$. Por ejemplo $s<19v$ implica $v\ge2$ o $v=1,q=14$. Para $s<22v$ con $v=1$ solo quedan $q=14,15$.

## 6. Una desigualdad cuadrática para todos los caminos superiores

Se da otra herramienta, independiente de (1) y sin la hipótesis $V\ge T$. Escribimos
$$
 \begin{aligned}
 P(x,L)&=104(x+2r)L+\left[4(x+3r)^2-441r^2\right]_+,\\
 \mu(x)&=104(x+2r)+26r\,d(x).
 \end{aligned}
$$
La función escalonada $d$ comienza en cero y pasa a $2,9,26,84,164,224$ justo al superar $x/r$ los valores $1,3,11/2,15/2,9,45/4$. La desigualdad de `Shoal.terrain` es
$$
 P(x,L)\le P(R,z)+\mu(x)m,\qquad L\le x,\quad z\le R. \tag{14}
$$

**Verificación local.** Definamos
$$
 M=(w+E)(x+2r)-\alpha z,\qquad G=13M-\alpha(x+3r).
$$
El incremento de $(x+2r)L$ es $M-(x+2r)m$. Si $2x\le15r$ basta $4M+r\,d(x)m\ge0$. En el otro caso basta $4G+13r\,d(x)m\ge0$ por la identidad de la diferencia de cuadrados, que deja además $4\alpha^2$ a favor.

Para $q\ge14$ se tiene $G\ge0$. En efecto la pareja derecha y, cuando $q>w$, $z\le R\le x$ dan
$$
 G\ge ax+br+13(q-9)w,\qquad G\ge cx+fr,
$$
donde
$$
 a=25q-351+w,\quad b=49q-702+(380-26q)w,\quad
 c=27w+12q-351,\quad f=29w+49q-702.
$$
Para $q=14$ la primera cota es $(w-1)(x+16r)+65w$. Para $q\ge15$ se tiene $a,f>0$ y, con $u=q-15$,
$$
 \frac{af-bc}{13}=(24w+49)u^2+(54w^2-375w+768)u+23w^2-144w+495>0.
$$
Si $c<0$ se suman las dos cotas con pesos $-c,a$. Si $c\ge0$ basta la segunda. Para $q\le w$ el signo de $G$ es inmediato. Se sigue $M\ge0$ en todos estos casos. Esto cubre las ganancias y los pasos neutros con $q\ge14$.

Para $m<0$ solo hay que trabajar en $2x\le15r$. Se tiene
$$
 M\ge E(x+2r)+(29-2q)wr+(q-9)w\ge E(x+(2-w)r)+2wr. \tag{15}
$$
Cuando $q=14$ resulta $M\ge x+3r$. Si $x>r$, (2) obliga a $v\le5$ para ese centro. Para $q\ge15$ y $r<x\le3r$, se obtiene $M\ge5r$ usando (15) si $w\le3$ o si $w=4$ y $x\ge2r$. Para el resto se usa $z\le x$ en la definición de $M$. Esto paga $d=2$. Para $3r<x$ y $11r<2x$ se usan, respectivamente,
$$
 p\ge4,\quad3e<pE,\qquad\text{y}\qquad p\ge6,\quad11e<2pE .
$$
En el primer intervalo se separan $q=14,15,16,17$ y $q\ge18$ en (15) para obtener $4M\ge9rv$. En el segundo se excluye $q=14$, se toma $q=15$ o $q\ge16$ y resulta $4M\ge26rv$. Las sustituciones con $p+w\le26-q$ se detallan en `ShoalLoads` y `ShoalHeavy`.

Para $q\le13$ se tiene $m\ge1$. Si $w>q$ basta el signo de $M$ cuando $w+E\ge0$. En los casos que quedan, $q=7,8$, las cotas de `Hill.low` y $(27-2q)r+p-9<2x$ dan $m\ge19$, $d(x)\ge26$ y $M\ge-5(x+2r)$. Para $w\le q$ y $10\le q\le13$, sea $l$ el techo de $x/r$ del intervalo de $d$ que se usa, con último techo $27/2$. Se sustituye $p(27-2q)<l(p+w-q)$ y se comprueba la desigualdad lineal
$$
 \begin{cases}
 4E(l+2)+4(29-2q)w+d(x)m\ge0 & l\le15/2,\\
 4al+4b+13d(x)m\ge0 & l>15/2 .
 \end{cases}
$$
La primera usa el primer miembro de (15), válido también con $E<0$. En la segunda $a\le0$. Si $7\le q\le9$ y $w\le q$, solo hay que comprobar la segunda línea con $l=27/2$ y $d(x)\ge84$. Para $q<9$ su lado izquierdo vale al menos 52, que cubre $52(q-9)w$ tras multiplicar por $r\ge16$. Véanse `ShoalSmall` y `ShoalLarge`. Esto completa (14).

**Suma telescópica.** Si $h\ge0$ y $m\le h$, consideremos
$$
 \mathcal P(x,L,h)=P(x,L)-\int_x^{x+h}\mu(t)\,dt .
$$
La parte escalonada se trata igual que en la sección 4. La parte lineal se integra exactamente y se obtiene
$$
 \mathcal P(R,z,h-m)-\mathcal P(x,L,h)
 \ge52m^2+104(h-m)(x+m-R)\ge52|m|. \tag{16}
$$
El código multiplica por 12 para resolver los denominadores. Como $x+m-R\ge2$ y $m$ es entero, cada ganancia o pérdida deja una cantidad positiva. Si una llegada termina en su máximo y $N$ suma los valores absolutos de sus pasos negativos,
$$
 P(X,Y)\ge P(A,B)+52(H+2N)-\int_A^{A+H}\mu(t)\,dt.
$$
En sentido descendente, para un camino superior de saldo $-k$ sin sumas parciales positivas y con extremo $(C,D')$ positivo, se obtiene
$$
 P(C,D')\ge P(A,B)+104(C+2r)k+52k^2+52(2N-k).
$$
Son `Shoal.hold`, `Shoal.arrival` y `Shoal.rise`. En particular al final de cada etapa, con presupuesto doble actualizado, no baja
$$
 J(x,L,b)=P(x,L)+104r(b+r).
$$

## 7. Un criterio de pago y sus límites

Para cualquiera de los triples $(n,a,c)$ de (13) bastan
$$
 \boxed{2(x-L)\le nb,\qquad
 c^2 J(x,L,b)\ge26\big(a(r-1)+c(2r-3)\big)^2 .} \tag{17}
$$
Si la primera ventana de una etapa de pérdida neta positiva tiene $s\ge nv$, al final de la etapa se conservan las dos condiciones. Esto también vale para una etapa de pérdida neta cero. Un cruce de esa velocidad se paga inmediatamente.

Si en una de esas ventanas negativas $s<nv$, por (13) tenemos $c(x+L+3)\le a(r-1)$. Entonces $J\ge26(x+L+2r)^2$. Como $2x\le15r$, la parte positiva de $P$ se anula y la condición se reduce a
$$
 4rD+D^2\le4rb .
$$
En particular $D\le b$. Esto paga toda la continuación, incluida la ventana que fuerza el cambio, porque $s\ge2v$ en toda ventana negativa y la diferencia no aumenta en ninguna etapa. El cambio se hace una sola vez. Para $a/c=25/3$ basta la segunda condición de (17) y $b\ge0$, ya que (12) vale para toda ventana negativa. La prueba es `Shoal.anglePay` y `Shoal.unlimited`.

Para $r\ge80$, `Breaker.remaining` deduce de un déficit cíclico una llegada impagada que cumple simultáneamente (6), las restricciones de LXXVIII y la desigualdad cuadrática de entrada. Deben fallar (17) y la condición con $25/3$. Para $r\ge300$ además
$$
 19r-900<100b<200r.
$$
No se demuestra la imposibilidad de tales llegadas. En particular para la familia de LXXVIII, sección 6, con $r=1000l$, $l\ge2$, se tiene $b\ge808l-9$ y el máximo $(7005l,610l)$ queda fuera de (1) y de $V\ge T$. El ejemplo no proporciona un descenso impagado. Permanece abierta la compensación general y también la sustitución de las verificaciones asistidas de los demás rangos y multiplicadores.

## 8. Reproducción

Extraer el paquete en una carpeta vacía. Con Lean 4.37.1 y Python 3 en el PATH, ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce86.sh
~~~

El guion compila 303 módulos locales, incluidos 22 nuevos. Las 75 consultas de axiomas incluyen las pruebas nuevas y cuatro enlaces anteriores. Los únicos axiomas obtenidos son `propext`, `Classical.choice` y `Quot.sound`. Las dependencias de LXXVIII se mantienen con su reserva y su precio. Puede aparecer el mismo aviso de argumento sin uso en `PortPrice`. El programa `controls86.py` sirve para contrastar las fórmulas en ventanas concretas y en la familia de LXXVIII. Ninguno de sus resultados entra en las pruebas de Lean. La reducción de Ivaj desde los grafos se cita por separado.
