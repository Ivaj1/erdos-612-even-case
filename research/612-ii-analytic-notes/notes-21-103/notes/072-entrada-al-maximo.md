# Erdős 612(ii) · Precio de entrada al máximo y contactos enteros

**Ivaj · Nota LXXII.** Asistencia de IA en investigación, experimentación, programación, verificación y exposición. Se utilizan las reducciones y las pruebas de las notas LXI–LXIX y LXXI. La demostración nueva es independiente de los certificados de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 72`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 72 --export nota-72` y entre en `nota-72`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué se demuestra

Para $t=9$ y $r\ge16$ se construye un precio $Z$ y se prueba su desigualdad de transporte en todas las ventanas entre marcas del semiplano superior. Se demuestra una segunda cota que usa el primer paso de saldo no positivo, incluido el efecto del redondeo del contacto izquierdo.

Para $r\ge80$ se obtiene una condición suficiente **explícita en tres enteros** $X,Y,k$. Garantiza la compensación del cruce para **todos** los puntos de partida y todas las trayectorias que llegan al máximo del saldo en $(X,Y)$. Aquí $k$ es la pérdida neta posterior al máximo ajustada por el cruce. No hace falta conocer la altura del máximo, la longitud de los tramos o el orden de las ternas. La regla admite además una versión en cualquier corte anterior al máximo.

Como consecuencia, si hubiera déficit y $50(k+3)\le11r$, se podría elegir un máximo tal que
$$
 \boxed{5Y>6r,\qquad 4X\le27r,\qquad X<4r\ \Longrightarrow\ 52Y>67r.}
$$
Todos los primeros pasos de las etapas de LXXI que siguen a ese máximo tendrían $w\ge2$. Esta conclusión no se extiende aquí a los pasos internos de las devoluciones. El caso de pérdida ajustada mayor queda fuera de esta consecuencia.

La regla descarta todas las llegadas al descenso de 17 pasos y al cruce de LXXI desde el máximo indicado allí. También funciona quitando el primer paso. Quitando los dos primeros deja de cumplirse. La existencia de ese tramo admisible muestra el límite preciso de la regla. **La demostración analítica completa sigue abierta.**

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $n>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{n-1}a_i<9rn$.

## 2. Planteamiento del transporte

Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$, ponemos
$$
 \alpha=q-w=x-R,\quad \beta=q-p=z-L,\quad
 m=p+q+w-27,\quad T(x,L)=2x+L.
$$
Se tiene $x+y+z=27r-9+q$ y $qx+py\le2rpq$, $qz+wy\le2rqw$. La ventana auxiliar exige además el contacto en $y$ y los dos contactos laterales con $y$. Por LXVII, en particular,
$$
 (q-p)\lceil x/p\rceil\le(2q-27)r+9-q+z .
$$
El análogo derecho se obtiene intercambiando $x,z$ y $p,w$. Para $m\le0$, los dos techos son a lo sumo $r-1$. Para $m<0$, las dos marcas tienen suma a lo sumo $9r$ y $2x\le15r$.

Por la reducción de los cruces de LXVI y LXXI, un déficit implicaría un camino superior, en el que la primera anchura es al menos la segunda, de $(A,B)$ a $(C,D)$, y un cruce posterior de $(C,D)$ a $(R,z)$. Si $m_c$ es el saldo del cruce, sean
$$
 \delta=C-D,\quad \eta=z-R,\quad
 \sigma=\min(\delta,\max(-m_c,-2m_c-\eta)).
$$
Sea $H$ el máximo de los saldos parciales del camino, incluido el inicial cero. Sean $(X,Y)$ un máximo y $K$ la pérdida neta desde ahí hasta $(C,D)$. El saldo total anterior al cruce es $H-K$. Si $j(A,B)$ es el precio de entrada de LXIV, la obligación incumplida sería
$$
 2(H-K)-j(A,B)<\sigma.
$$
En particular, definiendo
$$
 k=K+\lfloor\sigma/2\rfloor,\qquad
 \boxed{2(H-k)\le j(A,B)\le7,\qquad H\le k+3,} \tag{1}
$$
la primera desigualdad se deduce por integridad aun con $\sigma<0$. Probaremos que la regla de la sección 6 excluye (1).

## 3. Un precio que usa los dos lados de la ventana

Escribimos $[v]_+=\max(0,v)$ y definimos
$$
\begin{aligned}
 F(x)&=11r+19[4r-x]_++[2x-11r]_+,\\
 P(x,L)&=[x+L-12r-1]_+,\\
 W(x,L)&=\big[\min(10r,32(x-5r),15L-x-5r-8,12L+x-14r-8)\big]_+,\\
 Z(x,L)&=F(x)+13L-\frac{12}{7}P(x,L)-\frac14 W(x,L).
\end{aligned}
$$
El precio está implementado como `Basin.pool` en escala entera $40040$. Para todo paso que sale de $L\le x$ se prueba
$$
 \boxed{Z(x,L)-Z(R,z)\le37m.} \tag{2}
$$
La corrección $P$ usa la anchura total que exige la pareja izquierda. La corrección $W$ reduce el precio de llegada cuando ya no se pueden usar las direcciones de menor coste. La segunda forma oblicua dentro de $W$ es necesaria para el tipo $(9,15,2)$.

### 3.1. Pasos con $m\ge0$

Para $R\le x$, el descenso de $F$ es a lo sumo $2\alpha$. Las cotas de $p+w$ de LXXI muestran que
$$
 J=13\beta-2\alpha+37m
$$
solo puede ser negativo en las cuatro ternas siguientes. Se indica la pérdida $-J$ y el descenso de $x+L$.

| $(p,q,w)$ | $-J$ | $p-w$ |
|---|---:|---:|
| $(15,12,1)$ | 24 | 14 |
| $(14,12,2)$ | 9 | 12 |
| $(17,11,1)$ | 24 | 16 |
| $(16,11,2)$ | 9 | 14 |

En esas cuatro direcciones se tiene $12(P(x,L)-P(R,z))\ge-7J$. Se usan la pareja izquierda y $p((27-2q)r+q-9)\le(p+w-q)x$ de LXXI. Por ejemplo, para $(15,12,1)$ dan $x+5L\ge15r+30$ y $4x\ge45r+45$, luego $x+L\ge12r+15$. El descenso de $P$ es 14. Las cuatro comprobaciones son `flag13`.

Para los demás pasos con $\alpha\ge0$ se usa $\Delta P\le[\beta-\alpha]_+$, donde $\Delta$ significa valor final menos valor inicial. Si $\beta>\alpha\ge0$, el margen $13\beta-2\alpha$ basta para pagar $12\Delta P/7$. Si $\alpha<0$, la pendiente inferior $-19$ de $F$ da el margen $13\beta+19\alpha+37m$.

Para añadir $W$ solo hay que considerar los casos $\Delta W>0$. Se tiene
$$
 \Delta W\le\max(0,-32\alpha,15\beta+\alpha,12\beta-\alpha).
$$
Si $\alpha\ge0$, se comprueba $7\Delta W+48\Delta P\le28J$ bajo $\Delta W>0$. Para $m\ge1$ se separan $\beta\ge0$ y $\beta<0$ usando en este último caso que $15\beta+\alpha>0$ fuerza $q\ge17$. Para $m=0$ se tiene $q\ge14$ y $\alpha,\beta\ge2$. La posibilidad $q=14,w=1$ queda excluida por $W(R,z)=0$ según el contacto derecho. Las demás desigualdades son lineales. Si $\alpha<0$ se usa la misma comparación con $13\beta+19\alpha+37m$, $p+2q\ge29$ y las cotas de $p+w$ para $q=7,8,9$. Véanse `frontMove`, `backMove` y `payGain`.

### 3.2. Pasos con $m<0$

Ahora $P$ es cero en ambas marcas y $\alpha,\beta\ge2$. Para $x\le5r$ tampoco cambia $W$ y se aplica la cota de LXXI, pues las últimas dos pendientes exteriores de esa nota no intervienen. Si $5r<x\le11r/2$, el descenso de $F$ es a lo sumo cero. Para $2x>11r$ es a lo sumo $2\alpha$.

Para justificar $W$, con $c=0$ y $c=2$ en estas dos últimas zonas respectivamente, basta comprobar
$$
 15\beta+\alpha\le4(13\beta-c\alpha+37m).
$$
Las dos parejas dan $(q-p-w)x\le p((2q-27)r+9-q)$. De ahí $5(q-p-w)<p(2q-27)$ en la primera zona y $11(q-p-w)<2p(2q-27)$ en la segunda. Con $14\le q\le24$, $p,w\ge1$ y $p+q+w\le26$, la comparación lineal para cada $q$ deja solo dos posibilidades.

* Si $w=1$ y $q\le16$, el contacto derecho y las marcas implican $15z\le R+5r+8$ y $W$ es cero en ambos cortes.
* Para $(9,15,2)$ en la segunda zona, el contacto izquierdo implica $2x\le9r+3L$. Así la forma $12L+x-14r-8$ está por debajo de $15L-x-5r-8$ al inicio. Su incremento es $12\cdot6-13=59$ y las dos truncaciones no crecen. Basta porque $4J=60$.

La prueba está en `BasinGate` y `BasinMotion`. El teorema `flow` suma (2) sobre caminos superiores de longitud arbitraria.

## 4. El primer paso de saldo no positivo

Para enteros $s,b$ sea
$$
\begin{aligned}
 f_r(s)&=\min(s-12r+36,\ 2s-33r+60,\ 3s-50r+10),\\
 Q_r(b)&=22\left\lfloor(3r-3+b)/4\right\rfloor+b-1,\\
 I_r(b,s)&=\frac{37s}{25}+\min\left(
 \frac{12(25f_r(s)-13s)}{325},\
 \frac{12000-300r}{175},\
 \frac{732+222b-198r}{25}\right).
\end{aligned}
$$
Para $b$ fijo, $I_r(b,s)-37s/25$ es no decreciente. Si una ventana tiene $m\le0$, $T=2x+L>Q_r(b)$ y $L\le x$, entonces
$$
 I_r(b,T)\le Z(R,z)+37m. \tag{3}
$$

**Caso $p=11,q=15$.** Aquí $w=1$ y $m=0$. El contacto izquierdo da
$$
 4\lceil x/11\rceil\le3r-2+L.
$$
Si $L<b$ tendríamos $T\le Q_r(b)$, luego $L\ge b$. Además $13L\ge2T-33r+22$. Los dos techos están acotados por $r-1$, así que $P(R,z)=0$ y también $W(R,z)=0$. Por $R=x-14$ y $z=L+4$ el precio de llegada es al menos $T+12L+24$. De aquí
$$
 25Z(R,z)-37T\ge600+300L-12T\ge732+222b-198r .
$$
En particular se conserva el incremento al efectuar el paso, que se perdería usando únicamente el precio de partida.

**Resto de los casos.** Basta acotar $Z(x,L)$ y usar (2). De $p\le26-q$ y la pareja izquierda se deduce
$$
 (2q-26)x\le(26-q)((2q-27)r+q-17+L).
$$
Si $w\ge2$ vale además $(2q-25)x\le(25-q)((2q-27)r+q-16+L)$. Se obtienen aumentando $p$ hasta la cota respectiva en $(q-p)x\le p((2q-27)r+9-p+L)$. Para $P=0$ se usa
$$
 13W\le48(13L-f_r(T)).
$$
Para ver la comprobación, si $q\ge17$ se toma el tercer término de $f_r$ y la cota con $26-q$. Se usa $W\le10r$ y, para $W>0$, $15L>5r+8$. Si $q=14,16$ se toman los términos primero y tercero respectivamente, con $W=0$ para $w=1$ o la cota con $25-q$ en caso contrario. Si $q=15$, aquí $p\le10$ y $x\le2(3r-1+L)$ por la primera pareja. Esto paga el segundo término incluso con la constante 60. Las desigualdades están en `edge`, `nextEdge` y `avoid`.

Si $P>0$ escribimos $S=x+L$. Se necesita
$$
 7(25Z(x,L)-37T)\ge12000-300r.
$$
El miembro izquierdo es al menos $-168S+2184L-300(S-12r-1)-175W/4$. Con $x\le11(r-1)$ bastan $L\ge S-11(r-1)$, $W\le10r$ y $S>12r+1$. Con $x>11(r-1)$ el techo izquierdo fuerza $p=12,q=14,w=1$. Entonces $W=0$, $x\le6(r-3+L)$, $L\le r-3$ y $S\le13r-39$. La expresión anterior es al menos $-156S+1728r+5916$, suficiente. Este es el origen del término $12000-300r$.

**Concatenación.** En un tramo de $(A,B)$ a $(U,V)$ sean $M$ su saldo total y $H$ cualquier cota superior de sus saldos parciales, incluido cero. Ponemos $s=2A+B-25H$ y $a=H-M$. Para cada $b$ con $Q_r(b)<s$ se cumple
$$
 \boxed{s\le2U+V-25a\quad\text{o}\quad I_r(b,s)\le Z(U,V)-37a.} \tag{4}
$$
Si todos los pasos son positivos, $T(x,L)-T(R,z)=27+m-3w\le25m$, que da la primera alternativa. En otro caso, sea $m_0$ el saldo acumulado antes del primer paso de saldo no positivo y $T$ el valor en su inicio. Entonces $T\ge s+25(H-m_0)$. Así
$$
 I_r(b,s)+37(H-m_0)\le I_r(b,T).
$$
Se aplica (3) y luego (2) en el resto. Esto prueba (4) aun cuando después del primer paso no positivo haya cualquier alternancia de ganancias y pérdidas. La prueba formal es `across`.

## 5. El coste de la marca inicial

En esta sección $r\ge80$. Para una variable real $S$ y una anchura $B$ escribimos
$$
 L_r(S,B)=2S+11B-\tfrac{12}{7}[S-12r-1]_+
              -\tfrac14[16B-S-5r-8]_+ .
$$
Por construcción $Z(A,B)\ge L_r(A+B,B)$. La función $L_r$ es creciente en ambas variables. Para cada entero $d_0\ge63$ definimos
$$
 E_r(d_0)=L_r((27r-9)/2,d_0-9).
$$
Bajo (1) se tiene la implicación
$$
 \boxed{2A+B-25H\le27r-d_0-25(k+3)
 \quad\Longrightarrow\quad
 Z(A,B)\ge\min(75r/2,E_r(d_0)).} \tag{5}
$$
Este es el paso que conserva la reserva externa cuando la entrada puede tener precio negativo.

Recordemos que $j=\lfloor b_0\rfloor-\lfloor-b_0\rfloor$ con $b_0=(A-B-3\mathcal R)/(3r-1)$ y $\mathcal R$ la reserva de LXI. De (1) se sigue $(3r-1)(H-k)+3\mathcal R\le A-B$. También $8\mathcal R\ge(r-1)(27r-38-2S)$, con $S=A+B$.

**Si $H\ge k$**, se tiene $j\ge0$. Esto obliga a $S>13r$ por las dos cotas anteriores. Además $2A+B\le27r-63$. Si $2S\ge27r-9$, entonces $B\ge d_0-9$ y basta la monotonía de $L_r$. Queda $2S\le27r-10$. Si $4B>5r$, resulta $L_r(S,B)\ge75r/2$. Mostramos que $4B\le5r$ es imposible en este caso.

La reserva emplea el mínimo
$$
 P_0=\min(14r-7-S,\ 27r-25-2A-B,\ \lfloor(27r-A-2B)/2\rfloor)\ge38 .
$$
Con $e=1/r$, $U=(27r-8-S)/r$, $B'=B/r$ y $D_0=27-9e$ se tiene $13\le U\le14$, $0\le B'\le5/4$ y $300\le K_0=U(D_0-3B')\le729$. Para todo entero $n>0$,
$$
 \max(P_0,27-n)+3n+K_0/n\ge38+60=98
$$
por $3(n-10)^2\ge0$. En particular, el presupuesto de `Bridge.provision` antes del factor $(r-1)/4$ es al menos
$$
 98+4(1+e)-2D_0-(2+e)U-4eB'\ge19.
$$
En la otra rama de la reserva, $27r-32-2A-B\ge31$. Por tanto $\mathcal R\ge19(r-1)/4$, contradicción con $3\mathcal R\le A-B$. Véanse `BasinBill` y `belowZero`.

**Si $u=k-H\ge1$**, las dos cotas sobre $\mathcal R$ dan $27r-2S\le75+9u$. En efecto, en caso contrario $3(r-1)(27r-38-2S)>3(r-1)(37+9u)\ge108r+24ru$, imposible. La hipótesis de (5) implica ahora $B\ge d_0+16u$. La pendiente de $L_r$ en $S$ es como máximo $9/4$, y en $B$ como mínimo 7. Así la posible pérdida respecto de $(27r-9)/2$ es a lo sumo $9(66+9u)/8$, cubierta por $7(16u+9)$. Esto prueba (5).

## 6. Eliminación del punto de partida

Escribimos $Z_*=Z(X,Y)$. La regla se calcula sin buscar ningún parámetro. Sean
$$
\begin{aligned}
 G&=Z_*+37(k+3),& L_0&=27r-9-\tfrac67[3r-11]_+,\\
 d_*&=\max\left(63,\ 10+\left\lfloor\tfrac{G-L_0}{11}\right\rfloor,\
      10+\left\lfloor\tfrac{G-L_0-(37r+7)/8}{7}\right\rfloor\right),\\
 t_*&=27r-d_*-25(k+3)+1,\\
 t_*+3r-3&=26n+j_*,\quad 0\le j_*<26,&
 b_*&=4n-3r+3+\min(3,j_*).
\end{aligned}
$$
La letra $t_*$ es una coordenada auxiliar. El multiplicador de la palabra sigue siendo nueve. Con estas cantidades, la condición suficiente es
$$
 \boxed{G<75r/2,\qquad 2X+Y<t_*,\qquad Z_*<I_r(b_*,t_*).}\tag{6}
$$

En efecto, $E_r(d_0)$ es el mínimo de las dos formas $L_0+11(d_0-9)$ y $L_0+7(d_0-9)+(37r+7)/8$. Por tanto $d_*$ es el menor entero a partir de 63 con $E_r(d_*)>G$. También $b_*$ es el mayor entero con $Q_r(b_*)<t_*$. Para verlo, escribir $3r-3+b=4n'+j'$ con $0\le j'<4$. La condición se reduce a $26n'+j'\le t_*+3r-3$.

Si fallara el reparto, (1) y (2) darían $Z(A,B)\le G$. Entonces (5) con $d_*$ obliga a $s=2A+B-25H\ge t_*$. Se aplica (4) en el máximo, con $a=0$. El segundo requisito de (6) elimina la primera alternativa. Por la monotonía de $I_r$ en $s$ tendríamos $I_r(b_*,t_*)\le Z_*$, imposible. Este es `Basin.enoughShare`.

Para un corte $(U,V)$ en el que el saldo acumulado es $M$, ponemos $a=H-M$. En toda la fórmula anterior se puede sustituir $Z_*$ por $Z(U,V)-37a$ y $2X+Y$ por $2U+V-25a$. En efecto, por (2) se mantiene $Z(A,B)\le Z(U,V)+37M\le G$ con el nuevo $G$. La prueba es la misma usando (4). Esta versión se formaliza en `Basin.intervalShare`. Incluye los cortes de la trayectoria que llega al máximo y los posteriores mientras $H$ siga siendo un techo.

## 7. Una región uniforme y los primeros pasos del descenso

Un criterio más sencillo, útil sin divisiones enteras, es
$$
 50(k+3)\le11r,\qquad 2X+Y\le20r,\qquad Z(X,Y)\le111r/4. \tag{7}
$$
Implica (6). Basta observar que $G\le35.89r$, $250(d_*-10)\le261r$, $125(t_*+9)\ge2557r$ y $13b_*\ge2t_*-33r+22$. Sustituyendo en las formas afines de $I_r$ se obtiene $I_r(b_*,t_*)>111r/4$ para $r\ge80$. El decimal es exacto. Los cálculos están en `BasinSector`. Las mismas sustituciones del final de la sección 6 son válidas en (7).

Supongamos que se incumple el reparto con $50(k+3)\le11r$. En el descenso de LXXI pasamos las etapas iniciales con pérdida neta cero al prefijo. La altura del máximo y la pérdida neta $K$ no cambian. Así podemos elegir $(X,Y)$ con un primer paso de saldo negativo. Si se agotan las etapas, el cruce debe ser negativo por la desigualdad $25(K+[-m_c]_+)>\min(r-4,3r-78)$ de LXXI. Resulta $2X\le15r$ en ambos casos.

**Si $X\ge4r$**, para $Y\le r$ se tiene $Z(X,Y)\le111r/4$ y $2X+Y\le20r$. Lo mismo sucede cuando $4X\le27r$ y $5Y\le6r$. Esto se comprueba directamente en las cuatro formas de $W$ y en $F$.

**Si $X<4r$**, se tiene $A\ge4r$. Para $H\ge k$ se usa $A+B>13r$. Para $H<k$ se usa $27r-2(A+B)\le75+9(k-H)$ de la sección 5. Tomamos el inicio $(U,V)$ del paso que atraviesa $4r$ hacia abajo, con saldo acumulado $M$ y $a=H-M$. Entonces
$$
 4r\le U<4r+24+a,\qquad 2U+V-25a\le20r .
$$
En efecto, $\alpha-m=27-p-2w\le24$ y el paso tiene saldo a lo sumo $a$. Por (7) en ese corte,
$$
 111r/4+37a<Z(U,V)\le11r+[2U-11r]_++13V.
$$
Para el resto del camino hasta el máximo se tiene por (3) de LXXI
$$
 12(U+10V)-\mathrm{pay}(U,a)\le12(X+10Y),\qquad
 \mathrm{pay}(U,a)\le264a+228[U+a-7r-\lfloor r/2\rfloor]_+ .
$$
Aquí $\mathrm{pay}$ es doce veces el incremento de la primitiva de LXXI. El segundo límite usa que las pendientes hasta $15r/2$ son a lo sumo 22. Estas desigualdades lineales por tramos, junto con $V\le U$ y $r\ge80$, dan $52Y>67r$. Véanse `reach4`, `feeBound` y `lowSide`.

En particular se tiene siempre $Y>r$. Como el techo de la anchura derecha del paso de saldo negativo es a lo sumo $r-1$, se deduce $w\ge2$. En un paso negativo con $w\ge2$ se tiene $4X\le27r$, usando nuevamente $(q-p-w)X\le p((2q-27)r+9-q)$ y $p+w\le26-q$. Para $X\ge4r$, la segunda exclusión anterior da entonces $5Y>6r$. Para $X<4r$ ya se dedujo una cota más fuerte.

Por LXXI, entre los inicios de las etapas $Y$ solo crece. En cada primer paso de etapa, incluso si es de saldo cero, se tiene $w\ge2$ por el mismo techo. La conclusión sobre el cruce también vale si su saldo es no positivo. El teorema `Basin.necessary` obtiene las condiciones conjuntas desde una palabra deficitaria. Se conserva la existencia de la trayectoria de entrada y del descenso. Las afirmaciones sobre los pasos de etapa se pueden aplicar con `Basin.atStart`.

## 8. Ejemplo, límite y reproducción

Retomamos el descenso de LXXI en $r=80$ hacia $(262,257)$ y el cruce a $(251,268)$ de saldo $-1$. Se tiene $\sigma=1$ y por tanto $k=K$. Tomamos sucesivamente tres inicios de ese descenso y calculamos (6).

| $(X,Y)$ | $K$ | $Z_*$ | $d_*$ | $t_*$ | $b_*$ | $I_r(b_*,t_*)$ | ¿Se aplica (6)? |
|---|---:|---:|---:|---:|---:|---:|---|
| $(465,112)$ | 15 | $8863/4$ | 94 | 1617 | 50 | $28869/13$ | Sí |
| $(451,120)$ | 14 | $9085/4$ | 95 | 1641 | 54 | $2289$ | Sí |
| $(436,130)$ | 13 | $2370$ | 101 | 1660 | 54 | $2332$ | No |

En los dos primeros casos queda demostrado el reparto para cualquier llegada al máximo correspondiente. En el tercero se ha verificado el descenso, el cruce y la negación de (6), en `limitAtPeak`. No hay aquí una llegada deficitaria. Para excluir todos los ciclos aún habría que controlar el caso en que fallan las condiciones suficientes en todos los cortes. La diferencia entre un descenso admisible y una palabra deficitaria es esencial.

Se incluyen **22 módulos Lean nuevos y 160 dependencias**. De las 105 consultas de axiomas de los módulos nuevos, cuatro no usan ninguno y 101 usan únicamente `propext`, `Classical.choice` y `Quot.sound`. Las cuentas de ejemplo en Python son independientes de las pruebas formales. El paquete utiliza Lean 4.37.1 y Python 3 con las aserciones habilitadas. Tras extraerlo en una carpeta vacía, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce79.sh
```

La nota anterior aporta las definiciones de etapa y de máximo. Esta nota no resuelve los rangos $16\le r<80$ del problema de transporte, ni las otras familias y excepciones de la clasificación analítica.
