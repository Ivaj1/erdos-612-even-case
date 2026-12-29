# Erdős 612(ii) · Una reserva adicional y un precio de entrada válido para todas las llegadas

**Ivaj · Nota LXXVIII.** Asistencia de IA en investigación, exploración, programación, verificación y redacción. La prueba matemática utiliza la descomposición cíclica de LXIV, los descensos de LXXI, el precio de LXXII y el reparto de LXXIV. Se cambia la reserva de entrada y se vuelve a verificar el ensamblaje con la palabra. No se utilizan certificados por rango ni la comparación externa de LXXV.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 78`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 78 --export nota-78` y entre en `nota-78`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Una desigualdad universal de entrada

Para $t=9,r\ge80$ se obtiene la siguiente cota para todo máximo $(X,Y)$ del saldo de una llegada al que pueda seguir una ventana negativa. La llegada se mantiene en el semiplano superior. Sean $H$ el saldo a esa altura, $j$ el precio entero inicial que se precisa en la sección 2 y $b=2H-j$ el presupuesto doble. Se usa el precio de LXXII
$$
\begin{aligned}
 F(x)&=11r+19[4r-x]_++[2x-11r]_+,\\
 P(x,L)&=[x+L-12r-1]_+,\\
 W(x,L)&=\left[\min\{10r,32(x-5r),15L-x-5r-8,12L+x-14r-8\}\right]_+,\\
 Z(x,L)&=F(x)+13L-\tfrac{12}{7}P(x,L)-\tfrac14W(x,L),
 \qquad [u]_+=\max(u,0).
\end{aligned}
$$
La nueva desigualdad es
$$
 \boxed{Z(X,Y)+\tfrac{203}{10}b\ \ge\ \tfrac{1839}{50}r-280.} \tag{1}
$$
El teorema `Port.universal` vale sin restricciones adicionales sobre el orden de las ganancias y las pérdidas antes del máximo. El lado derecho es independiente de la longitud del camino y de sus extremos iniciales. También se demuestra la compensación de **toda la familia de LXXVII, sección 6**, con el nuevo presupuesto (`Port.sampleFunded`). La sección 6 de esta nota da una familia más larga que requiere otra estimación y muestra por separado por qué (1) sola es insuficiente. La demostración analítica completa sigue abierta.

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

## 2. Aumento de la reserva sin contar dos veces el mismo hueco

Se utiliza la siguiente función entera, que puede tener signo negativo,
$$
 D_r(A,B)=\min\left(14r-48-A-B,\ 27r-54-2A-B,\
            \left\lfloor\tfrac{27r-82-A-2B}{2}\right\rfloor\right).
$$
Para la reserva $\mathcal R$ de LXIV se define
$$
 \mathcal R'(A,B)=\max\left(\mathcal R(A,B),\tfrac{r-1}{2}D_r(A,B)\right).
$$
En el código, el máximo se toma dentro del mínimo con `Beam.room`. Es equivalente, pues $D_r(A,B)\le[27r-32-2A-B]_+$ y
$$
 \operatorname{room}(A,B)=[r-3-B/2]_++\tfrac{r-1}{2}[27r-32-2A-B]_+.
$$
Para abreviar se omite $r$ como argumento de los precios. El nuevo precio entero es
$$
 h_0=\frac{A-B-3\mathcal R'(A,B)}{3r-1},\qquad
 j(A,B)=\lfloor h_0\rfloor-\lfloor-h_0\rfloor.
$$

**Ventana de entrada.** Aquí $(R,z)$ es marca y $(x,L)$ no lo es. Para $r\ge16$, por `Beam.size` se tiene $q\ge7$ y $m\ge1$. Usando sucesivamente las tres posibilidades de fallo de la marca y las expresiones de $x,L$ en función de $R,z$ se obtiene
$$
 D_r(R,z)\le p+2q+2w-57. \tag{2}
$$
Por ejemplo, si $x+L\ge14r-8$, entonces $p-w\ge14r-8-R-z$. Los sumandos $2q+3w$ aportan al menos 17.

Escribimos $e=1/r$, $X_0=x/r$, $G=1-X_0/p$, $\rho=2(1+e)e$. Por la identidad de LXI, el recurso del extremo cuando están disponibles sus dos aristas es
$$
 \mathcal A=\rho(rm+9-q)-
 \left(pG^2+(2(x+L)/r-27+9e)G\right).
$$
La pareja izquierda implica $x\le2rp$, luego $-1\le G\le1$. Al no ser marca, $2(x+L)\ge27r-9$. Además $y\ge13r+w$ porque el extremo final es marca, de modo que $2(x+L)\le28r-18+2p-2w$. El paréntesis queda acotado por $p+1+(2p-9-2w)e$. Por tanto
$$
 \mathcal A-(1-e^2)(p+2q+2w-57)
 \ \ge\ 2+(4w-27)e+(p+2w-39)e^2 \ \ge\ 0.
$$
La última cota usa $0<e\le1/16$, $p,w\ge1$. Como $1-e^2=\rho(r-1)/2$, resulta $\mathcal A\ge\rho(r-1)D_r(R,z)/2$. Esta es la aportación nueva de `PortShare`.

En los huecos de al menos cinco capas se pueden usar las dos aristas de cada extremo y se conservan las aristas centrales no negativas. En los huecos de cuatro capas se utiliza directamente `Beam.across`, que paga la suma de las dos cantidades `room`. Por ello se puede utilizar $\mathcal R'$ simultáneamente en todos los huecos. La prueba comprende `Beam.guarantee`, `Reef.holePaid` y `Reef.cycle` con la definición modificada, incluidos el redondeo y la suma periódica. En particular se conserva $j\le7$.

Se obtiene, para $B\ge1$,
$$
 j+D_r(A,B)\le10,\qquad
 r\le4B+87\ \Longrightarrow\ j+D_r(A,B)\le9. \tag{3}
$$
En efecto, para usar un entero $c$ en lugar de 10 basta que $2(A-B)+2D_r(A,B)\le(3r-1)c$. Multiplicando la definición de $h_0$ por el denominador y usando la nueva reserva, se tiene $2h_0\le c-D_r(A,B)$. El redondeo conserva esta cota entera por `Reef.subround` con ambos sumandos iguales a ese valor. Basta ahora la primera forma del mínimo de $D_r$. Véase `PortPrice`.

## 3. Lo que impone el tramo inicial estrictamente positivo

Escribimos $T=2x+L$ y $C(x,L)=\min(14r+44,x+14L)$. Para un paso con $m\ge1$ sea
$$
 V=2R+z+25m-2x-L=24(m-1)+3(w-1).
$$
Se tiene
$$
 V\ge0,\qquad 24 C(x,L)\le24 C(R,z)+67 V. \tag{4}
$$
La segunda desigualdad sigue de $24(\alpha-14\beta)\le67 V$ salvo cuando $1272m+648q+561w<10881$. Las cotas de `Hill.low` dejan entonces solo los siguientes valores de $(q,m,w)$, con $p=27+m-q-w$.
$$
 (11,2,1\ \text{o}\ 2),\quad (12,1,1\ \text{a}\ 3),\quad(13,1,1\ \text{o}\ 2).
$$
En esos casos se utiliza la pareja izquierda $qx+py\le2rpq$, $y=27r-9+p-x-L$, $x+L\le14r-9$ y $z\ge1$, que dan $24(14r+44)\le24(R+14z)+67V$. Para $(p,q,w)=(14,13,1)$, por ejemplo, $x+14L\ge14r+70$ y el descenso de esa forma es 26. La razón $67/24$ aparece para $(16,12,1)$, con pérdida de 67 en la forma y $V=24$.

Tomemos el primer paso de $m\le0$, que podría ser la ventana posterior al máximo. En su origen $(x,L)$ el saldo acumulado es $I$, con $0\le I\le H$. Al sumar (4) en el tramo estrictamente positivo anterior se obtiene
$$
 \begin{aligned}
  T+25I&\ge T_0,\qquad T_0=2A+B,\\
  79T+324L+1675I&\ge67T_0+24C(A,B). \tag{5}
 \end{aligned}
$$
La segunda línea usa $24(x+14L)=12T+324L$. El tramo hasta el máximo que queda desde $(x,L)$ tiene saldo $H-I$ y ningún saldo parcial superior. La prueba formal es `Port.before`.

## 4. Precio oblicuo y transporte hasta el máximo

En esta sección $r\ge80$. Ponemos
$$
 E(x,L)=[\min(2x-13r-\lfloor r/5\rfloor-2,\ 4(x-6L-6r+18))]_+,
 \qquad Z^+= Z+\tfrac3{20}E .
$$
Se utiliza la siguiente propiedad local para $E(x,L)>0$.

**Solo hay pasos positivos o neutros.** En efecto, si $m\le0$, se tiene $x\le p(r-1)$ por el contacto entero y por tanto $p\ge7$. Para $q=14$ la pareja izquierda daría $x\le6(r-3+L)$. Se sigue $q\ge15$, $p\le11$. Si $m<0$ tendríamos $15\le q\le18$ y $7\le p\le25-q$. En estos cuatro casos las dos cotas
$$
 (q-p)x\le p((2q-27)r+9-p+L),\qquad
 (q-p-w)x\le p((2q-27)r+9-q)
$$
contradicen $E>0$. En particular, para $(9,16,1)$ la primera, combinada con $x>6(r-3+L)$, da $11x<72r+54$, lo que explica el ajuste en el primer término de $E$. Véase `Port.neutralOnly`.

**Desigualdad de paso en esa región.** Se tiene
$$
 Z^+(x,L)-Z^+(R,z)\le\tfrac{203}{5}m. \tag{6}
$$
Para $m=0$ se obtiene $7\le p\le11$ y $15\le q\le19$. Entonces $P(R,z)\le P(x,L)$ y $W(R,z)=0$ por $x>6(r-3+L)$, $x\le11(r-1)$ y las variaciones de las anchuras. Por definición
$$
 E(x,L)-E(R,z)\le\max(2\alpha,4\alpha+24\beta). \tag{7}
$$
Usando $F(x)-F(R)\le2\alpha$ en esta región, basta comparar $3\max(2\alpha,4\alpha+24\beta)$ con $20(13\beta-2\alpha)$. Para $(11,15,1)$ resulta $456\le480$.

Para $m>0$ si la pérdida de $E$ no supera $24m$ basta la desigualdad $Z(x,L)-Z(R,z)\le37m$ de LXXII. En los demás casos se escribe $\Delta$ para valor final menos valor inicial y se usa
$$
 \Delta P\le[w-p]_+,\qquad
 \Delta W\le\max(0,-32\alpha,15\beta+\alpha,12\beta-\alpha).
$$
Junto a (7), $p+2q\ge29$ de LXXI, $q\ge7$ y $m\ge1$ se deduce
$$
 240\Delta P+35\Delta W-21\Delta E\le
 140(13\beta-2\alpha)+5684m.
$$
La comparación es lineal separando $2\alpha>24m$ y, en caso contrario, los dos signos de $\alpha$. Así se obtiene (6) por `Port.checkGain` y `Port.sloping`.

**Concatenación.** En cualquier llegada cuyo saldo terminal $M$ es su máximo se tiene
$$
 Z^+(\text{inicio})\le Z^+(\text{fin})+\tfrac{203}{5}M. \tag{8}
$$
Hasta salir de $E>0$ se suma (6). A partir del primer $E=0$ se utiliza LXXII en todo lo que queda, aunque se vuelva a entrar en $E>0$. Como el saldo restante es no negativo, se puede multiplicar por $203/5$ en lugar de 37. Al final se suma una corrección no negativa. En el máximo considerado para (1) se tiene $E(X,Y)=0$ por la disponibilidad de un paso negativo. Esto demuestra `Port.flow` sin cargar dos veces un regreso a la zona.

## 5. Eliminación del punto de partida

Pongamos $k=7-j\ge0$. Si $b\ge2r$ basta $Z(X,Y)\ge0$, inmediata con los límites de la marca. Supongamos $b<2r$. Por (3) se tiene una de las dos desigualdades
$$
 A+B\ge14r-51-k,\qquad T_0\ge27r-57-k. \tag{9}
$$
En efecto la tercera rama del mínimo en $D_r$ daría $A+2B\ge27r-103+2j$. Como $j>-2r$ y $A\ge B$, se sigue la primera de (9).

Si $Z^+(A,B)+203(k-7)/10\ge1839r/50-280$ basta aplicar (8). En caso contrario, para
$$
 a=T_0+12k,\qquad c=67a+24C(A,B)
$$
se cumple al menos una de las siguientes parejas de cotas inferiores
$$
 (a,c)\ge
 \left(27r-57,\ 79(27r-57)+324\right)
 \quad\text{o}\quad
 (a,c)\ge\left(\tfrac{269}{10}r-90,\ 67(\tfrac{269}{10}r-90)+336r\right). \tag{10}
$$
En efecto, para $T_0+10k\ge27r-57$ sirve $24C(A,B)\ge12T_0+324$. En otro caso, (9) da $S=A+B\ge14r-51-k$ y $B=2S-T_0>r-45+8k$. Así $C(A,B)\ge14r$. Para la cota restante se sustituye $B=2S-T_0$ en
$$
 Z^+(A,B)\ge2S+11B-\tfrac{12}{7}[S-12r-1]_+
          -\tfrac14[16B-S-5r-8]_+ +\tfrac3{20}E(A,B).
$$
Al suponer $10(T_0+12k)<269r-900$, el lado derecho más $203(k-7)/10$ es al menos $1839r/50-280$. Se verifica separando los signos de las partes positivas, con $S\le14r-9$ y $5\lfloor r/5\rfloor\le r$. Son `Port.front` y `Port.choice`.

Para el primer paso de la sección 3, con $J=25I+12k$, resulta
$$
 T+J\ge a,\qquad 79T+324L+67J\ge c.
$$
La comparación decisiva es
$$
 Z^+(x,L)+\tfrac{203}{125}J\ge \tfrac{1839}{50}r-\tfrac{1379}{10}. \tag{11}
$$
Si $x+L>12r+1$, se usa $Z\ge37T/25+(12000-300r)/175$ de `Basin.shieldWide` y (10). Para $x+L\le12r+1$ tenemos $P=0$. Si $15L\ge x+5r+8$, se usa $31L\ge T+10r+16$ y $Z\ge T+12L-(31L-T-10r-16)/8$. Queda el caso $P=W=0$.

En este último caso $Z^+$ es al menos el mínimo de
$$
 \tfrac{23}{20}T+\tfrac{237}{20}L-\tfrac{99}{50}r-\tfrac{3}{10},
 \qquad
 \tfrac{13}{10}T+\tfrac{81}{10}L-\tfrac{18}{5}r+\tfrac{54}{5}.
$$
Por `Basin.face` se tiene $lT-13L\le K$ para alguno de los pares
$(1,12r-36),(2,33r-22),(3,50r-10)$.
Para comprobar (11) a mano, escribamos $uT+vL+w$ para cada forma y $\eta=203/125$. Sean
$$
 \mu=\min\left(\frac{\eta}{67},\frac{13(u-\eta)+lv}{156+324l}\right),
 \quad\lambda=\eta-67\mu,\qquad \nu=\frac{\lambda+79\mu-u}{l}.
$$
Son no negativos y $324\mu+13\nu\le v$. Se obtiene $uT+vL+w+\eta J\ge\lambda a+\mu c-\nu K+w$. Sustituyendo cada pareja de (10), el coeficiente de $r$ es al menos $616077/16750>1839/50$ y en $r=80$ la expresión es al menos $1839\cdot80/50-1379/10$. La prueba con enteros de `Port.clear` y `Port.onContact` usa las mismas desigualdades sin división de casos por rango.

Se aplica (8) desde $(x,L)$ al máximo. Como $203J/125\le203 I/5+203k/10$ y $b=2H+k-7$, (11) implica (1). Esto completa la prueba.

## 6. Alcance y dos controles distintos

Para la familia de LXXVII, sección 6, $r=200l$, $l\ge2$, se empieza en $(2560l,160l)$ y se llega con $H=76l$ a $(1401l,122l)$. Entonces $D_r(A,B)=80l-48$ y (3) da $b\ge232l-57$. Sustituyendo en (1) de LXXVII se obtiene la compensación de cualquier continuación con su parte del cruce. La prueba es `Port.sampleFunded`. El obstáculo en aquella sección correspondía al precio antiguo.

**Llegada que aún escapa a las condiciones suficientes.** Para $r=1000l$, $l\ge2$, empecemos en
$$
 (A,B)=(13088l-12,824l-1).
$$
Tras $404l-1$ pasos $(14,13,1)$ se alcanza $(8240l,420l)$. Siguen $95l$ pasos $(12,14,1)$ hasta $(X,Y)=(7005l,610l)$, donde hay una ventana negativa $(10,15,1)$. Estas ventanas cumplen los contactos enteros y las cotas del camino superior. El nuevo punto de partida tiene $2A+B=27r-25$, así que el límite `room` es solo $[r-3-B/2]_+$. Se tiene $0\le j\le7$ y
$$
 808l-9\le b\le808l-2 .
$$
Fallan todas las condiciones agrupadas en `Quay.tested` y `Sound.shielded`. Véanse `Port.corner`, `Port.internal` y `Port.gap`. Es una llegada del modelo auxiliar. No se afirma que haya una continuación impagada ni una palabra deficitaria.

**La desigualdad (1) no basta para cubrir el cruce en todo el espacio de estados.** Para cada $r\ge80$ se toman
$$
 (X,Y)=(3r-60,3r-76),\qquad b=0 .
$$
Se cumple (1). Sin embargo, la ventana $(6,14,6)$ llega a $(3r-68,3r-68)$, justo en la diagonal, con $m=-1$. El descenso vacío seguido del cruce exigiría presupuesto doble 2. Se prueba en `Port.limitRegion`. Aquí se ha omitido la llegada y se refuta únicamente su sustitución por (1).

En el sentido directo, `Port.witness` deduce de una palabra deficitaria para $r\ge80$ la existencia de una marca superior con ventana negativa, presupuesto $-7\le b<2r$, (1), fallo de los criterios de LXXVII y una continuación impagada. `Port.residual` permite conservar además la llegada y (9). Para descartar el segundo ejemplo hay que retener información adicional sobre esa llegada. Para el primero hace falta mejorar la estimación del descenso o su acoplamiento con la entrada.

## 7. Reproducción y cambios de definición

Extraer el paquete **en una carpeta distinta de la de LXXVII**. Se conservan las denominaciones de los teoremas de apoyo y se recompilan usando el nuevo `Beam.reserve`. Los cambios respecto de los 268 módulos locales de LXXVII son los siguientes.

* `BeamSlack.lean` importa `PortShare`, incluye el término de (2) en la reserva y demuestra de nuevo la garantía.
* `SeaWitness.lean` despliega las nuevas definiciones en el ejemplo de rango 30.
* `QuayEnd.lean` conserva las condiciones y la reducción desde la palabra. Se retiran los dos resultados `Quay.tagPos` y `Quay.gap` referidos al precio antiguo. Siguen disponibles en el paquete original. La familia de ventanas se conserva en `QuayGate.lean`.
* Se añaden trece módulos `Port*.lean` con los argumentos de esta nota.

Con Lean 4.37.1 en el PATH y Python 3, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce85.sh
```

El guion compila 281 módulos locales en una carpeta temporal vacía, compara las 50 consultas de axiomas con `audit85.txt` y reproduce los ejemplos exactos mediante `controls85.py`. Los únicos axiomas obtenidos son `propext`, `Classical.choice` y `Quot.sound`. Los controles de Python son ilustrativos y no intervienen en la demostración. La equivalencia de Ivaj con los grafos se cita por separado. En `PortPrice.lean` puede aparecer un aviso de parámetro no utilizado en `distance`. El resto de las notas incluidas reproduce la exposición histórica con sus precios originales.
