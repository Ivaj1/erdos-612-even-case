# Erdős 612(ii) · Dos correcciones para los contactos de catorce y quince

**Ivaj · Nota LXXVI.** Asistencia de IA en investigación, exploración, programación, verificación y redacción. Se usan las reducciones de LXI–LXIX, LXXI y LXXIV y la notación de LXXV. El criterio nuevo y su aplicación a una familia infinita son puramente algebraicos. Sus pruebas en Lean prescinden de la comparación externa de perfiles de LXXV y de los certificados de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 76`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 76 --export nota-76` y entre en `nota-76`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Un precio explícito para el descenso

Para $t=9$, $r\ge16$, sean $(x,L)$ una marca superior, $D=x-L$, $U=x+4L$, y
$$
 Z=U-\frac{[x+3r-6-14L]_+ +[x+r-2-13L]_+}{14},\qquad [u]_+=\max(u,0).
$$
Sea $b$ un entero y $h=b/2$ el presupuesto. Entonces las condiciones
$$
 \boxed{\quad 2x\le15r,\qquad 5Z\ge48r,\qquad
 19h\ge D+\frac{441r+360}{200},\qquad
 Z+11h\ge\frac{703}{50}r-38\quad} \tag{1}
$$
bastan para pagar **cualquier descenso desde esa marca con su parte del cruce**, con las etapas de LXXI y la fracción de LXXIV. Es el teorema `Cove.cover`. Las dos correcciones permiten usar el precio antes de que desaparezcan los contactos de $w=1$ con $q=14,15$.

Para $r\ge26$ un déficit en la palabra obligaría a una llegada a un máximo que incumple (1) y tiene una continuación impagada. La conclusión utiliza las mismas hipótesis de palabra que LXXIV. La sección 7 da una familia infinita de llegadas que cumple (1) y queda fuera de todos los criterios incluidos en `Sound.shielded` de LXXV.

**El criterio no es universal.** En particular la familia entera de LXXIII desde 80 incumple el segundo requisito. Su pago en LXXV sigue usando aritmética externa. Quedan abiertas la cobertura de todas las entradas y la prueba analítica de la clasificación.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


## 2. Transferencias y devoluciones

Una ventana tiene anchuras $(L,x,y,z,R)$ y excesos interiores $(p,q,w)$. Una marca $(x,L)$ cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En el semiplano superior se exige $x\ge L$. Se escribe
$$
 \alpha=x-R=q-w,\quad \beta=z-L=q-p,\quad
 m=p+q+w-27,\quad v=-m,\quad s=\alpha+\beta,\quad g=4\beta-\alpha .
$$
En una etapa se toma una primera ventana de $m\le0$, seguida por una devolución de coste total $u$ con $0\le u\le v$ y cada suma parcial a lo sumo $u$. La pérdida neta es $k=v-u$. Se permite cualquier orden compatible con estas hipótesis. Si la etapa va de $(x,L)$ a $(C,E)$, se denota por $\Delta U=C+4E-U$ y por $-\Delta D=D-(C-E)$. Por LXXI las dos coordenadas $x$ y $-L$ no aumentan de una etapa a la siguiente, y
$$
 v(-\Delta D)\ge ks.
$$
Para el cruce a $R\le z$ se pone $\epsilon=z-R$. El cargo simple es $vD/(D+\epsilon)$ si $v>0$ y $v/2$ en otro caso. En el primer caso $D+\epsilon=s>0$. Como en LXXIV, las dos orientaciones pagan en conjunto exactamente $v$.

Los cálculos usan las dos parejas $qx+py\le2rpq$ y $qz+wy\le2rqw$, las identidades de la ventana y las cotas elementales de LXXI. Si $v>0$ se tiene $14\le q\le24$, $p+w\le26-q$, $e=q-p-w>0$, $F=(2q-27)r+9-q>0$ y
$$
 ex\le pF,\qquad ez\le wF,\qquad
 (q-p)x\le p((2q-27)r+L+9-p). \tag{2}
$$
También se usan $x\le pr$ y $x+z\le(p+w)r$. Al sumar las dos primeras desigualdades con pesos no negativos, se obtiene
$$
 e_0(ax+cz)\le nF\quad\text{si } e_0\le e,\quad ap+cw\le n . \tag{3}
$$

## 3. La región interior

Se define por
$$
 2x\le15r,\qquad 14L>x+3r-6,\qquad 5U\ge48r. \tag{4}
$$
Si $v\ge0$, se tiene $z\ge L+2$. Para $w=1$, la pareja derecha exigiría $(q-1)z\le x+(2q-27)r+9-q$. Esto excluye $q\le15$ por (4).

En (4), para $v>0$, valen las siguientes implicaciones.
$$
 \begin{aligned}
 s<19v&\Longrightarrow x\le5r,\quad L\ge r,\quad w\ge2,\quad s\ge7v,\\
 s\ge19v&\Longrightarrow g\ge11v,\\
 &g\ge9v,\\
 s<10v&\Longrightarrow 14U+18D\le175r-460 . \tag{5}
 \end{aligned}
$$
Para comprobar la primera basta distinguir $q=14,15,16,17,18$ y $q\ge19$ usando $s=3q-27+v$. En 14 y 15 se usa $w\ge2$ y (2) con $p\le10,8$ respectivamente. En 16 y 17 las opciones de $w=1$ se excluyen por (3) con $a=1,c=4$, $n=12,11$ y $e_0=7,9$ respectivamente. Con $w\ge2$ basta $p\le7,6$. En 18 basta $p\le6$ y $e\ge11$. A partir de 19, $p\le5$. De $x\le5r$ y $U\ge48r/5$ se sigue $L\ge r$, con lo que se aplica el primer nivel de LXXV.

La segunda desigualdad es lineal según $w\ge2$ o $q\ge16$. Para la tercera, si $s<19v$, usar $s\ge7v$. Las posibilidades que requieren además (3) son las siguientes. En 14 se excluye $p\ge10$ y también $p+w\le11$, usando $x\le5F/3$ si $p\le5$ en este último caso, o $x+4z\le26F/3$ si $p\ge6$. En 15 se excluyen $p+w\le9$ con $p\ge6$ y $p+w\le10$ con $p\ge8$. En 16 se excluye $p+w\le8$ con $p\ge6$. En estos tres últimos casos se usan $x+4z\le18F/6,16F/5,14F/8$, respectivamente. El resto se deduce por desigualdades lineales.

Para la última implicación se usa $14U+18D=32x+38L\le35(x+L)$ y $z=L+\beta$. Cuando $s<10v$, los límites para $p+w$ con $q=14,15,16,17,18,\ge19$ son $11,9,8,7,5,4$. Se aplica (3) con $a=c=1$ en los cinco primeros y $x+z\le4r$ en el último.

### 3.1. Por qué las devoluciones no anulan la ganancia

Se prueba que (4) persiste al final de toda etapa en ella y
$$
 \Delta U\ge9k,\qquad v\Delta U\ge kg . \tag{6}
$$
Esto requiere controlar las ventanas internas. Si $u\ge0$ es la cota restante de los saldos parciales, al dar un paso pasa a $u-m\ge0$. Se usan las dos reservas de LXXI y LXXIV
$$
 P=x+10L-\int_x^{x+u}\lambda(t)\,dt,\qquad
 Q=U-\int_x^{x+u}\mu(t)\,dt.
$$
Las integrales representan diferencias de primitivas lineales por tramos. La función $\lambda$ tiene valores $10,11,12,13,16,22,41$ y cambia justo por encima de $r,5r/3,9r/4,10r/3,11r/2,15r/2$. La función $\mu$ tiene valores $6,15/2,11$ y cambia justo por encima de $\lfloor 15r/7\rfloor,\lfloor 13r/2\rfloor$. En Lean se usan $12P$ y $24Q$.

Se conservan simultáneamente
$$
 2(x+u)\le15r,\qquad
 14P>24(x+u)+10(3r-6),\qquad 5Q\ge48r. \tag{7}
$$
En efecto $x+u$ decrece al menos dos y $P$ no disminuye por LXXI. Por ello $14z>x+3r-6$ incluso cuando $m>0$. La pareja derecha vuelve a excluir $q\le15$ si $w=1$. Se cumple $g+\mu(x)m\ge0$. Para $m<0$ se usa (5) si $s\ge19v$ y LXXIV si $s<19v$, pues entonces $L\ge r$. Para $m\ge0$ se aplica el cálculo de LXXIV con la condición $w\ge2$ o $q\ge16$. En $10\le q\le13$, $w\le q$, se puede comprobar en cada intervalo con
$$
 ax\le br\quad\Longrightarrow\quad ap(27-2q)<b(p+w-q).
$$
Esta consecuencia de las dos parejas se usa con $(a,b)=(7,15),(2,13),(2,15)$. En $q\le9$ se usan las cotas de LXXI, en particular $p+w\ge99,38$ para 7 y 8. Para 9 con $w\le9$ se tendría $x\ge9r$. Los demás casos son lineales.

Por monotonía de $\mu$ y $R\le x+m$, la nueva integral menos la antigua es a lo sumo $-\mu(x)m$. Así $Q$ tampoco disminuye. Al comienzo de una etapa se toma $u=0$. Justo después de su primera ventana se puede reducir la cota restante de $v$ a la devolución real $v-k$, reforzando (7). El resto de la etapa gasta a lo sumo $\mu(x)(v-k)$ de la ganancia $g$ porque $R+(v-k)\le x$. Como $g\ge\mu(x)v$, queda $v\Delta U\ge kg$. Para $k=0$ la conservación de $Q$ da $\Delta U\ge0$ directamente. Esto prueba (6).
## 4. Dos niveles de pago dentro de (4)

### 4.1. Nivel de velocidad diez

Si
$$
 D\le10h,\qquad 14U+126h\ge175r-460,
$$
se conserva la condición con $h$ reemplazado por $h-k$ mientras $s\ge10v$. En las etapas de $k=0$ basta la monotonía de $U$ y $-D$. En el primer paso con $s<10v$ se tiene $D\le7h$ por (5) y se pasa al nivel de velocidad siete de LXXV, ya con $L\ge r$. Si ese paso es el cruce se hace el mismo cambio antes de cobrarlo. El argumento se formaliza en `Cove.tenPay`.

### 4.2. Nivel de velocidad diecinueve

Bastan las dos condiciones
$$
 D+C_r\le19h,\qquad U+11h\ge B_r,\qquad
 C_r=\frac{441r+360}{200},\quad B_r=\frac{703r-1900}{50}. \tag{8}
$$
También se tiene $14U+126h\ge175r-460$ por $5U\ge48r$. Mientras $s\ge19v$ bastan (5) y (6). Para $s<19v$ y $D\le49r/20+2$ se cumple $D\le10h$ por la primera condición de (8). Para $D$ mayor, o bien $U+11D/10\le B_r$, que vuelve a dar $D\le10h$, o bien la terna es una de
$$
 (7,16,2),\quad (6,17,2),\quad (5,18,2). \tag{9}
$$

Para verificar la alternativa, (5) y $D>49r/20+2$ implican $p\ge4$ y $14\le q\le19$. Si $p\le c\le12$, en la última cota de (2) se puede cambiar $p$ por $c$ en ambos lados. La diferencia favorable es $(c-p)(x+(2q-27)r+L+9-p-c)\ge0$. En 14, si $p\le8$ se aplica esta cota con $c=8$ y $x\le4(r-5)$, mientras $p\ge10$ está excluido por (3). Con $p=9$ se tiene $2(21x+29z)\le276(r-5)$, que da la primera alternativa. En 15 el caso $p\le7$ se descarta con $c=7$ y el otro con $5(x+4z)\le16(3r-6)$. En 16, 17 y 18 se aplica la cota con $c=6,5,4$, respectivamente, salvo cuando $p$ es mayor. Solo quedan en ese caso las tres posibilidades de (9). En 19 basta $c=4$.

En (9) se tiene $v=2$, $g\ge11v$ y la condición de contacto da una reserva adicional
$$
 D+C_r+19v-s\le19h. \tag{10}
$$
En efecto, basta sustituir $x\le pF/e$ y $L\le wF/e-\beta$ en
$$
 19U+11(D+C_r+19v-s)\le19 B_r
$$
porque $19U+11D=30x+65L$. En la primera terna, por ejemplo, $x\le5r-7$, $L\le10r/7-11$, $s=23$. El coeficiente de $r$ del lado izquierdo es $150+650/7+4851/200<19\cdot703/50$ y la constante es $-210-715+11(9/5+15)<-19\cdot38$. Las otras dos sustituciones se verifican de la misma forma. Por (10) y $k\le v$ se conserva $D+C_r\le19(h-k)$ con la nueva diferencia, puesto que $-\Delta D\ge ks/v$. La otra condición se mantiene por (6). Ninguna de (9) puede ser un cruce en este caso, pues exigiría $D\le s\le29$ y $D>49r/20+2$. Así se completa la inducción sin cobrar dos veces el mismo presupuesto.

## 5. Entrada anterior a (4)

Sea $u$ la cota restante de las sumas parciales en una devolución. Se consideran
$$
 2(x+u)\le15r,\qquad 5(Z-11u)\ge48r. \tag{11}
$$
Mientras $2(x+u)>13r$, se tiene $x>5r$, pues $5x\ge U\ge48r/5+11u$. En este tramo cada ventana de $m\le u$ satisface
$$
 Z(R,z)-Z(x,L)+11m\ge0. \tag{12}
$$

En una ventana negativa se tiene $s\ge19v$. En efecto, cuando $w\ge2$ o $q\ge16$ la demostración de la primera línea de (5) excluye lo contrario. Para $w=1$ y $q=14,15$ basta (3) con $a=1,c=4$, que excluye todos los casos salvo $(10,15,1)$. Si $m\le0$, los dos términos positivos descontados en $Z$ no aumentan. La desigualdad $g\ge11v$ basta salvo para
$$
 (10,15,1),\qquad (12,14,1).
$$
En la primera, $g=6$, $v=1$ y la pareja derecha implica $x+3r-6-14L\ge70$. Este término cae en 84 antes de tomar la parte positiva. Así se recuperan como mínimo cinco unidades. En la segunda, $g=-5$, $v=0$. La pareja da $x+r-2-13L\ge29$. El primer término antes de truncar es al menos 41 usando $2x\le15r$. Sus descensos antes de truncar son 41 y 39 en el orden de la fórmula de $Z$, suficientes para recuperar las cinco unidades.

Para $m>0$ con $w=1$, se obtiene $q\ge14$ sustituyendo $z=L+q-p$ en la pareja derecha y usando
$$
 2(x+u)\le15r,\quad m\le u,\quad
 13x+70L-3r+6-154u\ge672r/5.
$$
Esta última desigualdad se deduce de (11) descartando el segundo término y acotando el primero por su valor antes de truncar. Para $7\le q\le13$ las sustituciones son lineales en $r,x,L,p,u$. En todas las ventanas de coste positivo basta entonces
$$
 14g+154m\ge[-\alpha-14\beta]_++[-\alpha-13\beta]_+ .
$$
Se comprueba con las mismas desigualdades de la sección 3.1 y $2x\le15r$. La parte positiva de un término solo aumenta en lo que permite la parte positiva de su variación. Se obtiene (12).

Si $2(x+u)\le13r$, las hipótesis (11) implican (7). En efecto, ambas integrales son a lo sumo $22u$ y $11u$, respectivamente. Se aplican ahora las reservas interiores de la sección 3.1 hasta el final de la devolución, en que $u=0$. Allí $2x\le13r$ y $5U\ge48r$ anulan las dos correcciones, así que $Z=U$. De esta forma el precio final es al menos $Z-11u$ del comienzo, incluso cuando la transición a (7) cae **dentro** de la devolución. El argumento es `Cove.arrive`.

## 6. Concatenación y paso a la palabra

En una etapa que empieza con $2x>13r$ y (1), la primera ventana cumple (12) con $u=0$. Se toma como cota en la devolución su coste $v-k$. Por la sección 5 quedan $\Delta Z\ge11k$ y $-\Delta D\ge19k$, conservando (1) con $h-k$. Un cruce negativo en esta región se paga porque $s\ge19v$ y $D\le19h$. Uno de coste no negativo tampoco plantea dificultad. Al llegar a $2x\le13r$ se tiene (4) y $Z=U$, por lo que se aplica la sección 4.2.

En la reducción cíclica de LXXIV, si la llegada desde $(A,B)$ al máximo tiene altura $H$, se toma $b=2H-j(A,B)$ con el precio de LXIV. El teorema `Cove.residual` obtiene, desde cualquier palabra deficitaria con $r\ge26$, un máximo con una ventana negativa disponible, (1) incumplida y una continuación impagada. La prueba usa `Sea.assembly` y la propiedad de pago para todas las entradas cubiertas. No se presupone que una combinación arbitraria de ventanas se prolongue a una palabra.

## 7. Una familia de llegadas que separa los criterios

Sea $k\ge2$ entero y $r=2500k$. Desde $(13r-9,r-1)$ se dan $1061k-3$ ventanas de $(14,13,1)$ y después $136k+2$ de $(13,14,1)$. Todas cuestan uno. Las coordenadas finales y la altura son
$$
 x=18000k+1,\qquad L=1575k+4,\qquad H=1197k-1.
$$
Para el primer tramo se usa la progresión de LXXIII con $x-12L=r+3$. En el segundo, a $i$ ventanas del final se tiene $(x+13i,L-i)$. Basta aplicar a cada ventana la equivalencia de los contactos laterales de LXVII con $q=14$. En el máximo está disponible la ventana
$$
 (L,x,47925k-4,1575k+9,18000k-13)
 \quad\text{con}\quad(p,q,w)=(10,15,1).
$$
Estos enunciados con todos los contactos de las ventanas están verificados por `Cove.sample`.

Como $0\le j(13r-9,r-1)\le7$, se tiene $2394k-9\le b\le2394k-2<r-9$. Además $L<r$. Quedan excluidas todas las pruebas de pago agrupadas en `Sound.shielded`. En cambio
$$
 14Z=14(24300k+17)-(3450k-61)-[25k-53]_+.
$$
La sustitución en (1) basta incluso con el presupuesto inferior $2394k-9$. Así `Cove.better` demuestra que se paga **cualquier continuación** de esa llegada. El ejemplo ilustra una mejora en el modelo auxiliar, sin afirmar que produzca una palabra cíclica.

El ejemplo de LXXIII es diferente. Allí $r=2a\ge80,\ x=14a+1,\ L=a+4$. Se tiene $Z\le U=9r+17<48r/5$. Por tanto (1) no puede sustituir por sí sola el argumento híbrido que cubre esa familia en LXXV.

## 8. Reproducción y alcance

En una carpeta limpia con Lean 4.37.1 sin Mathlib y Python 3 con las aserciones habilitadas, extraer el archivo y ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce83.sh
```

El paquete contiene 240 módulos que ya se usaban en LXXV y 13 módulos nuevos. Las 45 consultas de axiomas sobre los teoremas nuevos devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. El control Python ilustra las dos familias y comprueba por separado las ventanas de tres ejemplos. Ningún resultado Lean utiliza sus salidas.

El avance es una condición suficiente explícita para un conjunto de máximos, junto con una condición necesaria de fallo que se deduce de la palabra. No se ha eliminado la posibilidad de una continuación impagada fuera de ese conjunto, ni se ha probado que la palabra completa pueda sostenerla. Los demás multiplicadores y rangos conservan el estado del índice. No se usa monotonía entre multiplicadores.
