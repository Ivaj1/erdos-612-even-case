# Erdős 612(ii) · Pago algebraico de la familia de LXXIII

**Ivaj · Nota LXXVII.** Asistencia de IA en investigación, exploración, programación, verificación y redacción. Se usan resultados de LXI–LXIX, LXXI y LXXIV–LXXVI. La prueba nueva en Lean prescinde tanto del inventario de v30 como de las comparaciones de perfiles externas de LXXV.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 77`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 77 --export nota-77` y entre en `nota-77`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $t=9$, $r\ge80$, escribimos $h=b/2$ para el presupuesto simple, con $b$ entero, y para una marca superior $(x,L)$ ponemos
$$
 D=x-L,\quad U=x+4L,\quad
 T=x+5L-\tfrac3{41}[x+3r+8-14L]_+,\quad [a]_+=\max(a,0).
$$
Bastan las condiciones
$$
 \boxed{\quad 2x\le15r,\quad T\ge\tfrac{232}{25}r,\quad
 T+17h\ge\tfrac{1458r-4269}{82},\quad
 19h\ge D+\min\left(3r-\tfrac{165}2,\tfrac{441r+360}{200}\right)\quad} \tag{1}
$$
para pagar todo descenso, incluido su lado del cruce. Es `Quay.cover`. En particular para cada $r=2l\ge80$ se paga **cualquier continuación de la llegada de LXXIII**, de extremo $(7r+1,r/2+4)$ y presupuesto doble al menos $r-9$. El teorema `Quay.whole` incluye esa llegada y la disponibilidad de su primer paso negativo. La anterior demostración de esta aplicación usaba una comparación externa de funciones lineales por tramos. La nueva utiliza una sola corrección en $T$ y cambios de estimación dictados por los contactos. La región de (1) es distinta de la de LXXV.

**Queda abierta la cobertura universal.** La sección 6 construye otras llegadas fuera de ambas regiones. Su existencia en el modelo auxiliar no implica que den un déficit en una palabra cíclica.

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

## 3. Conservación dentro de cada etapa

Llamaremos zona a las condiciones $2x\le15r$ y $T\ge232r/25$, que se pueden usar desde $r=16$. Escribimos $g_5=5\beta-\alpha$ y $P=x+3r+8-14L$. Los dos primeros límites de (2), $x\ge L$ y $z\ge L$ dan para $v>0$
$$
 232e<25(p+5w)(2q-27),\qquad 232e<150p(2q-27).
$$
Además $cx>dr$ con $c>0$ implica $de<cp(2q-27)$. Para cada $14\le q\le24$ estas condiciones son lineales en $p,w$. Junto con $p,w\ge1$ y $p+w\le26-q$, dan en `QuayCap`
$$
 2s\ge11v,\quad w=1\Longrightarrow q\ge15,\quad
 g_5\ge11v\text{ salvo }(p,q,w)=(10,14,2),\quad
 s<19v\Longrightarrow 2x\le13r. \tag{4}
$$
Para la excepción se tiene $x\le5r$ y $g_5=8$.

Sea $\lambda(x)$ la función escalonada que empieza en $8$ y pasa a $11,17,703/41$ al superar respectivamente $5r,13r/2,7r$. Para $v>0$ llamemos $f$ a $\max(17,\lambda(x))$ si $s\ge19v$, a $8$ para la excepción y a $11$ en los demás casos. Así $f\ge\lambda(x)$. Tenemos
$$
 T(R,z)-T(x,L)\ge fv. \tag{5}
$$
En efecto $P$ baja en $\alpha+14\beta$. Para $s\ge19v$ basta $41g_5\ge703v$. Por $14\le q$, $p+w\le26-q$ y la exclusión de $q=14,w=1$, los únicos casos pendientes son $(9,15,2)$, con $g_5=17$ y $x\le7r$, y $(10,15,1)$, con $g_5=11$. En este último $14z\le x+3r-6$ y $z=L+5$ dan $P\ge84$, que baja exactamente en 84. Se recupera $252/41$. En los casos lentos se aplica (4).

Si $m=0$, $T$ no disminuye. El único caso con $g_5<0$ es $(12,14,1)$ con $g_5=-3$. De $13z\le x+r-5$, $z=L+2$ y $2x\le15r$ se tiene $P\ge41$ y $P$ baja en 41. Esto explica el coeficiente $3/41$.

Para tratar la devolución sea $u$ la cota todavía disponible para el coste parcial y
$$
 C(x,L,u)=T(x,L)-\int_x^{x+u}\lambda(t)\,dt .
$$
Es una suma de partes positivas. Se mantienen $u\ge0$, $2(x+u)\le15r$ y $C\ge232r/25$. Un paso con $m\le u$ cambia $u$ a $u-m$. Como $R\le x+m$ y $\lambda$ crece en sentido amplio, la integral disminuye en al menos $m\lambda(x)$, también para $m<0$. Para $m>0$ basta probar
$$
 41(g_5+\lambda(x)m)\ge3[-\alpha-14\beta]_+ . \tag{6}
$$
De $C\ge232r/25$ se sigue $25(x+5L-8u)\ge232r$. Con la pareja derecha esto excluye $w=1$ cuando $q\le13$ y $2x\le13r$. Si $w\le q$ y $q\le9$ la pareja izquierda obliga a $x\ge(27-2q)r+q-9>15r/2$. Para $10\le q\le13$ y $w\le q$ se utiliza además $cp(27-2q)<d(p+w-q)$ cuando $cx\le dr$ y $c>0$. Sustituyendo los cuatro techos de $x$ en orden creciente se deduce (6) por desigualdades lineales, salvo $x\le5r$, $(14,13,2)$, donde $P$ y el nuevo $P$ son no positivos y basta $g_5+\lambda(x)m\ge0$. Para $q\ge14$ o $w>q$ se usa directamente $q\ge7$, $m\ge1$ y $\lambda\ge8$ con la separación de $q=7,8,9$. Véanse `QuayGain` y `QuayLoss` para el desglose.

Así $C$ no disminuye. Tras el paso inicial de una etapa con pérdida neta $k>0$ se descuenta una integral de longitud $v-k$ a la derecha de $R$. Su extremo no supera $x$ y la integral es a lo sumo $f(v-k)$. Al final se ha agotado esa devolución. Por (5) y la conservación de $C$ se obtiene $\Delta T\ge fk$. Cuando $k=0$ basta $\Delta T\ge0$. En ambos casos se conserva la zona (`QuayStage`). No se exige signo individual a las ventanas intermedias.

## 4. Cambios de estimación

El presupuesto simple cambia en $-k$. Siempre que $D+c\le nh$ con $c\ge0$, esa desigualdad se conserva si $s\ge nv$ o $k=0$. También paga el cruce si $s\ge nv$ y $v>0$, pues el cargo es $Dv/s$. Si la primera ventana con $s<nv$ y $v>0$ permite pasar a otra estimación suficiente, se cambia **antes** de hacer el paso, incluso si es el cruce final. Esta inducción es `Sea.relay`. No suma dos reservas para un mismo paso.

En la zona se dispone de las siguientes estimaciones sucesivas.

1. Por (4) basta $D\le11h/2$.
2. Bastan $D\le8h$ y $T+8h\ge53r/4-35$. En efecto, para $s<8v$ se tiene $4(27x+39L)\le583r-1540$ por (2)–(4) (`Quay.rush`). Como $27x+39L=11(x+5L)+16D$, resulta $D\le11h/2$.
3. Sea $J=T-\frac38[10r-T]_+$. Se tiene $\Delta J\ge11k$. Solo hay que examinar $(10,14,2)$, para el que $k\le1$ y $T\le10r-8$ por (2), de modo que la parte positiva aporta lo que falta. Las condiciones
$$
 T+8h\ge53r/4-35,\qquad J+11h\ge72r/5-36 \tag{7}
$$
se conservan simultáneamente. Con $r\ge80$ bastan (7) y $D+r/20\le10h$. Si $s<10v$ y $5D\le r$, ya se tiene $D\le8h$. En el otro caso, `Quay.sprint` da $5(19x+29L)\le576r-1440$. Se utiliza $19x+29L=8(x+5L)+11D$ y $J\le x+5L$ para obtener $D\le8h$.
4. También bastan (7), $r\ge80$ y $D+3r/5\le23h/2$. Si $2s<23v$, entonces $5D\le18r$ por `Quay.four`. Se vuelve al punto 3.

Hay una segunda vía, dentro de la región de LXXVI definida por $2x\le15r$, $14L>x+3r-6$ y $5U\ge48r$. Allí se dispone de `Cove.tenPay` para $D\le10h$ y $14U+126h\ge175r-460$, y de `Cove.highPay` para
$$
 U+11h\ge703r/50-38,\qquad D+(441r+360)/200\le19h. \tag{8}
$$
Ahora para $r\ge80$ se puede sustituir la segunda condición de (8) por $D+9r/40\le23h/2$ (`Quay.middlePay`). En efecto si $2s\ge23v$ y $g\ge11v$, se conserva el nuevo par de desigualdades por `Cove.raiseBy`. Para $v>0$ si falla una de ellas, en el sentido de las dos cotas locales de $s,g$, se tiene $s<19v$ por `Cove.fast`. En particular $x\le5r$, $L\ge r$ y $w\ge2$. Se pasa a `Cove.tenPay`. La desigualdad en $U$ que se necesita se sigue de las hipótesis, y $D>10h$ exigiría $2D>3r$. El lema `Quay.point` excluye esto combinando (3) con $21x+29L=10U+11D$ y el último límite de (2).

## 5. Pago exterior y cambio al primer paso lento

De (1) se sigue (7), por sustitución de $T\ge232r/25$ y de la cota inferior de $T+17h$, separando $T\le10r$ y $T\ge10r$. Mientras $s\ge19v$ en la primera ventana de cada etapa de $k>0$, (1) se conserva por (5) y por la cota sobre $-\Delta D$. Se paga asimismo un cruce de esa velocidad. Consideremos entonces la primera ventana negativa que obliga al cambio, con $s<19v$. Por (4) se tiene $2x\le13r$.

* Si $5U<48r$, se aplica el punto 4 de la sección anterior. Para obtener $D+3r/5\le23h/2$ a partir de $T+17h$ interviene $57x+81L=23(x+5L)+34D$. En (3), para $q=16,17$ y $w=1$ se toman respectivamente $(n,e_0)=(537,7),(480,9)$ con esos pesos. En el caso $q=16$, $w\ge2$ se tiene $x\le5r-7$. Un fallo exigiría simultáneamente $r-b\in\{20,21\}$, $13\le L-r\le15$ y $7\le5r-x\le9$. La sustitución de estos enteros contradice las desigualdades lineales. `Quay.before` contiene las demás sustituciones de (3).
* Si $5U\ge48r$ ya estamos en la región de LXXVI. `Quay.inside` da directamente `Cove.ten` cuando $D\le10h$, y la primera desigualdad de (8) en caso contrario. Si $D+9r/40\le23h/2$, se aplica `Quay.middlePay`. Si falla esta última desigualdad, se deduce la segunda de (8). En efecto, solo requiere trabajo la rama $D+3r-165/2\le19h$ de (1). Por `Cove.slow`, $w\ge2$, $L\ge r$, $x\le5r$. Se tiene $p\ge4$ pues $x\le pr$ y un fallo de las dos cotas en $D$ junto a (1) obliga a $x>3r$. Así $14\le q\le19$. Para $q=14,15,16,17,18$ se separan los casos $p\le8,6,6,5,4$, respectivamente. Para $p$ pequeño y para $q=19$ sirve la última desigualdad de (2) (`Cove.widen`), cuando es necesario junto a una cota en $x$. Para $p$ mayor se aplica (3) con pesos $36,78$ y $(n,e_0)$ respectivamente $(558,2),(486,5),(408,7),(372,9),(336,11)$. El desglose completo está en `Quay.choose`.

Esto prueba (1) mediante `Quay.turnOuter` y `Quay.cover`.

Para la llegada de LXXIII se toman $r=2l$, $l\ge40$, $(A,B)=(26l-9,2l-1)$, $l-3$ pasos $(14,13,1)$ y dos pasos $(13,14,1)$. El máximo $H=l-1$ deja $b=2H-j(A,B)\ge r-9$. En el extremo $(7r+1,r/2+4)$ hay una ventana negativa $(9,16,1)$ y se tiene
$$
 41T=761r/2+1002,\qquad D=13r/2-3.
$$
Para $b=r-9$ se da la igualdad $82T+697b=1458r-4269$. Las demás condiciones de (1) se verifican de inmediato. Se obtiene `Quay.whole`. También, para $r\ge357$, $7r+2\le x\le15r/2$, $x+10L\ge12r$, $b\ge r-9$ y $41(r-b)\le9(x+10L-12r)$ implican el pago por (1), sin la comparación externa de LXXV (`Quay.capSeven`).

## 6. Una entrada con dos tramos largos

Sea $r=200l$ con $l\ge2$. En el modelo de ventanas se puede ir desde $(2560l,160l)$ a $(1648l,84l)$ con $76l$ pasos $(14,13,1)$. Siguen $19l$ pasos neutros $(12,14,1)$ hasta
$$
 (X,Y)=(1401l,122l),\qquad H=76l.
$$
Allí se puede tomar $(10,15,1)$ de coste $-1$. Los lemas `Quay.firstPart`, `Quay.neutralRun` y `Quay.sample` verifican las condiciones enteras de las ventanas y la cota sobre todos los saldos parciales. Como $2(A+B)\ge27r-9$, el término `Bridge.stock` es cero. Se obtiene $j(A,B)\ge0$, de modo que $b\le152l$. Para este presupuesto fallan las siete pruebas de `Quay.tested` y también `Sound.shielded` de LXXV (`Quay.gap`).

La proposición `Quay.residual` demuestra para $r\ge26$ que una palabra deficitaria implicaría un máximo admisible con una ventana negativa disponible, fuera de `Quay.tested` **y con una continuación impagada**. Las pruebas que requieren $r\ge80$ lo incluyen explícitamente en sus hipótesis. La existencia de tal continuación no se ha establecido para el ejemplo, ni se afirma que la llegada se pueda completar a un ciclo deficitario. Hay que mejorar el presupuesto de entrada, el coste del descenso o su acoplamiento. Tampoco se deduce la clasificación de los demás multiplicadores.

## 7. Reproducción

Con Lean 4.37.1 y Python 3, en una carpeta limpia con los archivos del paquete y `lean` en el PATH, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce84.sh
```

El guion compila 268 módulos locales con la biblioteca estándar, incluidos los 15 módulos nuevos `Quay*.lean`, y coteja `audit84.txt` con las 56 consultas de axiomas. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. El programa `controls84.py` reproduce ejemplos con aritmética exacta. La demostración no llama al programa. Se incluyen las notas de apoyo y se cita, sin recompilarla, la equivalencia previa con los grafos.
