# Erdős 612(ii) · Una desigualdad de entrada asintóticamente óptima para el precio de LXXII

**Ivaj · Nota XCII.** Asistencia de IA en investigación, exploración, programación, formalización y exposición. Se utilizan la equivalencia de Ivaj, la descomposición de LXIV y LXXI, los contactos de LXVII, el precio de LXXII, el reparto de LXXIV y la reserva de LXXVIII. El argumento es analítico y se ha formalizado en Lean desde la palabra. No precisa las comparaciones numéricas de XCI ni el inventario de certificados v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 92`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 92 --export nota-92` y entre en `nota-92`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $t=9,r\ge80$ se obtiene una desigualdad de entrada al máximo del saldo de cualquier llegada superior a la que pueda seguir una ventana negativa. Sean $(X,Y)$ el extremo, $H$ el saldo, $j(A,B)$ el precio inicial de LXXVIII y $b=2H-j(A,B)$. Ponemos $[u]_+=\max(u,0)$ y recordamos el precio de LXXII,
$$
\begin{aligned}
 F(x)&=11r+19[4r-x]_++[2x-11r]_+,\\
 P(x,L)&=[x+L-12r-1]_+,\\
 M(x,L)&=[\min\{10r,32(x-5r),15L-x-5r-8,12L+x-14r-8\}]_+,\\
 Z(x,L)&=F(x)+13L-\tfrac{12}{7}P(x,L)-\tfrac14 M(x,L).
\end{aligned}
$$
La nueva estimación es
$$
 \boxed{Z(X,Y)+\frac{37}{2}b\ \ge\ C_*r-309,\qquad
 C_*=\frac{1851603}{51925}.} \tag{1}
$$
El coeficiente principal $C_*$ es el mayor posible para este miembro izquierdo y un error aditivo acotado, en el modelo auxiliar de llegadas. En la sección 6 se da una familia con igualdad hasta el término constante. No se afirma que estas llegadas cierren periodos deficitarios ni que el término 309 sea óptimo.

La pendiente $37/2$ permite conservar el pago local de LXXII. Frente a $Z+203b/10\ge1839r/50-280$ de LXXVIII, la nueva estimación aporta información adicional cuando $(9/5)b>(1839/50-C_*)r+29$. Se pueden conservar ambas estimaciones.

## 2. Modelo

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

Las dos parejas dan $qx+py\le2rpq$ y $qz+wy\le2rqw$. Se utilizan las cotas de `Hill.low` y `Lake.horizontal`. En cada paso superior $p+2q\ge29$, $q\ge7$, y para $q=7,8,9,10,11,12,13$ se tiene respectivamente $p+w\ge99,38,26,21,18,16,15$.

## 3. Tramo inicial estrictamente positivo

Escribimos $T=2x+L$, $D=x+14L$ y, en un paso de saldo $m\ge1$,
$$
 V=\Delta T+25m=24(m-1)+3(w-1)\ge0,
$$
donde $\Delta$ significa valor final menos valor inicial. Definimos
$$
 J=\min(14r,\max(D,T-13r)),\qquad
 K=67(T+[L-r]_+)+24(J-14r).
$$
Afirmamos que
$$
 \Delta K+1675m\ge0. \tag{2}
$$

Primero se tiene $24\Delta J+67V\ge0$. Para el término $D$ truncado en $14r$ es (4) de LXXVIII, pues allí se usó el truncamiento más alto $14r+44$. Para $T-13r$ basta si $m\ge2$ observar que $V\ge12m$ y $24(25m-V)\le67V$. Si $m=1$ se tiene en el origen $x\le13r+13L$, de modo que $T-13r\le D$. Para comprobarlo, la pareja izquierda y $p\le27-q$ dan
$$
 (2q-27)x\le(27-q)((2q-27)r+q-18+L)
$$
bajo la hipótesis contraria $x>13r+13L$. En efecto se compara $p$ con $27-q$ en $p(x+(2q-27)r+9-p+L)$, usando $q\ge12$. Para $q=12,13$ se usa además $2x+L\le27r-9$ y para $14\le q\le26$ basta sustituir o comparar los coeficientes. Véanse `Spire.one` y `tollPaid`.

Si $L\le r$, esto prueba (2). Con $L>r$ se tiene $J=14r$ y $J'\ge14\min(r,z)$. Si $z\ge L$ basta $V\ge0$. Si $z<L$, la disminución de $67[L-r]_++24J$ es a lo sumo $336(L-z)$. Queda por ver $67V<336(p-q)$. Al sustituir $p=27+m-q-w$ queda $1272m+672q+537w<10881$. Las cotas de la sección 2 dejan únicamente
$$
 (17,11,1),\ (15,12,1),\ (14,12,2),\ (14,13,1).
$$
En las cuatro ternas, sustituyendo en las dos parejas y en la marca inicial, se obtienen $R+14z\ge14r$ y $L-z\le V$. Son `Spire.late` y `priceStep`. Esto prueba (2) incluso cuando se atraviesa el nivel $L=r$.

Sea $k=7-j(A,B)\ge0$. La reserva de LXXVIII da
$$
 A+B\ge14r-51-k,\quad\text{o}\quad
 2A+B\ge27r-57-k,\quad\text{o}\quad
 A+2B\ge27r-89-2k .
$$
En el primer caso se usa $T+[B-r]_+\ge2(A+B)-r$ y $D\ge A+B$ en el inicio. En los otros dos basta $J\ge\min(14r,T-13r)$ y $B\le A$. En conjunto
$$
 K(A,B)\ge1809r-8099-182k. \tag{3}
$$

## 4. Una corrección que no cuesta saldo al cambiar de dirección

Sea
$$
 B_*(x,L)=\left[\min\left\{
 \frac{12}{31}(x-12L-\tfrac{18}{5}r),\
 \frac{12}{19}(x-6L-6r+18),\
 x-\tfrac{33}{5}r-1\right\}\right]_+ .
$$
Para $Z_*=Z+B_*$ se cumple en **todo** paso superior
$$
 Z_*(x,L)-Z_*(R,z)\le37m . \tag{4}
$$
Cuando $B_*$ no disminuye es el precio de LXXII. Para el resto escribimos $d=B_*(x,L)-B_*(R,z)>0$. Por el mínimo se tiene alguna de
$$
 d\le\tfrac{12}{31}(\alpha+12\beta),\qquad
 d\le\tfrac{12}{19}(\alpha+6\beta),\qquad
 d\le\alpha\ \text{y}\ R\le9r. \tag{5}
$$
La última restricción vale porque para $R>9r$ el tercer término en la salida supera al primero. La condición $B_*>0$ implica $x>33r/5+1$ y $x>6L+6r-18$. Por `Port.neutralOnly` y `Port.masks`, si $m\le0$ necesariamente $m=0$, $q\ge15$, $p\ge7$, $\Delta M\le0$, $\Delta P\le0$. En particular $B_*$ vale cero cuando hay una ventana negativa posible. Se tiene $F(x)-F(R)\le2\alpha$. Para $m=0$ basta sustituir $p=27-q-w$ en $d\le13\beta-2\alpha$, usando cada opción de (5). En $(11,15,1)$ las dos primeras opciones permiten exactamente $24$, el margen disponible. En $(14,13,1)$ la dirección conserva $x-12L$. La pareja izquierda exige $x+14L\ge14r+70$ y por ello $R+14z\ge14r+44$. Al comparar los términos del mínimo se obtiene $B_*(R,z)\ge B_*(x,L)$, excluido en el caso en estudio.

Para $m\ge1$ sea
$$
 Q=\tfrac{12}{7}[w-p]_+
  +\tfrac14\max(0,-32\alpha,15\beta+\alpha,12\beta-\alpha).
$$
Se tiene $12\Delta P/7+\Delta M/4\le Q$. La desigualdad a probar se reduce a $d+Q\le13\beta-2\alpha+37m$. Detallamos las comprobaciones lineales.
* Si $\beta\ge0$, se sustituye por $d$ el máximo de $\alpha,(\alpha+12\beta)/2,2(\alpha+6\beta)/3$. Es suficiente por (5) y $d>0$. Separando $w\le q$ y $w\ge q$, cada opción cumple la cota usando $p,w\ge1$, $m\ge1$, $q\ge7$ y $p+2q\ge29$.
* Si $\beta<0$ entonces $\alpha>0$ por (5), y $Q=[15\beta+\alpha]_+/4$. Para $R\le9r$ basta usar $d\le\alpha$. Para $q\ge14$ se usa $m\ge1$. Para $7\le q\le9$ se usan las tres cotas correspondientes de la sección 2. Para $10\le q\le13$, $4x\le37r$ y las parejas implican $4p(27-2q)<37(p+w-q)$. Sustituyendo cada uno de esos cuatro centros queda la cota, con la terna $(14,13,1)$ ya excluida. En $q=12$ se puede separar $13\le p\le16$ y $p\ge17$.
* Si $\beta<0$ y $R>9r$, se usa $0<d\le2(\alpha+6\beta)/3$. Se comprueba $8(\alpha+6\beta)+3[15\beta+\alpha]_+\le12(13\beta-2\alpha+37m)$ sustituyendo los centros $7\le q\le13$ con las cotas de la sección 2 y usando $q\ge14$ para el resto. De nuevo se excluye $(14,13,1)$.

Las comprobaciones de (4) están en `SpirePack`, `SpireCeil`, `SpireFlow` y `SpireMix`. El escalado del código es $2945B_*$ para `adjust` y $2945\cdot40040 Z_*$ para `rate`.

## 5. Empalme en el primer paso de saldo no positivo

Tomamos el origen $(x,L)$ del primer paso de saldo no positivo, eventualmente la ventana disponible después de la llegada. En dicho corte
$$
 \boxed{1147 K\le51925 Z_*+223320 r.} \tag{6}
$$
He aquí una forma de comprobar los coeficientes. Por la condición de contacto entera se tiene $x\le12r$, $x+L\le13r$ y por las parejas
$$
 2x\le12L+12r-36\quad\text{o}\quad
 4x\le11L+33r-22\quad\text{o}\quad
 6x\le10L+50r-10 .
$$
Se usan $F(x)\ge2x$, $J\le14r$ y $J\le x+14L$. Con $L\ge r$ bastan $P\le r$, $M\le10r$ y $B_*\ge0$. Para $L<r$ y $x+L>12r+1$ se usa la estimación de LXXII
$$
 4(-300r+12000)+175M\le28(25(2x+13L)-37T)-1200P.
$$
Para $L<r$ y $x+L\le12r+1$ tenemos $P=0$. Al sustituir en (6) basta
$$
 24x+\frac{888}{67}(J-14r)+\frac{25}4M
 \le 288L+\frac{223320}{2077}r+25 B_*.
$$
Si $M>0$ se usa $M\le15L-x-5r-8$. Si $M=0$ basta sustituir la rama activa del mínimo de $B_*$ como cota inferior, junto con cada una de las tres alternativas para $x$. Las nueve implicaciones lineales se prueban en `Spire.narrow`. La rama de $x-12L$ y el centro 15 determinan el coeficiente límite. Al omitir las constantes aditivas y normalizar $r=1$, las dos rectas $x+14L=14$ y $4x=33+11L$ se cruzan en $(616/67,23/67)$.

Si $I$ es el saldo hasta ese corte, por (2) se tiene $K(A,B)\le K(x,L)+1675I$. Usando $1147\cdot1675=51925\cdot37$, (6) y (4) en el resto de la llegada,
$$
 51925(Z(X,Y)+37H)\ge1147 K(A,B)-223320r.
$$
En la salida se ha usado $B_*(X,Y)=0$. Con (3), $b=2H-7+k$ y $8099\cdot37/1675+259/2<309$, se obtiene (1). El coeficiente de $k$ que se descarta es positivo. Las pruebas `Spire.enter` y `Spire.universal` incluyen el caso de tramo inicial vacío, los pasos neutros y los de pérdida y devolución sin restricciones de orden.

## 6. Optimalidad de la constante principal

Sea $k\ge1$ entero, sin relación con el parámetro usado en (3), y $r=103850k$. Tomamos $(A,B)=(1366976k-18,69998k+5)$ y
$$
 (14,13,1)^{34348k}\ (11,15,1)^{2470k}\
 (14,13,1)^{3990k}\ (12,14,1)^{10385k}.
$$
Los extremos de los cuatro tramos son $k$ veces las parejas
$$
 (954800,35650),\quad (920220,45530),\quad
 (872340,41540),\quad (737335,62310),
$$
sumando en cada caso $(-18,5)$. En el último extremo es posible $(10,15,1)$. Todas las ventanas satisfacen los contactos enteros y las dos marcas, como se comprueba por el índice de cada tramo en `Spire.arrival`. El saldo es máximo en el último extremo. Por $2A+B=27r-31$ y el lema de precio de LXXXIX se tiene $j=7$, luego $b=76676k-7$. Se obtiene
$$
 W(X,Y)=12r+\tfrac{29}{2},\qquad Z(X,Y)=22r+29,\qquad
 Z(X,Y)+\tfrac{37}{2}b=C_*r-\tfrac{201}{2}.
$$
Así (1) no puede valer con coeficiente mayor y error acotado independiente del rango. En particular tampoco puede sustituirse 309 por un número menor que $201/2$. Se trata de optimalidad para este precio en las llegadas auxiliares. La comprobación no incluye el cierre de un ciclo de capas.

## 7. Alcance y reproducción

La familia tiene $b/(2r)\to19169/51925$, que es estrictamente menor que $24/65$ de XCI. También queda por debajo de la comparación más ajustada de XCI al usar el denominador 200 para todos los rangos. La familia escapa a `Wisp.ready` y `Stair.zone`. Por sí sola no indica que exista un descenso impagado. Una prueba necesita ajustar el control de la salida o aprovechar información que exceda la desigualdad (1).

`Spire.remained` comienza en una palabra cíclica hipotéticamente deficitaria para $t=9,r\ge80$ y conserva (1) junto con una llegada y la condición de falta de financiación de XC. No se ha eliminado esa última posibilidad. La clasificación analítica completa sigue abierta.

Extraer en una carpeta vacía con Lean 4.37.1 y Python 3 con las aserciones habilitadas. Ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls99.py
sh reproduce99.sh
~~~

El guion permite compilar los 433 módulos. La auditoría recompiló los 13 módulos nuevos en una carpeta temporal con las 420 dependencias previamente compiladas y sus fuentes verificadas por huellas contra XCI. Las 29 consultas de axiomas, 24 nuevas y cinco de enlace, usan solo `propext`, `Classical.choice` y `Quot.sound`. Los controles de Python comprueban las ventanas de las llegadas para $k=1,2,5$ y las identidades de la constante. Los teoremas nuevos son independientes de esos controles y de la hipótesis numérica de XCI.
