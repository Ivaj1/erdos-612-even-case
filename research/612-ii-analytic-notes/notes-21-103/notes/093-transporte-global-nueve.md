# Erdős 612(ii) · Transporte global con dos precios para el multiplicador nueve

**Ivaj · Nota XCIII.** Asistencia de IA en investigación, programación, formalización y exposición. Se utilizan la equivalencia de Ivaj, las descomposiciones de LXIV y LXXI, los contactos de LXVII, el reparto de LXXIV, la reserva de LXXVIII y las notas XCI y XCII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 93`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 93 --export nota-93` y entre en `nota-93`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y alcance

Para $t=9$ y $r\ge10000$ la cota eventual se sigue de una sola desigualdad de transporte, válida para palabras de periodo arbitrario. Se admiten retrocesos, cambios de dirección, cualquier número de ventanas de suma 27 y 28 y todos los cruces. La reserva se emplea una sola vez. No se consulta el inventario de v30 ni la triangulación de XLIII.

**Es una prueba híbrida.** La deducción cíclica se formaliza en Lean, condicionada a la existencia de precios con las propiedades de la sección 4. La construcción de los precios y su justificación se dan a continuación, con dos evaluaciones racionales externas de un máximo escalar. Las comprobaciones usan 100 intervalos de desplazamiento comunes a todos los rangos de este teorema. XLIII alcanzaba 500 mediante otra comprobación. El interés de esta nota es el argumento de transporte. La clasificación puramente analítica y los rangos menores por esta vía quedan abiertos.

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
Se pide el contacto exacto del centro $y$, los dos contactos de sus vecinos con $y$ y las dos marcas. Es la hipótesis `Bank.Window`, necesaria en la palabra. En particular $qx+py\le2rpq$ y $qz+wy\le2rqw$. En adelante $D=x-L$, $s=\alpha+\beta=2q-p-w$ y $D'=R-z=D-s$. Un paso superior parte de $D\ge0$. Se usan $p+2q\ge29$ en pasos superiores y $q\ge7$, con $p+w\ge99,38,26,21,18,16,15$ para $q=7,8,9,10,11,12,13$ respectivamente.

## 2. Una entrada con dos pendientes

Sea $j=j(A,B)$ el precio entero de LXXVIII, $j\le7$. Si hay déficit, por `Sill.residual` existe un camino superior de $(A,B)$ al punto $(X,Y)$ con suma $h$ y sumas parciales $\le h$. Allí son posibles una ventana de saldo negativo, por lo que $X\le15r/2$, y una continuación superior de saldo $-k$, con sumas parciales $\le0$, seguida de un cruce $D\ge0\ge D'$. La continuación es el descenso de `Sea.funded`. Con $b_h=2h-j<2r$ se tiene
$$
 \mathrm{bill}>b_h-2k,\qquad
 \mathrm{bill}=\begin{cases}-2m D/s,&m<0,\\-m,&m\ge0.\end{cases}
$$
La ventana negativa disponible en el máximo puede diferir del primer paso de la continuación. En cada corte escribimos $b=2\sum m-j$, sumando desde $(A,B)$ hasta ese corte.

Usamos $[u]_+=\max(u,0)$ y
$$
\begin{aligned}
 B_*&=\left[\min\left\{\tfrac{12}{31}(x-12L-\tfrac{18}{5}r),\
 \tfrac{12}{19}(x-6L-6r+18),\ x-\tfrac{33}{5}r-1\right\}\right]_+,\\
 \Phi&=2x+13L+B_*,\qquad P_0=[x+L-12r-1]_+,\\
 Z_{37}&=\Phi-\tfrac{12}{7}P_0,\qquad Z_{51}=\Phi-\tfrac57 P_0 .
\end{aligned}
$$
El escalado entero de `Flint.phi` es $2945\Phi$ y el de `Flint.pr` es $20615 Z_i$. En todo paso superior con $m\ge0$ se cumple
$$
 37m+\Delta Z_{37}\ge\max(0,5s-270),\qquad
 51m+\Delta Z_{51}\ge\max(0,7s-378),                                  \tag{1}
$$
con $\Delta$ igual al valor final menos el inicial. Además, si $m\ge4$ y $s>0$,
$$
 37m+\Delta\Phi\ge5s,\qquad 37m+\Delta Z_{37}\ge5s.                   \tag{2}
$$

Detallamos las comprobaciones de `FlintHinge`, `FlintBase` y `FlintSecond`. Si $B_*$ decrece, su disminución se acota por una de las tres expresiones
$$
 \tfrac{12}{31}(\alpha+12\beta),\quad \tfrac{12}{19}(\alpha+6\beta),
 \quad\alpha\ \text{con}\ R\le9r.
$$
Para (2) se sustituye cada una o cero y se usa $\Delta P_0\le[w-p]_+$. Basta distinguir $m\ge8$ o $q\ge10$ y $s>0$, con $p,w\ge1$, $p+2q\ge29$, $q\ge7$, $m\ge4$. Para $m\ge8,s\le0$ las mismas sustituciones dan la cota cero de (1) para 37. Con $0\le m\le7$, si $B_*$ no decrece se usa $2\alpha\le13\beta+37m$ o la compensación de `Basin.flag13` en las cuatro excepciones. Si decrece se tiene $x,R\ge11r/2$ y la máscara inicial de XCII es cero, por lo que `Spire.price` implica la cota. Para pasar a 51 se usa $p-w\le14m$ si $m\ge1$. Si $m=0$ y $P_0$ decrece, `Flint.quiet` da $q=14$ y `Port.neutralOnly` da $B_*=0$ en el origen. Las cotas reforzadas de (1) solo necesitan (2) cuando $s>54$, pues entonces $p+q+w>30$ y $14m-[p-w]_+\ge2s-378$.

Consideremos el primer corte donde el siguiente paso de la llegada tiene $m\le0$, usando la ventana disponible en el máximo si hace falta. Todos los pasos anteriores tienen $m\ge1$. Sea $I$ la suma hasta el corte. Por XCII
$$
 K+1675 I\ge 1809r-8099-182(7-j),
$$
con $K=67(2x+L+[L-r]_+)+24(\min(14r,\max(x+14L,2x+L-13r))-14r)$. Las dos estimaciones en ese corte son
$$
 1147K\le51925 Z_{37}+223320r,\qquad
 51K\le1675 Z_{51}+24790r .
$$
En `Flint.low37` y `low51` se usan $x\le12r$, $x+L\le13r$, y, cuando $L<r$, alguna de las desigualdades
$2x\le12L+12r-36$, $4x\le11L+33r-22$, $6x\le10L+50r-10$, junto con la definición de $B_*$. Separando $L\ge r$ y $P_0>0$ se obtienen las cotas por aritmética lineal. Con $b=2I-j$ queda
$$
 37b/2\ge 2r,\quad Z_{37}+37b/2\ge35.659r-309,\quad
 Z_{51}+51b/2\ge40.28r-426 .                                          \tag{3}
$$
En ese mismo corte, usando $K\le67(2x+L+[L-r]_+)$ se obtiene además
$$
 0.4\Phi+37b/2\ge39.9r-2.16D.                                        \tag{4}
$$
Las tres cotas de (3) se propagan a lo largo de cualquier sucesión de pasos de saldo no negativo por (1).

## 3. La última entrada en la banda

A partir de aquí reutilizamos la letra $d$ para la diferencia normalizada. Ponemos $d=D/r$, $H=\Phi/r$, $\lambda=37b/(2r)$ y $U=17/2$. Mostramos que se puede empezar en un corte con $0\le d\le U$ tal que todo el camino restante hasta el cruce está en esa banda, y en la entrada se tiene
$$
 \lambda\ge2,\qquad H+\lambda\ge35.6,\qquad
 \begin{cases}
 H+\lambda\ge39.9-2.16d+0.6H, &\text{o bien}\\
 H+\lambda\ge35.6+\tfrac{14}{51}[H-23.5]_++5(U-d).&
 \end{cases}                                                         \tag{5}
$$
Las dos últimas alternativas corresponden a `firstKey` y `lastKey`.

En efecto, $h-I\le r$ por (3) y $2h-j<2r$. En el camino concatenado, si $u$ es el margen restante hasta la cota de las sumas parciales, $u\ge0$ y $x+u$ no aumenta por `Lake.book`. Hasta el primer paso negativo después del corte de la sección 2, $u\le r$. En ese paso $x\le15r/2$, luego de ahí en adelante $D\le17r/2$. Si se llega antes al máximo, allí ya se tiene $X\le15r/2$ y $u=0$. En particular el origen del cruce está en la banda.

Si el tramo desde el corte inicial está en la banda, se aplican (3) y (4). Si hay una última entrada desde fuera, todos los pasos hasta incluir la entrada son no negativos. Se propaga (3) y se aplica (1) al último con $s/r\ge U-d$ en su destino. En particular $H+\lambda\ge35.659-579/r+5(U-d)$ y $H+(51/37)\lambda\ge40.28-804/r+7(U-d)$, que implican la segunda alternativa de (5). Esto es `Flint.cut` con `deliver`. No se cobra una reserva por cada reentrada.

## 4. Dos precios que se unen en un solo máximo

Sea $P$ la función lineal por tramos con vértices
$$
 (0,48),\quad (25/8,135/4),\quad (13/2,25),\quad (17/2,25).
$$
Es convexa, con pendientes $-114/25,-70/27,0$. Para cada $a\ge-10$ tomaremos dos densidades $f_a,M_a$ y usaremos
$$
 A_a(d)=\int_d^U f_a(t)\,dt,\quad B_a(d)=\int_0^d M_a(t)\,dt,\quad
 I(a)=\min(0,\tfrac{14}{51}(23.5-25+a)).
$$

La desviación de un corte es $P(d)-H$. Un paso ordinario tiene coste $\tau=-37m/r$. Si el cruce final tiene $m\ge0$, basta omitirlo porque $\mathrm{bill}\le0$. Si $m<0$, se añade la fracción $\xi=D/s\in[0,1]$ del cruce con $d'=0$, $H'=15(L+\xi\beta)/r$ y $\tau=-37m\xi/r=37\,\mathrm{bill}/(2r)$. Las propiedades requeridas son

* $B_a\ge0$ y $B_{-10}(U)\le2$, con $B_{-10}$ creciente en sentido amplio.
* En la entrada (5), si $P(d)-H\le a$, entonces $A_a(d)+H+\lambda\ge35.6-I(a)$.
* Si las dos desviaciones de un paso son $\le a$, entonces
$$
 \tau+H-H'\le A_a(d')-A_a(d),\qquad \tau\le B_a(d)-B_a(d').           \tag{6}
$$
* Para $0\le d\le U$ se cumple
$$
 P(d)-a+A_a(d)+B_a(d)+I(a)\le35.6.                                   \tag{7}
$$

Tomamos $a$ máximo entre $-10$ y las desviaciones de todos los cortes, incluido el punto final. Si $a=-10$, el segundo precio basta para dar $\sum\tau\le2\le\lambda_{\rm ini}$. En otro caso se toma un punto de máximo. Sumamos la primera desigualdad de (6) hasta él y la segunda desde él. El coste total es a lo sumo
$$
 A_a(d_*)+B_a(d_*)+H_* - A_a(d_{\rm ini})-H_{\rm ini}
 \le35.6-I(a)-A_a(d_{\rm ini})-H_{\rm ini}\le\lambda_{\rm ini}.
$$
Aquí $H_*=P(d_*)-a$. Por tanto $\mathrm{bill}\le b_h-2k$ y se contradice la hipótesis de déficit. El argumento incluye el máximo en los extremos y el recorrido vacío.

En `Flint.Rule` se usan unidades sin dividir por $r$. La función `deviation` recibe $(D,\Phi)$ y devuelve $rP(D/r)-\Phi$. Para $\theta=ra$, `left` y `right` devuelven $rA_a(D/r),rB_a(D/r)$ y `cap` devuelve $r(35.6-I(a))$. Para argumentos fuera del dominio requerido pueden prolongarse por cero. Todos los valores para argumentos racionales son racionales. `Flint.join` hace la concatenación de máximos, `spent` el cobro final, `nineWords` el enlace con cualquier palabra. En Lean se asume `scalar r`, la existencia de precios que cumplen esas propiedades.

## 5. Construcción de las densidades

En cada intervalo de pendiente $-k$ de $P$, se toman máximos separados para $M_a$ y $f_a$ de las siguientes parejas de valores. Los valores en puntos de corte aislados son irrelevantes.

1. Siempre se admite $(0,-2-3k/5)$.
2. Se admite $(0,0)$ si
$$
 P(d)-a\le(37d-54)/11+432/10000.
$$
3. Se usan los enteros $p,w\ge1$, $q\ge11$, $m\le3$, con $m\ge1$ si $q\le13$ y $m\ge2$ si $q=11$. Así $0<s\le54$. Se admite
$$
 \left(\frac{-37m}{s},\frac{-37m+2\alpha-13\beta}{s}\right)
$$
si existen $Y\ge0$ y $X=d+Y$ tales que
$$
\begin{aligned}
 X+Y&\le14,\qquad 2X+Y\le27,\qquad 2d+15Y\ge P(d)-a,\\
 (q-p)X-pY&\le p(2q-27)+\epsilon_p,\qquad
 (q-w)Y-wX\le w(2q-27)+\epsilon_w,\\
 \epsilon_p&=\frac{[p(9-p)+[(p-q)(q-w+p)]_+]_+}{10000},\qquad
 \epsilon_w=\epsilon_p\text{ con }p,w\text{ intercambiados}.
\end{aligned}                                                       \tag{8}
$$
Se puede omitir cualquier opción con $M\le0$, $f\le-5$. Las cotas $0\le M_a\le16$, $-5\le f_a\le11$ se comprueban en el programa sobre todas las opciones de soporte de longitud positiva. Para la primera y segunda opción son inmediatas.

### Pasos ordinarios y fracción de cruce

Si $s>0$ y $m\ge4$, (2) y $f_a\ge-5$, $M_a\ge0$ dan (6). Para $s>0$, $m\le3$ se cumplen las restricciones de la tercera opción por `Hill.low`. Si $B_*$ vale cero en ambos extremos, se interpola el segmento de $(x,L)/r$ a $(R,z)/r$ con altura lineal $2X+13Y$. La convexidad de $P$ conserva $2d+15Y\ge P(d)-a$ en todo el segmento. Las dos marcas dan las restricciones de tamaño. Para la primera pareja se parte de
$$
 (q-p)x-pL\le r p(2q-27)+p(9-p).
$$
El miembro izquierdo varía en $(p-q)(q-w+p)$ al pasar al otro extremo. La segunda pareja se trata desde el extremo opuesto, invirtiendo la ventana. Esto da (8) en todo el segmento por `Flint.facets`. La integral de la tercera opción sobre la longitud $s/r$ da (6).

Si $B_*>0$ en algún extremo, `Flint.bump` da $m\ge0$ y $37m+\Delta\Phi\ge0$. En efecto, una caída negativa de saldo es imposible por `Spire.vanish` y $\alpha,\beta\ge2$ cuando $m<0$. Además $x-L\le8.5r$ y $x>12L+3.6r$ implican $x+L<9.4r$ en un extremo activo. De ahí $P_0=0$ en ambos extremos por la longitud del paso, y se aplica (1). En un extremo activo $11H\le37d-54$ por el primer término de $B_*$. La función $P(d)-(37d-54)/11$ tiene constante de Lipschitz menor que 8, y $|d-d'|\le54/r$. La segunda opción está pues disponible en todo el intervalo, lo que prueba (6).

Si $m<0$ en el cruce, las correcciones son cero en ambos extremos completos por `Flint.noBump`. La porción hasta $d'=0$ satisface (8) por el mismo argumento, esta vez usando la desviación en la intersección. Se integra sobre $\xi s/r$ y se obtiene el coste indicado en la sección 4. `Flint.portion` verifica las identidades incluso para $\xi=0$.

En un retroceso $s\le0$ se cumple
$$
 37m\ge -16s,\qquad 37m+\Delta\Phi\ge-11s.
$$
Con $M_a\le16$ y $f_a\le11$ esto da (6), incluyendo $s=0$. Para la comprobación se sustituye la misma cota para la disminución de $B_*$ que en (2). Con $q\ge11$ basta $s\le0$ y $p,w\ge1$. Para $7\le q\le10$ se usan además las cotas sobre $p+w$ de la sección 1. Los únicos descartes adicionales necesarios son
$$
 (24,9,2),\ (25,9,1),\ (26,9,1),\ (19,10,2),\ (20,10,1),\ (21,10,1).
$$
En cada uno se contradicen $2(x-L)\le17r$ y la pareja derecha al usar $p((27-2q)r+q-9)\le(p+w-q)x$ de `Lake.flat`. Son las comprobaciones de `Flint.rear` y `backwards`.

### Entrada

Sea
$$
 J_a(d)=\min(0,2.16d-4.3-0.6(P(d)-a)).
$$
Se tiene $J_a(U)\le I(a)$. Donde $J_a<0$ la primera opción da $f_a\ge-J_a'$. Donde $J_a=0$ se tiene $P(d)-a\le3.6d-43/6\le(37d-54)/11$, de modo que $f_a\ge0$. Luego $J_a(d)\le I(a)+A_a(d)$. Con la primera alternativa de (5), $H+\lambda\ge35.6-J_a(d)$ y se concluye. Con la segunda, $H\ge25-a$ y $A_a(d)\ge-5(U-d)$ dan la afirmación cuando $I(a)<0$. Cuando $I(a)=0$ y $H<23.5$, la comparación con $35.6$ en (5) por sí sola no paga un $A_a$ negativo. En este último caso se usa precisamente $H+\lambda\ge35.6+5(U-d)$, que procede de $35.659-579/r\ge35.6$ y está incluida en `lastKey`. La parte positiva de la segunda alternativa de (5) es importante.

## 6. Máximo escalar y verificación externa

Sea $E(a)$ el máximo del miembro izquierdo de (7) en $[0,U]$. Para un $a$ fijo, la condición (8) se proyecta en $d$ por eliminación de $Y$. Basta comparar cada cota inferior de $Y$ con cada cota superior y conservar las desigualdades independientes de $Y$. El soporte en $d$ es un intervalo porque $P$ es convexa. Los intervalos de longitud cero no afectan a las integrales. En cada intervalo entre extremos de soporte y vértices de $P$, el miembro izquierdo de (7) es afín de pendiente $P'+M_a-f_a$. El máximo se alcanza en uno de los extremos. Se evalúan los extremos con aritmética racional.

Al aumentar $a$ solo se añaden opciones, luego $E(a)+a$ es no decreciente. Para $a\ge48$ la tercera opción ya no varía, y para $a\ge54$ tampoco la segunda. Así $E(a)\le E(54)+6<20$ para $a\ge48$, usando $I(a)=0$ en esa semirrecta. Partiendo de $a=48$ se itera
$$
 b=\lceil 10000(a+E(a)-35.6)\rceil/10000 .
$$
Se comprueba $b<a$ y $E(a)+a-b\le35.6$. Para todo $z\in[b,a]$ se obtiene $E(z)\le E(a)+a-z\le35.6$. Se sustituye $a$ por $b$ hasta alcanzar o rebasar $-10$. El paso usa monotonía de $E(a)+a$, sin suponer monotonía de $E$ ni de la clasificación en $t$.

El archivo `controls100.py` contiene dos evaluaciones. La primera proyecta sin la cota de altura, conserva las cotas superiores de altura y recorta en cada uno de los tres tramos de $P$ antes de recorrer los cortes de izquierda a derecha. La segunda genera las ternas por suma, elimina $Y$ con las tres rectas de soporte de $P$ ya impuestas mediante coeficientes enteros y recorre los intervalos en sentido inverso. Se exige igualdad racional de $E(a)$ y de $B_a(U)$ en cada evaluación. Los dos cálculos usan el mismo modelo matemático.

Se obtienen 342 soportes iniciales, incluida la opción adicional de valor cero. Se cubre $[-10,48]$ con 100 intervalos hasta $-2289/200$. El mayor $E(a)$ entre los extremos derechos ensayados es menor que $35.559$ en $a=-20477/10000$. Se trata de un valor muestreado. La cota certificada entre extremos es $35.6$. En el umbral inferior,
$$
 B_{-10}(U)=\frac{54616475147717179582707414134111}{29878582311012620823930211920000}<2 .
$$
Así queda justificada cada propiedad de la sección 4. La construcción se aplica simultáneamente a todos los rangos $r\ge10000$.

## 7. Reproducción y límites

Extraer en una carpeta vacía con Lean 4.37.1 y Python 3 con las aserciones habilitadas. Ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls100.py
sh reproduce100.sh
~~~

El guion permite compilar los 445 módulos. Para esta auditoría se recompilaron los 12 módulos nuevos en una carpeta temporal con las 433 dependencias ya compiladas y sus fuentes verificadas por huellas contra XCII. Las 38 consultas de axiomas, 33 de los nuevos módulos y cinco de enlace, usan solo `propext`, `Classical.choice` y `Quot.sound`. La definición de los precios por integrales, la prueba de que satisfacen `Flint.Rule` y las comparaciones de esta sección son externas a Lean. En particular `Flint.nineWords` es un teorema condicional.

No se deduce aquí una demostración puramente analítica para $t=9$, ni la clasificación completa. El problema concreto para sustituir la parte externa es demostrar (7) y la cota de masa sin el recorrido de soportes y desplazamientos, o encontrar densidades mayores que den ambas cotas por integración directa. Para bajar el rango hay que ajustar también las pérdidas aditivas de (3), la entrada tardía y los errores de (8). No se ha utilizado ninguna extrapolación en $t$.
