# Erdős 612(ii) · Transporte analítico en la franja de menor margen de XCIII

**Ivaj · Nota XCVI.** Asistencia de IA en investigación, experimentación, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 96`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 96 --export nota-96` y entre en `nota-96`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué se demuestra

Para $t=9$ y $r\ge10000$ se paga el recorrido completo extraído en XCIII cuando el máximo de la desviación $P(d)-H$ está en $[-4,-1]$. El parámetro que daba el menor margen entre las evaluaciones de XCIII, $-20477/10000$, queda en esta franja. Aquí se admiten todas las mezclas, los retrocesos, los pasos neutros y la fracción del cruce. Las cotas son uniformes en el desplazamiento y en el rango. El teorema `E612.Cliff.covered` se prueba en Lean sin la comparación externa de XCIII.

El resultado para el ciclo completo en `Cliff.nineWords` es **condicional**. Queda pagar los recorridos no incluidos en `Captured`. En particular no se eliminan aquí las dos colas de desviaciones ni los rangos menores. XCIII sigue dando una prueba híbrida para el rango completo desde 10000. La presente nota se apoya en su reducción a caminos y en los resultados anteriores, sin usar la hipótesis `Flint.scalar`.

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

## 2. Normalización y cambio de precio

A partir de aquí reutilizamos $d$ para la diferencia dividida por $r$. Sea $U=8.5$, $s=2q-p-w$ y escribamos
$$
 d=(x-L)/r,\qquad
 H=(2x+13L+B_*)/r,\qquad
 P(d)=\max\{48-4.56d,(1130-70d)/27,25\}.
$$
$B_*$ es la corrección no negativa de XCIII, sección 2. Se parte de un camino en $0\le d\le U$ con presupuesto entero doble $K$ que satisface `Flint.openKey`. Si el cruce final tiene $m\ge0$, se omite su coste, que es no positivo. Si $m<0$, se añade la fracción $(x-L)/s$ del cruce hasta $d=0$ y se toma allí $H=15(L+(x-L)\beta/s)/r$. Sea $a$ el máximo de $P(d)-H$ en los cortes, incluido el punto final. Suponemos $-4\le a\le-1$ y ponemos $b=a+2$.

La primera simplificación es que $H\ge P(d)+1\ge26$. Si $B_*>0$, `Flint.lip` da $11H\le37d-54\le260.5$, imposible. La corrección se anula en los cortes. La segunda es que en este dominio se puede usar el precio $51$ durante todo el recorrido. Ponemos $\lambda=51K/(2r)$ y $\tau=-51m/r$, con el factor correspondiente en el cruce. En la entrada se tiene
$$
 H+\lambda\ge 40.1+2.42(U-d).
 \tag{1}
$$
En efecto, la primera alternativa de (5) en XCIII implica
$$
 H+\lambda\ge (51/37)(39.9-2.16d)+(1-0.4\cdot51/37)H .
$$
Se usan $H\ge26$ y $2.16\cdot51/37>2.42$. En la segunda alternativa se obtiene directamente
$$
 H+\lambda\ge7433/185+(255/37)(U-d).
$$
Así queda margen respecto a $40.1$ incluso en la entrada tardía.

## 3. Restricción simultánea de los dos contactos

Para $s>0$ con $p+q+w\le30$ se trabaja en el segmento de cada paso. Escribimos $Y=L/r$ al principio y usamos interpolación lineal. Las dos parejas de XCIII dan en todo el segmento
$$
 q(d+Y)\le p(d+2Y+2q-27)+\epsilon,\qquad
 qY\le w(d+2Y+2q-27)+\epsilon,                                      \tag{2}
$$
con $\epsilon=0.1$, que se puede reducir a $0.002$ si $m\le0$. Véanse `residueSmall`, `sidePaid` y `facesFit`. En todo el segmento $2d+15Y\ge P(d)-a$ por convexidad, de modo que $S=d+2Y$ cumple $3S\ge19.6$. Las cotas de `Flint.suit` dan $q\ge11$, $m\ge2$ si $q=11$ y $m\ge1$ si $q\le13$.

Si $m=-l<0$, la suma de (2) da
$$
 (2q-27+l) S\le (27-q-l)(2q-27)+0.004.
$$
Para $l\ge2$ se contradice $3S\ge19.6$ ya con $l=2$. La diferencia entre los dos miembros tras la sustitución es cuadrática en $q$ y se usa $(q-16)^2\ge0$. Para $l=1$ se excluyen $14$ y $q\ge19$ por sustitución y $(q-19)^2\ge0$. Por tanto
$$
 \boxed{m=-1,\qquad 15\le q\le18.}                                   \tag{3}
$$
Este es `Cliff.defects`.

Para localizar el paso de pérdida, $p=26-q-w$. Al sustituir $Y=(H-2d)/15$ en la pareja derecha se obtiene
$$
 (q-2w)H\le(2q+11w)d+15w(2q-27)+0.03 .
$$
Si $q>2w$ se usan las tres cotas inferiores de $H$. La pareja izquierda da
$$
 (q-2p)H+(13q-11p)d\le15p(2q-27)+0.03.
$$
Si $q<2p$ se puede usar en su lugar la combinación con la derecha que elimina $Y$. Las siguientes cotas se han redondeado hacia fuera. Todos los decimales designan números racionales exactos.
$$
\begin{aligned}
 I_5&=[0.231-0.046b,\ 1.041+0.026b],\\
 I_4&=[1.604-0.066b,\ 2.337+0.009b],\\
 I_3&=[3.026-0.086b,\ 3.751],\\
 I_2&=[4.871-0.137b,\ 5.251],\\
 G&=4.013-0.145b,\qquad J=4.431+0.022b,\qquad g=4.419-0.141b .
\end{aligned}
$$
Para $q=15$, $w$ está entre 2 y 5 y $d\in I_w$. Por ejemplo, $w=2$ usa la segunda recta de $P$ en la pareja derecha y la eliminación de $Y$ en la izquierda. Para $16\le q\le18$ basta la unión
$$
 \mathcal O=[0,3.751]\cup[G,J]\cup[g,5.251].
$$
Con $w\ge4$ se usa $p\le22-q$, y con $w\le3$ se sustituyen las cotas enteras. Esta unión contiene los cuatro $I_w$.

## 4. Dos precios por unidad de diferencia

Definimos $B(0)=F(0)=0$ por las pendientes siguientes. Las convenciones en puntos aislados no afectan a las integrales. Para $B$ ponemos
$$
 B'=2.32\,{\bf1}_{\mathcal O}+0.365\sum_{w=2}^5{\bf1}_{I_w}.
$$
Se cuenta una sola vez la unión, incluso si se superponen los dos intervalos superiores. Sea $L_2$ el extremo inferior de $I_2$. Ponemos
$$
 E=\max(5.251,5.379-0.132b),\qquad D_0=\min(8.5,7.921-0.308b).
$$
Los extremos consecutivos de los intervalos de $F$ son
$$
 0,\ 1.53,\ 2.94,\ 3.751,\ g,\ L_2,\ 5.251,\ E,\ D_0,\ 8.5.
$$
Las nueve pendientes correspondientes son
$$
 2.42,\quad 1.63,\quad 0.84,\quad 1.96,\quad 1.10,\quad
 0.05,\quad 1.96,\quad 1,\quad 0.
$$

Para cada paso de $(d,H)$ a $(d',H')$, incluidas las porciones de cruce, se cumplen
$$
 \tau+H-H'\le F(d')-F(d),\qquad \tau\le B(d)-B(d').                 \tag{4}
$$
Para el segundo precio y $s>0$ solo hay que considerar las pérdidas. Se usan (3), $s=3q-26$ y $51/19<2.685$, $51/22<2.32$. Para el primero basta en el caso de (2) comprobar
$$
 sF'\le 51m-2\alpha+13\beta=24q+38m+15w-351.
$$
Si el miembro derecho alcanza $2.42s$, no hay restricción. Para $m\ge1$, solo quedan $(17,11,1),(15,12,1),(14,12,2),(14,13,1)$, en orden $(p,q,w)$. Las tres primeras son imposibles en (2) con $d\le8.5$, la última solo puede ocurrir donde $F'\le1$. Para $m=0$ solo quedan $q=14$ con $w\le3$, $q=15$ con $w\le2$ y $q=16$ con $w=1$. La pareja derecha impone los umbrales de $d$. Para $m=-1$ se aplican las mismas desigualdades que localizaron las pérdidas. Los tres argumentos son `paid`, `quiet` y `minor` con `major`. Las pendientes se verifican para todos los desplazamientos de la franja simultáneamente.

Si $s>0$ y $m\ge4$, la cota para $\Phi$ de `Flint.widePay` aplicada al precio sin máscara basta porque $F'\le2.42<5$. Si $s\le0$, se usan las dos cotas de `Flint.backwards` y $0\le B'\le2.685<16$. El cambio de 37 a 51 favorece ambos casos. En el cruce se combinan las dos parejas de los extremos completos, sin exigir que el extremo posterior al cruce cumpla la cota de desviación. Solo se impone la cota en la intersección.

## 5. El máximo y la concatenación

La desigualdad decisiva, `Cliff.peak`, es
$$
 P(d)-a+F(d)-F(U)+B(d)\le40.1.                                      \tag{5}
$$
Una comprobación directa separa $d\le3.751$, $3.751\le d\le5.251$ y $d\ge5.251$. En la primera región la recta de pendiente $-4.56$ alcanza su máximo corregido en $1.53$, pues $B'+F'$ pasa allí de al menos $4.74$ a lo sumo $4.315$. La recta de pendiente $-70/27$ es creciente tras sumar $B+F$ en esa región. En la segunda, los máximos posibles son $3.751$, $\min(J,g)$ y $5.251$. El posible descenso de $\min(J,g)$ hasta $g$ no supera $0.315(70/27-1.96)$ y se recupera ya entre $g$ y $L_2$ porque $L_2-g\ge0.444$ y $2.32+1.10-70/27>0.82$. En la tercera región bastan sus extremos por las pendientes de las dos rectas activas.

Por sustitución en los cuatro puntos restantes, los valores en $1.53,3.751,U$ son máximos en $b=-2$ y no exceden $39.87$. En $5.251$ el máximo está en $b=-12/163$ y es menor que $40$. Para ver los signos basta escribir la longitud de $[G,J]\cap[0,g]$ como $\min(J,g)-G$ y usar las definiciones de $E,D_0$. Los únicos cambios de pendiente en $b$ provienen de estos tres mínimos o máximos. La prueba formal usa directamente aritmética lineal con los mismos intervalos. No necesita barrer valores de $a$.

Tomamos un corte de desviación máxima $a$, de coordenadas $d_*,H_*$. Hasta ese corte se suma el primer precio de (4) y desde él el segundo. Por (5) y $B\ge0$,
$$
 \sum\tau\le H_*+F(d_*)+B(d_*)-H_{\rm ini}-F(d_{\rm ini})
 \le40.1+F(U)-F(d_{\rm ini})-H_{\rm ini}\le\lambda .
$$
La última desigualdad usa (1). Vale también si el máximo está en el primer o último corte. Por la definición del coste del cruce resulta la desigualdad `Sea.bill` requerida en `Flint.holds`.

## 6. Correspondencia con Lean y reproducción

La formalización limpia denominadores. Se elige un entero $u>0$ y se escala $r$ a $R=2945ur$. Se codifica $b$ por $Rb$, $d$ por $1000Rd$, $H$ por $1000RH$ y $F,B$ por $10^6R$ veces sus valores. Se toma $u$ múltiplo de $675$ y, para un cruce negativo, también del denominador $s$ usando por ejemplo $675s$. Así todos los valores necesarios son enteros, incluida la desviación máxima escalada. `Zone` equivale a la cota de desviación y `Touch` a la desigualdad contraria. Un camino con máximo en la franja se divide en dos caminos `Lane` en un máximo. Si solo se alcanza en la fracción final, se permite el segundo camino vacío y el testigo de igualdad en `End`. Esta elección de escala y del corte a partir de la descripción en coordenadas se explica aquí. En Lean `Captured` pide la existencia de esos datos.

`mix` y `between` demuestran las condiciones en cada punto intermedio tras multiplicar por una longitud entera. `CliffUnit` y `CliffWalk` demuestran la suma exacta de las pendientes. `move` y `sliceStep` aplican las cotas a las ventanas y al cruce. `follow`, `collect`, `toBill` y `covered` ensamblan el camino con el presupuesto de `openKey`. `reduce` y `nineWords` dejan como única hipótesis adicional `Cliff.remaining`, que pide la compensación de los demás caminos del modelo auxiliar. No se afirma que cada camino auxiliar proceda de una palabra.

Desde una carpeta extraída con Lean 4.37.1 y Python 3,

~~~sh
sha256sum -c SHA256SUMS
sh reproduce103.sh
~~~

El guion permite recompilar los 459 módulos. En la auditoría se recompilaron los 14 nuevos en una carpeta temporal con las 445 dependencias de XCIII ya compiladas y sus fuentes contrastadas por huellas. Hay 52 consultas de axiomas, 51 con `propext`, `Classical.choice` y `Quot.sound` y una sin axiomas. `CliffBase` emite una advertencia de sintaxis antigua de herencia de estructuras. En `CliffCross` también hay un aviso por el nombre antiguo `if_pos`. `controls103.py` ilustra los precios sobre ventanas enteras y comprueba ejemplos aritméticos. Ninguna afirmación universal depende de sus resultados.
