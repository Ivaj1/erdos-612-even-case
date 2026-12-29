# Erdős 612(ii) · Interpolación de precios y elección del corte en el multiplicador nueve

**Ivaj · Nota XCVII.** Asistencia de IA en investigación, experimentación, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 97`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 97 --export nota-97` y entre en `nota-97`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

En el transporte de XCIII, para $t=9,r\ge10000$, queda demostrado **sin hipótesis de cobertura** que se paga cualquier recorrido cuyo máximo de desviación sea $\le-1$. Se admiten pasos de suma 27 y 28 en cualquier orden, retrocesos, pérdidas en cualquier lugar y el cruce fraccionario final. Se construye el corte del recorrido en Lean, incluida la elección de escala en XCVI. El enunciado central es `Moor.below`. La reducción a la cola $a>-1$ se llama `Moor.reduce`.

El teorema para todas las palabras `Moor.nineWords` conserva la hipótesis `Moor.above`. Esta nota no usa la comprobación externa de XCIII y no sustituye aún la totalidad de aquella demostración híbrida.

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


## 2. El máximo existe también en el modelo entero

Usamos los resultados de XCIII, secciones 2 y 3. En caso de déficit basta considerar una entrada con `Flint.openKey`, un recorrido superior finito hasta el origen de una ventana de cruce y el cruce. Reutilizamos $d$ para la diferencia dividida por $r$. Escribimos
$$
 U=17/2,\qquad d=(x-L)/r,\qquad H=(2x+13L+B_*)/r,\qquad
 P(d)=\max\{48-4.56d,(1130-70d)/27,25\}.
$$
$B_*$ es la corrección de XCIII y $0\le d\le U$. Si $m\ge0$ en el cruce, se omite su coste no positivo. Si $m<0$, se incluye la porción $\xi=(x-L)/s$ hasta $d'=0$, con $H'=15(L+\xi\beta)/r$. En este caso $s>0$ por las restricciones de la ventana.

Sea $a$ el máximo de $P(d)-H$ en todos los cortes, incluido el punto final. En Lean se toma $i=1$ si el cruce se omite e $i=s$ en otro caso. Para $R_0=2945ir$, $D_0=R_0d$, $H_0=R_0H$, el desvío en unidades de $675R_0$ es el entero
$$
 \max(32400R_0-3078D_0,\ 28250R_0-1750D_0,\ 16875R_0)-675H_0.
$$
Estos valores son enteros también en la intersección del cruce. `Moor.finalChoice` da el último punto y `Moor.choose` divide el recorrido en dos partes. El argumento empieza al final con el máximo entre el último corte ordinario y el valor final. Al anteponer un paso se conserva el corte elegido si el nuevo valor no es mayor. Si lo es, se unen las dos partes antiguas, se antepone el paso y se toma vacía la nueva primera parte. Se preservan el saldo total y el recuento de pérdidas.

Si $-4\le a\le-1$, `Moor.select` da exactamente `Cliff.Captured` a escala $u=675i$ con $b=a+2$ en las unidades de XCVI. Por `Cliff.covered` se concluye en esa franja. Trataremos $a\le-4$ con
$$
 c=\min(7,-4-a),\qquad H\ge P(d)+4+c.
$$
Si $c<7$ hay igualdad en el corte elegido. Si $c=7$ solo se requiere la desigualdad.

## 3. Contactos y pendientes permitidas

En esta región $H\ge29$. Como $11H\le37d-54$ en un extremo con $B_*>0$, se tiene $B_*=0$. Se utiliza el precio $51$ de XCVI y se toma $\lambda=51K/(2r)$ en la entrada de presupuesto doble $K$. De `Flint.openKey` se obtiene
$$
 \lambda\ge102/37,\qquad H+\lambda\ge40.175+3.6(U-d).                 \tag{1}
$$
La primera alternativa de entrada da $(51/37)(39.9-2.16d)+(1-0.4\cdot51/37)H$ como cota inferior de $H+\lambda$. Sustituyendo $H\ge P(d)+4$ se obtiene la segunda desigualdad de (1) en los tres tramos. La otra alternativa da $7433/185+(255/37)(U-d)$.

Sea $\tau=-51m/r$, con el factor $\xi$ en el cruce. Construimos precios $F,B$ nulos en 0, con pendientes $f,g$ respectivamente, de modo que
$$
 \tau+H-H'\le F(d')-F(d),\qquad \tau\le B(d)-B(d').                 \tag{2}
$$
Bastan $0\le f\le3.6$, $0\le g\le2.685$ y, para $s>0,m\le3$, en todo el segmento
$$
 fs\le51m-2\alpha+13\beta,\qquad gs\ge-51m .                        \tag{3}
$$
Los demás casos usan `Flint.widePay` y `Flint.backwards` como en XCVI. En el régimen de (3) se tienen en el segmento, con $Y$ la interpolación de $L/r$,
$$
 q(d+Y)\le p(d+2Y+2q-27)+\epsilon,\quad qY\le w(d+2Y+2q-27)+\epsilon,\quad
 2d+15Y\ge P(d)+4+c.
$$
Aquí $\epsilon=0.1$, o $0.002$ si $m\le0$. Son las desigualdades de XCVI y la convexidad de $P$. Al aumentar la cota inferior de $H$ se conservan las exclusiones de `Cliff.defects`.

Para $m\ge0$, basta exigir además
$$
 f\le3\ (d\ge2.3),\quad f\le2\ (d\ge3.936+0.097c),\quad
 f\le1\ (d\ge5.643+0.131c).
$$
En efecto, la única restricción nueva procede de $51m-2\alpha+13\beta<3.6s$. Si $m=0$ se obtiene por sustitución $q=14,15,16,17,18$ y $w\le4,3,2,1,1$ respectivamente. Si $m>0$ quedan $q=11,12,13,14$ con $w\le1,3,2,1$ respectivamente. Sustituir en las parejas prueba las cotas indicadas. En particular para $(p,q,w)=(14,12,2)$ hay que usar ambas. La derecha da $4Y\le d-2.95$ y la izquierda $2d+16Y\ge41.9$, imposibles con $d\le8.5$. Véase `Moor.clear`.

Si $m<0$, se tiene $m=-1$, $15\le q\le18$ y $p=26-q-w$. Con $\epsilon=0.002$, las parejas implican
$$
 (q-2w)H\le(2q+11w)d+15w(2q-27)+0.03,\qquad
 (q-2p)H+(13q-11p)d\le15p(2q-27)+0.03.
$$
Cuando el coeficiente de $H$ es positivo se sustituye la correspondiente recta inferior. Cuando es negativo se elimina $H$ entre las dos parejas. Se obtiene la siguiente lista de implicaciones. Los intervalos son envolventes y los decimales son racionales exactos. La última columna indica una cota superior para $f$ y una inferior para $g$. En el extremo derecho se usa la convención semiabierta, con todas las cotas superiores de soporte redondeadas estrictamente hacia fuera.

| $q$ | $w$ | Intervalo de $d$ | $(f_{\max},g_{\min})$ |
|---|---|---|---|
| 15 | 5 | $[0.324+0.046c,0.989-0.026c)$ | $(2.42,2.685)$ |
| 15 | 4 | $[1.736+0.066c,2.319-0.008c)$ | $(1.63,2.685)$ |
| 15 | 3 | $[3.215+0.104c,3.751)$ | $(0.84,2.685)$ |
| 15 | 2 | $[5.145+0.136c,5.251)$ | $(0.05,2.685)$ |
| 16 | $\ge5$ | $[0,0.502)$ | $(2.42,2.32)$ |
| 16 | 4 | $[1.031+0.071c,1.956-0.032c)$ | $(2.5,2.32)$ |
| 16 | 3 | $[2.666+0.090c,3.445-0.015c)$ | $(1.81,2.32)$ |
| 16 | 2 | $[4.701+0.140c,5.001)$ | $(1.13,2.32)$ |
| 17 | $\ge4$ | $[0,1.201-0.052c)$ | $(2.5,2.04)$ |
| 17 | 3 | $[2.193+0.093c,2.800-0.037c)$ | $(2.56,2.04)$ |
| 17 | 2 | $[4.303+0.144c,4.387)$ | $(1.96,2.04)$ |

Para $q=18,w\ge4$ basta la fila de $16,w\ge5$, y para $q=18,w=3$ la de $16,w=4$. Las demás posibilidades se excluyen. La demostración `Moor.loss15` a `Moor.loss18` usa directamente las dos parejas. Junto con `Moor.clear` se obtiene `Moor.payment`.

## 4. Dos familias afines

En cada fila se da el extremo derecho del tramo y las dos pendientes hasta él, todo multiplicado por 1000. El primer extremo izquierdo es 0. La primera familia se usa para $0\le c\le9/4$, la segunda para $9/4\le c\le7$. En el punto común se puede elegir cualquiera.

| Extremo primero | $1000f$ | $1000g$ | Extremo segundo | $1000f$ | $1000g$ |
|---|---|---|---|---|---|
| $324+46c$ | 2420 | 2320 | $324+46c$ | 2420 | 2320 |
| $989-26c$ | 2420 | 2685 | $989-26c$ | 2420 | 2685 |
| $1031+71c$ | 2420 | 2040 | $1201-52c$ | 2420 | 2320 |
| $1736+66c$ | 2420 | 2320 | $1031+71c$ | 3600 | 0 |
| $2319-8c$ | 1630 | 2685 | $1956-32c$ | 2500 | 2320 |
| $2666+90c$ | 2420 | 2040 | $1736+66c$ | 3600 | 0 |
| $3215+104c$ | 1810 | 2320 | $2319-8c$ | 1630 | 2685 |
| $3751$ | 840 | 2685 | $2193+93c$ | 3000 | 0 |
| $3936+97c$ | 3000 | 0 | $2662+26c$ | 2560 | 2040 |
| $4303+37c$ | 2000 | 0 | $2666+90c$ | 2560 | 0 |
| $4387$ | 1960 | 2040 | $3445-15c$ | 1810 | 2320 |
| $4701+133c$ | 2000 | 0 | $3303+64c$ | 3000 | 0 |
| $5001$ | 1130 | 2320 | $3751$ | 840 | 2685 |
| $5145+47c$ | 2000 | 0 | $3936+97c$ | 3000 | 0 |
| $5251$ | 50 | 2685 | $5643+131c$ | 2000 | 0 |
| $5643+131c$ | 2000 | 0 | $8500$ | 1000 | 0 |
| $8500$ | 1000 | 0 |  |  |  |

Cada tramo cumple las implicaciones de la sección 3. La primera familia conserva una sola cobertura sin huecos hasta $3.751$. A partir de $9/4$ desaparecen los tres soportes de $w=2$. Se separan además los de $w=4$ entre $q=16$ y $q=15$, pues $1.956-0.032c\le1.736+0.066c$. En esos huecos se puede aumentar $f$ y anular $g$. Algunos soportes se prolongan para mantener afines todos los extremos hasta que se anula la longitud correspondiente. Por ejemplo $2.662+0.026c\ge2.800-0.037c$ en la segunda familia. No se asigna un pago independiente a cada visita del recorrido a un mismo intervalo.

Las desigualdades de (3) se integran en cada paso, incluido el cruce hasta la intersección. En Lean las pendientes se aplican a diferencias de enteros en la escala de la sección 2. `Moor.mix` prueba las parejas para toda combinación entera no negativa de los extremos. `Moor.enlarge` conserva la restricción sobre las pendientes al cambiar la escala. `Moor.between` permite aplicarla en cada unidad y `Moor.transit` suma (3). Los lemas `move`, `sliceStep` y `follow` prueban (2) para cualquier concatenación.

## 5. Comparación global

Se cumple
$$
 P(d)+4+c+F(d)-F(U)+B(d)\le40.175 .                                  \tag{4}
$$
Para demostrarlo se usa que $P$ es el máximo de tres rectas. Para cada recta la expresión es afín en $d$ entre extremos consecutivos. En los extremos la expresión es afín en $c$ dentro de cada familia, pues los tramos son ordenados, sus longitudes son afines y sus pendientes constantes. Basta pues la interpolación en los dos parámetros. Los máximos de cada familia en los valores extremos de $c$ son, respectivamente,
$$
 39.39653,\quad40.17033875,\qquad 39.3997675,\quad39.767975 .
$$
En $c=7$, $B(U)=2.75049<102/37$. La interpolación y las desigualdades se prueban en Lean con `Moor.convex`, `margin`, `shallowLeaves`, `deepLeaves`, `peak` y `ceiling`. No se usa un barrido de desplazamientos ni de rangos.

Si $c<7$, sumamos el primer precio de (2) hasta el máximo y el segundo desde él. El coste total queda acotado por
$$
 H_*+F(d_*)+B(d_*)-H_{\rm ini}-F(d_{\rm ini})
 \le40.175+F(U)-H_{\rm ini}-F(d_{\rm ini})\le\lambda_{\rm ini}
$$
por (4), $f\le3.6$ y (1). Si $c=7$, el segundo precio basta desde el principio. Esto es `Moor.covered` y, ensamblado con XCVI y la elección del máximo, `Moor.below`. No queda una hipótesis de existencia del corte. La hipótesis `Moor.above` de la reducción final exige la desigualdad de coste solo cuando el máximo supera $-1$.

## 6. Reproducción y alcance

En una carpeta extraída con Lean 4.37.1 y Python 3, ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce104.sh
~~~

El guion permite recompilar los 475 módulos. En la auditoría se recompilaron los 16 nuevos sobre las 459 dependencias verificadas por huellas de XCVI. Las 64 consultas de axiomas dieron 58 con `propext`, `Classical.choice` y `Quot.sound`, tres con solo `propext` y tres sin axiomas. `controls104.py` comprueba los números de la sección 5 como control independiente. La demostración no presupone su resultado.

El intervalo restante $a>-1$ permite soportes nuevos, incluidas pérdidas de dos unidades, y puede tener $B_*>0$. El argumento anterior no se extiende automáticamente. Los rangos menores y otros multiplicadores mantienen el estado del índice.
