# Erdős 612(ii) · Contactos enteros y mínimos simultáneos

**Ivaj · Nota LXVII.** Con asistencia de IA en investigación, programación, formalización y exposición. Las demostraciones nuevas sobre ventanas, caminos, reducciones y enlace con el ciclo se han escrito en Lean 4.37.1. El argumento es uniforme y no necesita el inventario de certificados.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 67`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 67 --export nota-67` y entre en `nota-67`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Objetivo y resultado

Fijamos $r\ge16$, $t=9$, $d=27r-9$. Una palabra de periodo $n>0$ consiste en enteros positivos $a_i,u_i$ tales que
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Se cuentan ambas posiciones vecinas aun si coinciden módulo el periodo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

La nota LXVI ha reducido el problema de transporte a un prefijo de cortes marcados $(A_i,B_i)$, con $A_i\ge B_i$, y un cruce final. Esta nota introduce tres herramientas para ese problema.

* En todo paso con exceso central $q\ge14$ los contactos de la ventana equivalen exactamente a dos desigualdades de techo. Esto incluye pasos de saldo positivo sin cota superior.
* Fijados los extremos del prefijo, la sucesión de excesos centrales y los pasos con $q<14$, existe un recorrido admisible cuyas **dos anchuras son mínimas a la vez en cada posición**. Su saldo total es el mismo.
* Si fallase el reparto de LXVI, fallaría en un prefijo no vacío, estrictamente en $A_i>B_i$, con una forma normal. Entre dos centros sucesivos de al menos 14, $A$ decrece y la suma de anchuras no aumenta en el primer paso, mientras $B$ no disminuye en el segundo. Se obtienen cotas de 7 y 14 para los excesos laterales indicados en (7), con una excepción en la anchura uno. En un tramo de centro constante las dos sucesiones de anchuras son convexas.

`Shore.equivalent` da una equivalencia con la ausencia de esta forma normal para el **criterio suficiente** de LXVI. `Shore.witness` deduce su existencia de una hipotética palabra deficitaria e incorpora las cotas anteriores. La existencia de una forma normal por sí sola no daría tal palabra. Se trata de una reducción estructural. Queda prohibir estas formas o mejorar la forma de compensarlas.

## 2. Dos contactos determinan el tercero

Un corte $(A,B)$ está marcado si
$$
 A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d .
$$
Una ventana entre marcas va de $(x,L)$ a $(R,z)$, con anchuras $L,x,y,z,R$ y excesos centrales $p,q,w$ de $x,y,z$. Las relaciones son
$$
 x+y+z=d+q,\quad p=L+q-z,\quad w=R+q-x,\quad m=p+q+w-27.
$$
Se exige el contacto entero completo en $y$. En $x,z$ se exige el contacto con la contribución de $y$, sin incluir la del vecino exterior a la terna. Se exigen también las dos desigualdades de pareja con $y$. Éste es el modelo `Bank.Window` de LXVI. Es necesario para las ventanas de una palabra. El modelo no impone los contactos que enlazan dos ternas distintas.

Pongamos
$$
 H_q=(2q-27)r+9-q,\qquad
 F_q(x,z;p)\ \Longleftrightarrow\ p\ge1,\quad
 (q-p)\lceil x/p\rceil\le H_q+z .
$$
Para $q\ge14$ se tiene $H_q\ge r-5>0$. Fijados dos cortes marcados de anchuras positivas y $q\ge14$, la condición exacta de ventana es
$$
 \boxed{F_q(x,z;p)\quad\text{y}\quad F_q(z,x;w).}\tag{1}
$$
En efecto, para $i=\lceil x/p\rceil$ el contacto en $x$ pide $x+y-(2r-i)q\le ip$, que da la primera condición. La segunda es simétrica. Recíprocamente $y=d+p-x-L\ge13r+1$. Cuando $p\le q$ la primera desigualdad implica $qx+py\le2rpq$ por $x\le ip$. Cuando $p>q$ basta usar $x+y\le2rq$. En ambos casos $i\le2r$. Igual para $j=\lceil z/w\rceil$.

Hay un refuerzo entero. Si $i\ge j$, entonces $z\le wi$, por lo que $(q-p-w)i\le H_q$. El razonamiento simétrico da
$$
 (q-p-w)\max(i,j)\le H_q.\tag{2}
$$
En los pasos con $m\le0$ sabemos por LXII que $q\ge14$, $q-p-w\ge2q-27>0$. Resulta
$$
 \max(i,j)\le\left\lfloor\frac{H_q}{q-p-w}\right\rfloor\le r-1,\qquad
 x+z\le13(r-1).\tag{3}
$$
En particular, dos de estos pasos consecutivos tienen suma de techos a través del empalme a lo sumo $2r-2$. La contribución de ese vecino al contacto es cero en ambos lados.

Falta el contacto central. Sea $\ell=2r-\lceil y/q\rceil\ge0$ y sea $e=H_q+x+z-q\ell\ge0$ el hueco en el centro. Si $x>\ell p$ se tiene $i>\ell$, y (1) da $(q-p)\ell\le H_q+z$ para $p\le q$. Para $p>q$ se usa $H_q\ge0$. Luego $x-\ell p\le e$. Lo mismo vale para $z-\ell w$. Si los dos sumandos son positivos se necesita además $(q-p-w)\ell\le H_q$, que se deduce de (2) cuando el coeficiente es positivo y de $H_q\ge0$ en otro caso. Esto prueba (1) en ambas direcciones. Véanse `Shore.rule`, `Shore.integerCap` y `Shore.capExact`.

**Límite de (1).** En $r=17$ la ventana
$$
 (L,x,y,z,R)=(71,87,300,76,81),\qquad(p,q,w)=(8,13,7)
$$
tiene marcas, parejas, ambos contactos laterales y las dos desigualdades de (1). En el centro $\ell=10$, $e=12$ y se necesitan $7+6=13$. `Shore.edge13` verifica este fallo del criterio al bajar a 13.

## 3. Reducción simultánea de las anchuras

Un camino de longitud $s$ tiene cortes $(A_i,B_i)$, $0\le i\le s$, y centros $q_i$, $0\le i<s$. Su paso $i$ tiene $x=A_i$, $L=B_i$, $R=A_{i+1}$, $z=B_{i+1}$. Denotemos $D_i=A_i-B_i$. El saldo del prefijo de longitud $j$ es
$$
 M_j=3\sum_{i<j}q_i-27j+D_j-D_0.\tag{4}
$$
De ahí que no cambie $M_s$ si se mantienen ambos extremos y los centros. La suma de pérdidas individuales sí puede cambiar.

Fijemos esos datos y, para cada índice con $q_i<14$, fijemos también los dos cortes de ese paso. El mínimo coordenada a coordenada de dos caminos con esos datos vuelve a ser un camino. Las marcas y $A_i\ge B_i$ se conservan. Para ver (1) tomemos la ventana que proporciona el menor $L$. Al tomar los mínimos se reduce $x$ y se reduce $z$ en cierta cantidad $c\ge0$, mientras $p$ aumenta en $c$. Si $p+c\ge q$ el nuevo test es automático. En otro caso el techo disminuye o se mantiene y es al menos uno. El lado izquierdo del test disminuye al menos en $c$, tanto como el derecho. Para el otro contacto se usa la ventana con $R$ menor y se invierte la orientación. En los índices congelados no cambia nada.

Como son anchuras enteras acotadas, se obtiene un camino mínimo simultáneamente en todas las coordenadas. `Shore.bottom` minimiza la suma y aplica la clausura por mínimos. El camino mínimo es único en los índices considerados.

Sean $i-1,i$ pasos consecutivos con centros al menos 14. Para $q\ge14$ sea
$$
 \pi_q(x,z)=\min\{p\ge1:F_q(x,z;p)\}.
$$
Es un mínimo bien definido porque $p=q$ siempre sirve y todo entero mayor que un valor factible también sirve. En el camino mínimo
$$
 \begin{aligned}
 B_i&=\max(1,B_{i+1}-q_i+\pi_{q_i}(A_i,B_{i+1})),\\
 A_i&=\max(B_i,A_{i-1}-q_{i-1}+\pi_{q_{i-1}}(B_i,A_{i-1})).
 \end{aligned}\tag{5}
$$
En la primera fórmula, reducir $B_i$ facilita el paso anterior, por el mismo argumento de mínimos. En el paso $i$ afecta solo a $p_i$. La segunda se prueba por reflexión y exige además $A_i\ge B_i$. `Shore.tightB` y `Shore.tightA` dicen que cualquier candidato que pase el test correspondiente está por encima del mínimo.

Como ejemplo, con $r=32$ y los cuatro centros iguales a 16, los cortes dados por las filas
$$
 A=(150,145,140,135,130),\qquad B=(40,45,50,55,60)
$$
admiten la reducción
$$
 A'=(150,136,123,110,130),\quad B'=(40,32,41,50,60).
$$
Se ahorran 78 unidades de anchura en los cortes interiores y (4) no cambia. El ejemplo ilustra por qué conviene especificar los índices en las leyes de orden. En el último paso vuelve a subir $A$.

## 4. El prefijo más corto que incumple el reparto

Usemos la reserva $\mathcal R$ de LXI y el precio semientero de LXIV, en escala doble
$$
 b(A,B)=\frac{A-B-3\mathcal R(A,B)}{3r-1},\qquad
 j(A,B)=\lfloor b(A,B)\rfloor-\lfloor-b(A,B)\rfloor.
$$
Recordemos de LXVI que $j\le7$. Un prefijo inicial $U=(A_0,B_0)$ de longitud $s$ con todos los $D_i\ge0$ incumple el reparto si hay un paso adicional de saldo $m$ desde el corte $s$ hasta diferencia $-e\le0$, con $D_s+e>0$, tal que
$$
 2M_s-j(U)<\min(D_s,\max(-m,-2m-e)).
$$
Elegimos el menor $s$ entre todos estos incumplimientos permitidos por el modelo de ventanas, luego la menor suma de centros. Para esos centros elegimos el camino de la sección 3. No es necesario que ese camino vuelva a estar en la palabra inicial. El saldo y el paso adicional se conservan durante la minimización de anchuras.

Se tiene $s\ge1$. En efecto, con longitud cero se tendría $D_0\le48+2m$ por $p,w\ge1$ y la dirección del cruce. Para $m<0$ se tiene $A_0+B_0\le9r$, y la cota de reserva de LXII da $j(U)\le-22$ cuando $D_0\le52$. Como $m\ge-11$, esto basta. Si $m=0$ se anula el peaje de LXII y las mismas estimaciones dan $j(U)\le0$. Si $m=1,2$, o bien $q\ge25$ y las parejas fuerzan $A_0+B_0\le9r$, o bien $D_0\le46$ y $j(U)\le1$. Si $m\ge3$ solo habría que considerar $m\le6$, pues $j(U)\le7$. Así $D_0\le60$ y $j(U)\le3$. Todo ello se comprueba en `Shore.start`.

De $2m_i-\Delta D_i\ge4$ en LXVI se deduce
$$
 \begin{aligned}
 2M_i-j(U)+4(s-i)&<D_i &&(0\le i\le s),\\
 2M_i+j(A_i,B_i)&<j(U) &&(1\le i\le s).
 \end{aligned}\tag{6}
$$
La segunda desigualdad se debe a que de lo contrario el sufijo a partir de $i$ incumpliría el mismo reparto. En particular $4s<D_0+7$ y $8s<27r+2$. Además, todos los $D_i$ son estrictamente positivos. La igualdad inicial es imposible por $j(U)\le0$ si $D_0=0$. En la primera llegada a cero la primera desigualdad de (6) permitiría usar el paso anterior como cruce y acortar el prefijo. Véanse `Shore.strict` y `Shore.boundsOn`.

Por la elección secundaria, cada $q_i$ es el menor centro que permite unir los dos cortes de su paso. De lo contrario se rebajaría la suma de centros y también (4), manteniendo el fallo. La prueba de `Shore.each` no presupone monotonía en $q$. El intervalo de búsqueda si se quisiera aplicar esta regla tiene el límite superior explícito de `Shore.minimalQ`.

## 5. Estructura entre dos centros altos

Para $0\le i<s-1$ supongamos $q_i,q_{i+1}\ge14$. En el camino normal
$$
 \begin{gathered}
 A_{i+1}<A_i,\qquad B_{i+1}\le B_{i+2},\qquad
 A_{i+1}+B_{i+1}\le A_i+B_i,\\
 w_i\le7,\qquad
 B_{i+1}>1\ \Longrightarrow\
 p_{i+1}\le\begin{cases}14&q_{i+1}=14,\\13&q_{i+1}\ge15.\end{cases}
 \end{gathered}\tag{7}
$$
Para $B_{i+1}$ se usa en (5) que $p=q$ es factible. Para $A_{i+1}$, como $B_{i+1}\le A_i+q_i-1$ y $H_{q_i}\ge11$, es factible $w=q_i-1$ en el segundo test de (1). Por la desigualdad estricta $A_{i+1}>B_{i+1}$ se tiene $A_{i+1}\le A_i-1$. En particular $B_{i+1}\le A_i$. Intercambiar $A_i,B_{i+1}$ en el primer test de (1) facilita el test con el mismo exceso $p_i$. Por (5), $w_i\le p_i$, lo que prueba la cota para la suma.

La elección $w=7$ es factible por $B_{i+1}\le7r$, $B_{i+1}\le A_i$ y
$$
 (q_i-7)(B_{i+1}+6)\le7(H_{q_i}+A_i).
$$
Si $q_{i+1}\ge15$, es factible $p=13$ ya que
$$
 (q_{i+1}-13)(27r+15)\le26(H_{q_{i+1}}+B_{i+2}).
$$
El argumento usa $2A_{i+1}\le27r-9$. En ambos casos se aplica (5). En el segundo hay que mantener $B_{i+1}>1$. Para $q_{i+1}=14$ la igualdad $B_{i+2}=B_{i+1}>1$ exigiría $A_{i+1}>13(r-5+B_{i+2})$.

Hay además curvatura en una dirección en cada transición
$$
 \begin{aligned}
 q_i\le q_{i+1}&\ \Longrightarrow\
 B_{i+1}-B_i\le B_{i+2}-B_{i+1},\\
 q_i\ge q_{i+1}&\ \Longrightarrow\
 A_{i+1}-A_{i+2}\le A_i-A_{i+1}.
 \end{aligned}\tag{8}
$$
Para la primera, sea $\delta=B_{i+1}-B_i$. Si $\delta\le0$ basta (7). En otro caso $F_{q_i}(A_i,B_{i+1};q_i-\delta)$ sigue siendo cierto al sustituir $q_i$ por $q_{i+1}$ también en el argumento del exceso, disminuir $A_i$ hasta $A_{i+1}$ y aumentar $B_{i+1}$ hasta $B_{i+2}$. El coeficiente del techo sigue siendo $\delta$, el denominador no disminuye y $H_q$ crece. Por (5), $B_{i+1}\le B_{i+2}-\delta$. El segundo argumento se obtiene invirtiendo los papeles, con la cota $A_{i+1}>B_{i+1}$ para no activar la barrera diagonal. Véanse `Shore.curve` y `Shore.convex`. En particular cuando los centros son constantes $p_i$ no aumenta y $w_i$ no disminuye.

## 6. Alcance y reproducción

La reducción de LXVI y el resultado de esta nota incluyen todas las mezclas, también las que pasan por centros de 7 a 13. En esos centros el mínimo se toma con las dos posiciones adyacentes fijadas. Las conclusiones (7) y (8) tienen las hipótesis de índice y centro indicadas. Falta probar la imposibilidad de un prefijo normal que incumpla el reparto, o tratar las alternativas que dicho criterio no pueda resolver. Esta nota no establece la fórmula analítica completa.

El paquete incluye 15 módulos nuevos y 106 dependencias. Hay 75 consultas de axiomas. En tres no aparece ninguno y en las demás solo aparecen `propext`, `Classical.choice` y `Quot.sound`. El ejemplo numérico de la sección 3 se revisa con Python en dos órdenes de actualización. Los teoremas son independientes de Python.

Desde la carpeta extraída con Lean 4.37.1 y Python 3 con aserciones activas, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce74.sh
```
