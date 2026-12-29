# Erdős 612(ii) · Saturación de los recorridos y pérdida al proyectar

**Ivaj · Nota LXXXVII.** Investigación, experimentación, programación, formalización y exposición con asistencia de IA. La localización del ejemplo usó optimización numérica. La demostración del lema de saturación es simbólica. Los datos del ejemplo se verifican con enteros y racionales.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 87`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 87 --export nota-87` y entre en `nota-87`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué se demuestra

Se puede calcular el máximo tiempo de un descenso cuando se acotan sus dos velocidades por separado mediante franjas rectangulares. Una vez fijadas las franjas, cualquier recorrido tiene un representante de igual duración en el que **todas las franjas anteriores a los extremos agotan su capacidad**. Así se reduce el problema relajado a recorridos determinados por un solo número inicial. El argumento vale para cualquier cantidad de franjas, cambios de dirección y saltos gratuitos.

La segunda conclusión es un límite del método para $t=9$. Para cada entero $n\ge100$ hay una llegada verificable en $r=2000n$ cuyo presupuesto normalizado es inferior a $37/100$. Al separar las dos proyecciones de los contactos, incluso con las desigualdades estrictas sin error en las coordenadas normalizadas, se admite un recorrido de duración
$$
 \frac{3704753}{10000000}>\frac{37}{100}.
$$
El ejemplo subsiste al refinar arbitrariamente las franjas. Por tanto, para este presupuesto no basta mejorar la precisión de las proyecciones independientes de LXXXIV. Se pierde información al elegir los dos costes en ventanas distintas. El ejemplo se refiere al modelo auxiliar. No demuestra un fallo de la cota de diámetro ni de la clasificación.

## 2. Contexto matemático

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


Recordemos la definición de $G_r(L)=\min_i(\rho_i L+c_i r)$. Se muestran las pendientes, las ordenadas y los puntos de cambio, en orden creciente de $L/r$,
$$
\begin{aligned}
 \rho&=(17/2,13/2,5,17/4,4,11/4,2,3/2),\\
 c&=(0,1,2,41/16,45/16,75/16,103/16,135/16),\\
 l&=(0,1/2,2/3,3/4,1,3/2,7/3,4).
\end{aligned}
$$

Para el transporte usamos las coordenadas móviles $X,Y$ de una marca divididas por $r$ y ponemos
$$
 d=X-Y,\qquad u=X+G_1(Y).
$$
A partir de aquí $d$ denota la diferencia normalizada y $u$ la segunda coordenada del transporte. Por LXXXIII y LXXXIV una etapa que pierde $k>0$ puede representarse por la fracción $k/v$ de su primera ventana seguida de un movimiento gratuito. El movimiento gratuito disminuye $d$ en sentido débil y aumenta $u$ en sentido débil. Si $k=0$ solo se usa el movimiento gratuito. El cruce negativo contribuye con su fracción hasta la diagonal. El tiempo es la pérdida cargada dividida por $r$, de modo que el presupuesto correspondiente es $b/(2r)$.

En una pieza de la pendiente $i$, empezando en $i=0$, las velocidades de un movimiento cargado son
$$
 -\dot d=a=\frac{2q-p-w}{v},\qquad \dot u=b_i=\frac{\rho_i(q-p)-(q-w)}{v}. \tag{1}
$$
Aquí $b_i$ es una velocidad y $b$ sin índice siempre es el presupuesto doble. Los saltos gratuitos ayudan a ambos sentidos. Para su aplicación a las palabras siguen siendo necesarios los límites de las notas anteriores, en particular $2x\le15r$ al inicio del descenso. Las coordenadas de la llegada de la sección 5 los satisfacen.

## 3. Lema de saturación

Sean
$$
 d_0<\cdots<d_N,\qquad u_0<\cdots<u_M
$$
cortes racionales de dos ejes. Una casilla $(i,j)$ viene dada por los intervalos consecutivos de índices $i,j$ empezando en cero. Sus capacidades compartidas son $v_i=d_{i+1}-d_i$, $w_j=u_{j+1}-u_j$. Supongamos que en ella se imponen los límites inferiores positivos $a_{ij}$ y $b_{ji}$ de $-\dot d$ y $\dot u$, respectivamente. Se requiere
$$
 a_{ij}\le a_{il}\quad(j<l),\qquad b_{ji}\le b_{jk}\quad(i<k). \tag{2}
$$
Esta es la monotonía de las proyecciones. Al estimar la primera velocidad con $u$ acotado inferiormente se permite cualquier posición con segunda coordenada superior o igual a esa cota. Para la segunda velocidad se procede de modo análogo con $d$.

Escribamos $z_{ij}\ge0$ para el tiempo en cada casilla. Cortando los segmentos por las franjas se obtiene
$$
 \sum_j a_{ij}z_{ij}\le v_i,\qquad
 \sum_i b_{ji}z_{ij}\le w_j,\qquad
 z_{ij}z_{kl}=0\quad(i<k,\ j<l). \tag{3}
$$
En efecto, $d$ baja y $u$ sube. El último requisito expresa que las casillas con tiempo positivo están ordenadas. Al atravesar un vértice no hace falta asignar tiempo al punto. En un salto gratuito se omiten los intervalos saltados. Si se trabaja en racionales, los puntos de corte de un segmento afín con las rectas de la división son racionales. `Strait.Walk` empieza después de la división en piezas. `Strait.matrix` verifica (3), con el control de la capacidad aún utilizable incluso cuando se empieza dentro de una franja. La división geométrica previa se argumenta aquí.

**Teorema.** De toda matriz racional que cumple (3) se obtiene otra, también racional y de la misma suma, que cumple (3) y
$$
 \begin{aligned}
 \sum_l a_{il}z_{il}&=v_i &&\text{si existe }z_{kj}>0\text{ con }k>i,\\
 \sum_l b_{jl}z_{lj}&=w_j &&\text{si existe }z_{ik}>0\text{ con }k>j .
 \end{aligned} \tag{4}
$$
Las filas de índice inferior a la mayor fila ocupada y las columnas de índice inferior a la mayor columna ocupada quedan saturadas.

**Prueba.** Fijemos la suma y minimicemos $\sum_{ij}(i+j)z_{ij}$. El mínimo existe porque las condiciones de soporte son una unión finita de poliedros cerrados racionales, acotados en las coordenadas utilizadas. Damos un detalle sobre la racionalidad. En un poliedro con función afín acotada superiormente, si un punto puede mejorarse, se prolonga la recta hacia un punto mejor hasta encontrar la primera de las restricciones que se volverían negativas. Al menos una debe existir por la cota superior. El parámetro es el mínimo de cocientes racionales. En esa cara se sustituye una desigualdad por una igualdad y se repite por inducción sobre el número de desigualdades. Basta tomar el mejor de los máximos de las caras no vacías. Si el primer punto no puede mejorarse ya se tiene el máximo. Las disyunciones se resuelven tomando el mejor de los máximos existentes. En Lean se maximiza el negativo de la función anterior bajo cota cero, mediante `Strait.bestFlat`, `Strait.optimum` y `Strait.select`.

Si la fila $i$ tiene holgura y hay una fila posterior ocupada, elijamos la mayor columna $j$ con algún $z_{kj}>0$, $k>i$. Se traslada desde $(k,j)$ hasta $(i,j)$ el tiempo
$$
 \delta=\min\left(z_{kj},\frac{v_i-\sum_l a_{il}z_{il}}{a_{ij}}\right)>0 .
$$
No se excede la capacidad de $i$, la de $k$ se libera parcialmente y la de $j$ queda respetada por (2). Una incompatibilidad con la casilla de llegada tendría que venir de una casilla ocupada con ambos índices menores, lo cual ya era incompatible con $(k,j)$, o con ambos índices mayores, contra la elección de $j$. El coste que se minimiza disminuye en $(k-i)\delta$. Esto es imposible. Transponiendo se obtiene la otra igualdad. Quedan demostrados `Strait.saturate` y, desde un recorrido, `Strait.walkShot`.

## 4. Una sola variable de entrada

Para el problema relajado de (2)–(3) la regla siguiente es exacta. La deducción geométrica desde (4) se da en papel.

Si el tiempo es positivo, sean $I,J$ los mayores índices de fila y columna ocupados. Comenzamos en
$$
 d_* = d_I+\sum_j a_{Ij}z_{Ij},\qquad u=u_0.
$$
Seguimos la velocidad constante $(-a_{ij},b_{ji})$ hasta la siguiente frontera, es decir, durante
$$
 \min\left(\frac{d-d_i}{a_{ij}},\frac{u_{j+1}-u}{b_{ji}}\right).
$$
En caso de empate se cambian ambos índices. Se continúa hasta $d=d_0$. Solo se consideran las entradas que no sobrepasan antes el extremo $u_M$.

En efecto, al ordenar el soporte de la matriz saturada y consumir las cantidades $z_{ij}$ en ese orden, cada fila acaba exactamente en su frontera inferior, incluida la primera por la elección de $d_*$. Cada columna salvo la última acaba en su frontera superior por (4). Las filas y columnas intermedias no pueden estar vacías porque tienen capacidad estrictamente positiva. Por tanto no se cambia de casilla antes de llegar a una frontera y la duración de cada pieza es la del mínimo anterior. La recíproca resulta sumando el tiempo en cada casilla. Se puede llegar al comienzo desde $(d_N,u_0)$ por un salto gratuito en este modelo. No se afirma que esos saltos sean realizables por una palabra entera.

La duración máxima puede buscarse entre trayectorias que tocan un vértice de la división. Con una sucesión fija de casillas, los tiempos y las posiciones son funciones afines de $d_*$. Las desigualdades que escogen las fronteras y comprueban $u\le u_M$ recortan un intervalo cerrado si se permiten piezas nulas. Sus extremos corresponden al comienzo sobre una división, al empate de las dos salidas o a la llegada final al ángulo $(d_0,u_M)$. El tiempo total alcanza su máximo en un extremo. La trayectoria por un vértice se obtiene siguiendo la regla hacia delante y hacia atrás. La positividad determina el cuadrante en ambos sentidos. Por ello el número de candidatos es a lo sumo $(N+1)(M+1)$, además del tiempo cero. No hace falta recorrer todas las sucesiones de casillas.

## 5. Una llegada con cuatro tramos

Sea $r=2000n$ con $n\ge100$ entero. Partimos de $(26321n-12,1358n-1)$ y recorremos en orden
$$
 (14,13,1)^{664n-1}\ (11,15,1)^{46n}\
 (14,13,1)^{76n}\ (12,14,1)^{210n}.
$$
Los extremos sucesivos son
$$
 (18353n,694n),\quad (17709n,878n),\quad (16797n,802n),\quad(14067n,1222n).
$$
Los saldos individuales de los cuatro tramos, en el orden utilizado, son $1,0,1,0$. Por tanto la suma final $H=740n-1$ es su máximo. En el extremo se puede aplicar $(10,15,1)$, con $m=-1$. Los cuatro tramos y la ventana posterior cumplen los contactos enteros del modelo de llegada. `Strait.arrival` usa `Crest.prepend` y verifica los contactos para cada índice de cada tramo. Para las ternas de centro 13 toma los enteros $\lceil x/14\rceil,\lceil y/13\rceil,L-1$. Para las demás usa `Tide.useFit`. Se omiten los contactos exteriores como en `Lake.Below`.

Al inicio $2A+B=27r-25$. Por la reserva de LXXVIII, `Strait.internal` y `Reef.tagBound` dan $0\le j\le7$. De ahí
$$
 1480n-9\le b=2H-j\le1480n-2,\qquad
 \frac{b}{2r}<\frac{37}{100},\qquad
 (d,u)=\left(\frac{2569}{400},\frac{2401}{200}\right).
$$
Se incumplen los criterios `Quay.tested`, `Sound.shielded` y `Crest.ready`. Tampoco se llega a $5b\ge4r$ de LXXXIV. Estas comprobaciones son `Strait.gap` y `Strait.amount`.

## 6. Obstrucción a las dos proyecciones independientes

En coordenadas normalizadas, para una dirección $C=(p,q,w,i)$ tomamos $14\le q\le24$, $p,w\ge1$, $v=27-p-q-w>0$, $E=2q-27$. Usamos un subconjunto abierto de los contactos de LXXXIV,
$$
 0<Y<X,\quad l_i<Y<l_{i+1},\quad
 qX<p(E+X+Y),\qquad qY<w(E+X+Y). \tag{5}
$$
También se imponen $X+Y<14$, $2X+Y<27$ y la caja $d\le2569/400,\ u\ge2401/200$. La última banda puede truncarse en $Y=100/12$, que basta de sobra. Las desigualdades estrictas de (5) implican las de (3) de LXXXIV por eliminación y combinación positiva. De hecho, las dos cotas $eX<pE$, $eY<wE$ se obtienen eliminando una variable entre las parejas, con $e=q-p-w$. No se utiliza la ampliación por error de contacto de LXXXIV.

Las posiciones de (5) se transforman en $(d,u)=(X-Y,X+\rho_iY+c_i)$. Aceptemos un movimiento lineal con velocidades $(-a_C,b_{C'})$ si en todo punto se satisfacen conjuntamente las siguientes **dos condiciones separadas**.

* Existe una posición de $C$ con esa misma diferencia $d$ y segunda coordenada como mínimo $u$.
* Existe una posición de $C'$ con esa misma segunda coordenada $u$ y diferencia como mínimo $d$.

Las velocidades se toman de (1). Permitimos, además, saltos gratuitos en que $d$ no crece y $u$ no disminuye. Cualquier estimación inferior de las dos velocidades que sea válida en las posiciones de (5) y monótona como en (2) es válida también en estos movimientos. En la primera proyección se aplica la monotonía con respecto a la segunda coordenada y en la segunda se procede al revés. Si un testigo está en una frontera de la división, se puede usar un límite desde dentro de la banda correspondiente, por la apertura de los contactos. Los segmentos de duración positiva solo cruzan cada frontera en un instante.

**Ejemplo.** `StraitRay.lean` contiene una lista de 19 segmentos. El primero empieza después de un salto gratuito a
$$
 (d,u)=(6.004976,12.005020)
$$
y utiliza $C=(8,17,1,3)$, $C'=(10,15,1,2)$. Las velocidades son $(-25,11)$ y la duración es $0.0248975$. Se llega a $(5.3825385,12.2788925)$. Los decimales son racionales exactos. La lista completa termina con $d>0$ y duración
$$
 T=\frac{3704753}{10000000}=\frac{37}{100}+\frac{4753}{10000000}.
$$
Para comprobar cada segmento basta dar en cada extremo dos valores de $Y$. Para el primero se pone $X=d+Y$ y se comprueba $X+\rho_iY+c_i\ge u$. Para el segundo se pone $X=u-\rho_{i'}Y-c_{i'}$ y se comprueba $X-Y\ge d$. En ambos se comprueba (5). Interpolando los dos testigos de cada proyección por separado, las restricciones se mantienen en el segmento porque son lineales con la pieza fijada. En particular el control no se limita a valores de velocidades en los extremos.

El resultado `Strait.obstruction` comprueba con enteros los 19 segmentos, sus desplazamientos, el orden, la suma de tiempos y los 76 testigos de extremo. `Strait.costTrace` y `Strait.blocked` prueban la imposibilidad de un precio racional no negativo que acepte esos cargos de proyección y los saltos y que quepa en el presupuesto de la llegada. En el código se usan unidades de $10^{-9}$ para $d,u,X,Y$ y de $10^{-7}$ para el tiempo. La afirmación para una división arbitraria por (2) sigue en papel cortando estos segmentos y aplicando (3) y (4). Las direcciones racionales de la lista son testigos contra la relajación, no una lista de certificados de la clasificación.

En particular, ningún refinamiento de las franjas manteniendo solo (2)–(3) y las velocidades separadas que admiten (5) permite excluir esta llegada. Esta conclusión depende del presupuesto de LXXVIII y del modelo que permite los saltos indicados. No descarta una reserva de entrada más fuerte, una desigualdad de velocidad conjunta, una condición que siga la terna entera o una geometría de saltos más restrictiva.

## 7. Reproducción y alcance

En una carpeta nueva con los archivos del paquete, Lean 4.37.1 en el PATH y Python 3 con las aserciones habilitadas, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls94.py
sh reproduce94.sh
~~~

El guion de reproducción compila los 345 módulos locales. En la revisión se han recompilado los doce módulos nuevos en una carpeta temporal con las 333 dependencias ya compiladas y verificadas por huellas contra la revisión de LXXXV. LXXXV a su vez reutilizó las dependencias de la compilación limpia de LXXXIV. Las 54 consultas nuevas de axiomas solo emplean `propext`, `Classical.choice` y `Quot.sound`. La prueba Lean no llama a Python. `controls94.py` reconstruye los testigos de (5) tomando un punto interior de cada intervalo y reproduce los datos enteros completos de los segmentos. La optimización exploratoria no interviene en la comprobación.

La prueba formal de saturación comienza con un recorrido ya cortado por las franjas. La descripción geométrica de las trayectorias por los vértices, la interpolación y la comparación con cualquier partición se argumentan en papel. No se afirma que la matriz saturada ni los 19 tramos sean recorridos de una palabra válida. Queda abierta la compensación de todas las llegadas con las velocidades conjuntas y sigue pendiente la demostración puramente analítica de la clasificación completa.
