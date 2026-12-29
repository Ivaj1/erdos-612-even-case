# Erdős 612(ii) · Transporte por la desviación máxima

**Ivaj · Nota XCI.** Asistencia de IA en investigación, exploración, programación, formalización y exposición. Se utilizan la equivalencia de Ivaj y los resultados de LXXI, LXXIV, LXXVIII, LXXXIII, LXXXIV y XC. El argumento nuevo combina un lema analítico de concatenación con una comprobación racional externa en una variable. La conclusión numérica es híbrida.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 91`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 91 --export nota-91` y entre en `nota-91`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $t=9$, $r\ge200$ y $W=X+G_r(Y)$ con la función de ocho pendientes de LXXXIII. Desde un corte superior con $2X\le15r$ y $W\ge12r$, cualquier descenso, incluida la parte negativa del cruce que corresponde a este lado, consume a lo sumo
$$
 \boxed{H_*=\frac{24r}{65}.} \tag{1}
$$
Más generalmente, con $h=b/2$ el presupuesto en unidades simples, basta
$$
 65h\ge24r,\qquad 65(W+\tfrac72 h)\ge864r . \tag{2}
$$
El método conserva las dos coordenadas hasta elegir el punto donde el recorrido se separa más de un perfil dado. Este punto es común a toda la concatenación. Se cargan a la izquierda las variaciones de altura y a la derecha los tiempos. La separación se cobra una sola vez. La demostración del principio de transporte es analítica y está en Lean. La elección concreta de precios para (1) se justifica en papel y mediante dos cálculos racionales externos. Queda abierta la financiación de las llegadas que escapan a los criterios suficientes.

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

Ponemos $E=2q-27$, $s=\alpha+\beta$, $D=x-L$, $v=-m$. Las parejas de una ventana dan
$$
 (q-p)x\le p(Er+9-p+L),\qquad (q-w)z\le w(Er+9-q+x).
$$
Para $m\le0$ se tiene $q\ge14$, $\alpha,\beta\ge2$ y $x\le p(r-1)$ por el contacto entero. Para $m<0$ se añaden
$$
 14\le q\le24,\qquad e=q-p-w=E+v,\quad F=Er+9-q,\qquad
 ex\le pF,\quad ez\le wF,\quad 2x\le15r.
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

Usamos la representación de LXXXIV probada en `Dune.journey`, `Dune.path` y `Dune.lastMove`. Una etapa de pérdida neta $k>0$ se representa mediante una fracción $k/v$ de su primera ventana seguida de un desplazamiento gratuito. Si $k=0$ basta un desplazamiento gratuito. Para el cruce solo se necesita una fracción de ventana si su saldo es negativo. Los desplazamientos gratuitos de $(X,Y)$ a $(X',Y')$ cumplen $Y\le Y'\le X'\le X$ y $W'\ge W$. Una fracción cargada de parámetro $\tau\ge0$ cumple
$$
 X-X'=\alpha\tau,\qquad Y'-Y=\beta\tau,\qquad
 Y'\le X',\quad (X,Y),(X',Y')\in[R,x]\times[L,z].
$$
El tiempo consumido es $v\tau$. El crecimiento de $W$ es al menos $7/2$ por unidad de tiempo. La afirmación que probamos vale para cualquier concatenación finita de estos movimientos, la relación `Dune.Walk`. Todos los puntos de corte empleados son racionales.

## 3. Principio de transporte

Sean $F$ una función del estado y $A_z,B_z$ dos familias de funciones del estado para $z\ge0$. Escribimos $H$ para el presupuesto. Suponemos
$$
 \begin{aligned}
 F(u)\le z &\Longrightarrow F(u)\le A_z(u),\qquad B_z(u)\ge0,\\
 B_0(u)&\le H,\\
 F(u)=z &\Longrightarrow A_z(u)+B_z(u)\le H+z.
 \end{aligned}
$$
Para cada enlace $u\to u'$ de tiempo $t$ con $F(u),F(u')\le z$ exigimos
$$
 t+F(u')-F(u)\le A_z(u')-A_z(u),\qquad t\le B_z(u)-B_z(u'). \tag{3}
$$
Entonces el tiempo de cualquier cadena finita es a lo sumo $H$. En efecto, tomamos $z$ igual al máximo de cero y las desviaciones de todos los vértices. Si es cero, basta sumar la segunda desigualdad. Si es positivo, elegimos un vértice $u_*$ de desviación máxima. Por la primera desigualdad el prefijo consume a lo sumo $A_z(u_*)-z$, y por la segunda el sufijo consume a lo sumo $B_z(u_*)$. Esto basta incluso si el máximo se alcanza varias veces o en un extremo. En Lean se conserva al concatenar la validez de (3) para cualquier umbral mayor junto con esta estimación para el umbral alcanzado. Véanse `Wisp.basic`, `join`, `peak` y `transport`.

## 4. Aplicación a los movimientos normalizados

En las secciones 4 a 6 dividimos anchuras y tiempos por $r$. Escribimos $d=X-Y$, $y=Y$, $D=15/2$, $U=12$, $K=11/4$, $H=24/65$. En particular $0\le d\le D$ y $W=d+y+G_1(y)\ge U$. En una fracción cargada, los extremos satisfacen
$$
 \begin{aligned}
 eX&\le pE,\qquad eY\le wE,\\
 (q-p)X&\le p(E+Y+[9-p]_+/200),\\
 (q-w)Y&\le w(E+X+[9-w]_+/200). \tag{4}
 \end{aligned}
$$
Se usan las dos cotas con $F=Er+9-q$ de la sección 2 y la primera pareja, tanto directamente como tras invertir la ventana desde la salida. Los signos permiten sustituir cualquier punto del rectángulo. El término con denominador 200 cubre la corrección entera pues $r\ge200$. En lo sucesivo $F$ denota la desviación, independiente de la notación de la sección 2.

Definimos $P(D)=9/19$ con pendiente $-k$ en cada tramo de la siguiente lista, en sentido de $d$ decreciente.

| Inicio | Fin | $k$ | Altura final |
|---|---|---|---|
| $15/2$ | $29/4$ | $2/19$ | $1/2$ |
| $29/4$ | $13/2$ | $2/15$ | $3/5$ |
| $13/2$ | $25/8$ | $5/16$ | $1059/640$ |
| $25/8$ | $0$ | $7/16$ | $967/320$ |

Sea $F(d,y)=(P(d)-y)/K$, $a=Kz$. A cada $d$ asociamos las siguientes opciones, que dependen de $a$. Las cantidades en cada par son la velocidad del tiempo y la del crecimiento de la altura menos $K$ veces el tiempo, por unidad de disminución de $d$.

* Para $p,w\ge1,\ 14\le q\le24,\ p+q+w\le26$ enteros se admite
$$
 (M,m)=\left(\frac{v}{s},\frac{\beta-Kv}{s}\right)
$$
si existe $y\ge\max(0,P(d)-a)$ con $d+y+G_1(y)\ge U$ que satisface (4) con $X=d+y,\ Y=y$. Se omite la cota superior para $X$ al proyectar. Por convexidad de $P$ y concavidad de $G_1$, todo el segmento cargado con extremos admisibles para (3) cumple las condiciones. La velocidad ajustada de tiempo más desviación es $(k-m)/K$.

* Para cada tramo $i$ de $G_1$ se admite $(0,1/(1+\rho_i))$ con el mismo requisito sobre $y$ y $W$, sustituyendo (4) por $y\le l_{i+1}$. Para el último tramo se omite esa cota. Se ha relajado el límite inferior del tramo. Siempre hay al menos una opción.

Llamemos $M_a(d)$ al máximo de las primeras velocidades y $f_a(d)$ al máximo de $(k-m)/K$. Ponemos
$$
 A_z(d,y)=\int_d^D f_a(t)\,dt,\qquad B_z(d,y)=\int_0^d M_a(t)\,dt. \tag{5}
$$
Son sumas finitas de longitudes por precios racionales para argumentos racionales. La integración prueba (3) para una fracción cargada. Los empates en las fronteras no afectan a las integrales.

## 5. Desplazamientos gratuitos y entrada

Dado un enlace gratuito desde $d_0$ hasta $d_1\le d_0$, sea $W_1$ el valor a la salida. Consideremos en $[d_1,D]$ la curva dada por
$$
 d+\bar y(d)+G_1(\bar y(d))=W_1 .
$$
Hay solución única y es positiva, pues $W_1\ge12>D$. En particular $\bar y(d_0)\ge y_0$ ya que $W_1\ge W_0$. También $\bar y(D)\ge9/19$. Afirmamos que si $F(d_1,y_1)\le z$ entonces $\bar y(d)\ge P(d)-a$ en todo el intervalo.

Para verlo extendemos $G_1$ a argumentos negativos con su primera recta. La función
$$
 d\longmapsto\max\{12,d+P(d)-a+G_1(P(d)-a)\}
$$
es no creciente. Para $d\ge13/2$ vale 12 por definición de los dos primeros tramos de $P$. Entre $25/8$ y $13/2$, $P(d)-a\le1059/640<7/3$ y la pendiente activa de $G_1$ es al menos $11/4$. Luego $1-(1+\rho_i)k\le0$. Para $d\le25/8$ basta $\rho_i\ge3/2$. Esto prueba la afirmación.

La curva tiene en cada tramo velocidad de altura $1/(1+\rho_i)$, incluida entre las opciones gratuitas. Por tanto su aumento de desviación al pasar de $d_0$ a $d_1$ queda cubierto por la variación de $A_z$. El aumento real es a lo sumo este valor, porque la altura inicial real es menor o igual y la final coincide. El tiempo es cero y $B_z$ es creciente en $d$. Queda probado (3). Prolongando la curva hasta $D$, donde la desviación es no positiva, se deduce igualmente $F(d_1,y_1)\le A_z(d_1,y_1)$. Esta prolongación se utiliza solo para la estimación, sin exigir que sea una ventana.

## 6. Comparación escalar externa

Resta verificar, para todo $a\ge0$,
$$
 \mathcal E(a)=\max_{0\le d\le D}\left(\int_d^D f_a(t)\,dt+\int_0^d M_a(t)\,dt\right)-a/K\le H. \tag{6}
$$
Esto cubre el requisito en el máximo y, con $d=D,a=0$, la condición para $B_0$. La no negatividad de $B_z$ es inmediata.

Se describe el cálculo de `controls98.py`, que usa solo fracciones exactas de Python. En el código la variable de desplazamiento llamada `z` representa $a$, no $a/K$. Al eliminar $y$ sin la cota $P-a$, se obtiene un intervalo $[L,R]$ de $d$ y una lista de techos $y\le fd+g$. En cada opción gratuita de techo $l$ basta $d\ge U-l-G_1(l)$ y $y\le l$. Al reponer la cota en una pieza $P(d)=y_0+k(d_0-d)$ se añade para cada techo
$$
 (f+k)d\ge y_0+kd_0-g-a.
$$
Los techos tienen $f\le-1$ o $f\ge0$, así que no hay divisiones por cero. Los extremos del intervalo admisible son máximos y mínimos de familias de funciones afines de $a$. Entre los extremos ordenados en $d$ las velocidades son constantes, por lo que la maximización en (6) puede hacerse en los propios extremos.

Para $0\le a\le3/5$ se obtuvieron 62 opciones con intervalos de longitud positiva antes de introducir el desplazamiento, incluidos los movimientos gratuitos. Se hicieron dos controles.

1. Se separan las partes de recta que son extremos activos de un intervalo no vacío. Se añaden los extremos de sus dominios y los cruces de dos partes. Entre dos valores consecutivos el orden es fijo y cada valor candidato en (6) es afín, así que su máximo es convexo. Las integrales son continuas al coincidir o desaparecer extremos porque los intervalos que aparecen o desaparecen tienen longitud que tiende a cero. Bastan los dos extremos de cada tramo. Con 243 segmentos y 192 desplazamientos se obtiene el máximo en $a=193/896$, $d=9891/5720$,
$$
 \frac{77644684879756212206296493}{210320591087927713493100000}
 <\frac{24}{65}.
$$
2. Se vuelven a proyectar las inecuaciones, esta vez con $P-a$ desde el inicio. Se acumulan los costes en el orden inverso. La cantidad $\mathcal E(a)+a/K$ es no decreciente porque las opciones solo aumentan. A partir de $a=3/5$ cada cálculo cubre hasta $a+K(\mathcal E(a)-H)$ hacia la izquierda. Se redondea esta abscisa hacia arriba a múltiplos de $1/10000$. Se llega a $-11/5000$ tras 124 intervalos. En cada punto consultado se comprobó también la igualdad exacta de las dos implementaciones.

Para $a\ge3/5$ basta el valor sin la restricción de altura, obtenido con $a=4$ porque $P(0)<4$, restando $3/(5K)$. La cota resultante es $810212818601972603/2350036409474208000<H$.

## 7. Aplicación y ejemplo

Los dos precios satisfacen así el principio de la sección 3, que aplicado al camino normalizado prueba (1). Para (2), si el tiempo superara $h$ se podría cortar tras $h-24r/65$ unidades simples de tiempo, por `Dune.atTime`. Allí $W\ge12r$ porque crece al menos $7/2$ por unidad y $X$ no aumenta. El resto contradiría (1). Se incluyen la familia de LXXXVII y la de `Port.corner`.

Un ejemplo nuevo se obtiene para $r=4000k$, $k\ge100$. Desde $(52649k-12,2702k-1)$ tomamos la llegada
$$
 (14,13,1)^{1323k-1}\ (11,15,1)^{96k}\
 (14,13,1)^{155k}\ (12,14,1)^{375k}.
$$
Los cuatro extremos, en unidades de $k$, son $(36773,1379)$, $(35429,1763)$, $(33569,1608)$, $(28694,2358)$. En el último es posible la ventana negativa $(10,15,1)$. El precio inicial es siete, el saldo máximo $1478k-1$ y $b=2956k-9$. Se obtiene $W=48021k$ y se cumple (2). Fallan las condiciones `Stair.zone` de LXXXVIII y `Sill.test` de XC. `Wisp.arrival`, `price7` y `arrivalBudget` verifican los contactos enteros y estas comparaciones para todo $k$ indicado. Es una llegada auxiliar, sin afirmar que cierre una palabra cíclica.

## 8. Alcance y reproducción

`Wisp.ticket` es la existencia de funciones racionales que satisfagan el principio de transporte en el modelo normalizado. La construcción de las secciones 4 a 6 resuelve esa obligación en papel con cálculo externo. No se ha formalizado en Lean la construcción integral ni la comparación (6). El principio abstracto, el paso de las ventanas a los enlaces y la aplicación **condicional** hasta (1), (2) y el filtro de llegadas sí se han comprobado en Lean. Desde $r\ge200$ un déficit cíclico exigiría una llegada fuera de (2) y de las zonas de LXXXV, LXXXIX y XC. Desde $r\ge300$ se pueden retener las restricciones adicionales de XC. Véanse `Wisp.remained` y `Wisp.residual`. No se ha descartado que existan otras llegadas con presupuesto insuficiente. La prueba analítica completa de la clasificación sigue abierta.

Extraer en una carpeta vacía con Lean 4.37.1 y Python 3 con las aserciones habilitadas. Ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls98.py
sh reproduce98.sh
~~~

El guion permite compilar los 420 módulos. Para la auditoría se recompilaron en una carpeta temporal los siete módulos nuevos con las 413 dependencias previamente compiladas y sus fuentes verificadas por huellas contra XC. Las 29 consultas de axiomas, 24 nuevas y cinco de enlace, usan solo `propext`, `Classical.choice` y `Quot.sound`. La elección del perfil y de $K$ utilizó exploración numérica. Las verificaciones externas no consultan ningún inventario de resultados por rango.
