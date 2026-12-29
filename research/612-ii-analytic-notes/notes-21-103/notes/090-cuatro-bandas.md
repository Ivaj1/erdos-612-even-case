# Erdős 612(ii) · Transporte por cuatro bandas y dos reservas

**Ivaj · Nota XC.** Asistencia de IA en investigación, exploración, programación, formalización y exposición. Se utilizan la equivalencia de Ivaj y los resultados de LXXI, LXXIV, LXXVIII, LXXXIII, LXXXIV y LXXXIX. La prueba no utiliza el inventario de certificados de la clasificación ni las evaluaciones externas de LXXXIV y LXXXVIII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 90`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 90 --export nota-90` y entre en `nota-90`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $t=9$, $r\ge16$, $(X,Y)$ un corte superior con $2X\le15r$, $W(X,Y)=X+G_r(Y)$ con la función de LXXXIII y $h=b/2$ el presupuesto simple. En esta nota todas las anchuras y presupuestos están sin normalizar.

**Teorema.** Desde $W\ge14r$ todo descenso, incluida su parte de pérdida del último cruce, consume a lo sumo
$$
 \boxed{H_*=\frac{313r}{1045}<\frac{3r}{10}.} \tag{1}
$$
La cota anterior era $6r/19$. Más generalmente basta para financiar cualquier continuación
$$
 h\ge H_*,\qquad W+\tfrac72 h\ge14r+\tfrac72 H_* . \tag{2}
$$
La prueba da además una condición más precisa en función de las dos anchuras, la fórmula (8). Está formalizada para mezclas arbitrarias y contempla tanto las devoluciones como los cortes interiores de una ventana. No se afirma que la constante (1) sea óptima ni que todas las llegadas tengan el presupuesto requerido.

## 2. Modelo y fracciones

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

Sea $a_j=[9-j]_+$. En todo punto de la fracción, con coordenadas de nuevo llamadas $X,Y$, se cumplen
$$
 \begin{aligned}
 eX&\le pEr,\qquad eY\le wEr,\\
 ((q-9)\beta+e a_p)X-(q-9)pY&\le p(q-9+a_p)Er,\\
 ((q-9)\alpha+e a_w)Y-(q-9)wX&\le w(q-9+a_w)Er. \tag{3}
 \end{aligned}
$$
Para la segunda línea se suman la primera pareja multiplicada por $q-9$ y la cota $ex\le pF$ multiplicada por $a_p$. En la tercera se invierte la ventana desde el extremo entero de salida. Se usan los signos al pasar a un punto del rectángulo. Son las desigualdades de `Dune.contained`.

## 3. La primera reserva

Escribimos $D=X-Y$ y
$$
 V=\min\left(X+\frac{17Y-r}{4},\ X+4Y,\ X+\frac{11Y}{3}+\frac r2\right).
$$
Mientras $W\ge14r,\ 2X\le15r$, se cumple
$$
 576(V-W)=\max\{-1620r,528Y-2412r,960Y-3420r,1248Y-4572r\}. \tag{4}
$$
En efecto $W\le X+4Y+45r/16$ fuerza $Y\ge59r/64$, así que no intervienen los tres primeros tramos de $G_r$. Basta comparar las otras rectas. En particular $V\ge179r/16$ y $V$ no disminuye en desplazamientos gratuitos.

En una fracción cargada cuyo origen cumple $W\ge14r$, la ventana entera satisface
$$
 16x+44z\ge149r,\quad16x+64z\ge179r,\quad x+z>5r. \tag{5}
$$
Se usan $X\le x,\ Y\le z$ y los planos de pendientes $11/4,4,2$. El último plano da $X+2Y\ge121r/16$ y $X\ge Y$ implica la desigualdad estricta de (5). Esto permite trabajar con las fracciones aunque no se sepa si el origen de la ventana entera cumple el mismo umbral de $W$.

Por $e(x+z)\le(p+w)F$ se tiene $5e<(p+w)E$. Al separar $q=14,15,16,17,18$ y $q\ge19$ resulta $s\ge10v$. De hecho $p+w\ge6$ en todos los casos, pues $e\ge E$ y $5e<(p+w)E$. Si $s<19v$ solo quedan
$$
 (q=14,\ p+w=12)\quad\text{o}\quad (15\le q\le19,\ p+w=25-q). \tag{6}
$$
Asimismo
$$
 4\beta-\alpha\ge11v,\qquad 2z>3r\ \Longrightarrow\ 11\beta-3\alpha\ge33v . \tag{7}
$$
Damos los detalles de la eliminación. En el caso $s\ge19v$ basta eliminar $q=15,p\ge10$ y $q=16,p\ge9$ por las cotas sobre $x+4z$ y tratar $q=15,p=9$ con $2z\le3r$. En el caso (6) se excluyen respectivamente $p\ge9,7,7,7$ para $q=14,15,16,17$ aplicando
$$
 e(ax+cz)\le(ap+cw)F
$$
a $x+4z$, $4x+11z$, $4x+11z$ y $x+4z$, con $ap+cw\le21,61,50,11$. Después basta sustituir en (7). Usando el plano activo de $V$ en la salida de la fracción se deduce $V'\ge V+11v\tau$. En el plano de pendiente $11/3$ solo se necesita la segunda desigualdad si $Y'>3r/2$, ya que en el empate puede usarse la pendiente cuatro.

Por último, $D\le21r/4$ al comenzar una fracción cargada. En efecto (5) permite repetir la separación de LXXXIX y obtener $x\le6r$ o $4(x-L)\le21r$. Para $q=18,p\ge7$ se excluye el caso por $10(x+4z)\le11F$. En la primera alternativa se usa $16(X+4Y)\ge179r$ y en la segunda $D\le x-L$. Véanse `SillPrice`, `SillWidth` y `SillGauge`.

## 4. La segunda reserva y las bandas

Consideremos la función continua
$$
 J(D)=
 \begin{cases}
 418D & 6D\le r,\\
 220D+33r & r\le6D,\quad 2D\le r,\\
 380D-47r & r\le2D,\quad 10D\le9r,\\
 220D+97r & 9r\le10D .
 \end{cases}
$$
Es creciente y $J(21r/4)=1252r$. Sea $h$ el presupuesto restante. Transportaremos las condiciones
$$
 \boxed{W\ge14r,\quad V+11h\ge289r/20,\quad
          \min(J(D),1252r)\le4180h.} \tag{8}
$$
Los desplazamientos gratuitos las conservan por (4). Las dos primeras se conservan en las fracciones cargadas por (7) y LXXXIV. Para la tercera sabemos $J(D)\le4180h$ al entrar en una fracción, por la cota de $D$ de la sección 3.

Cortamos en $r/6,r/2,9r/10$. Si una de las fronteras es $d$ y se atraviesa desde $D$, el parámetro de la primera parte es $(D-d)/s$. Ambas partes siguen dentro del rectángulo de la misma ventana. Por eso (3) y (5) siguen siendo utilizables. Las pendientes de $J/4180$ son sucesivamente $1/10,1/19,1/11,1/19$. En una parte contenida en una sola banda, si la pendiente es $1/n$ y $s\ge nv$, la disminución de $J/4180$ paga la parte. Se ha tratado así la primera banda y todas las ventanas con $s\ge19v$.

Para las restantes, pongamos $T=90X+176Y$ en la **salida** de esa parte. Si fallara $J(D)\le4180h$ allí, con $h$ ya reducido, tendríamos por (8) para $V$, con $V\le X+11Y/3+r/2$,
$$
 T>790r\quad\text{en la segunda banda},\qquad
 T>780r\quad\text{en la tercera o la cuarta}. \tag{9}
$$
En efecto en la tercera $380D-47r\le220D+97r$. Al sustituir los dos límites de $J$, las cotas estrictas obtenidas antes de simplificar son $790.2r$ y $780.6r$.

Veamos por qué (9) es imposible cuando $s<nv$. Para las ventanas de (6), las cotas $eX\le pEr$ y $eY\le wEr$ implican
$$
 X\le3r\quad\text{o}\quad T\le780r\quad\text{o}\quad
 (p,q,w)\in\{(5,16,4),(4,17,4)\}. \tag{10}
$$
Para $q$ de 14 a 19 la primera desigualdad sirve si $p$ no supera respectivamente $6,5,4,3,3,3$. La segunda sirve desde $p=7,6,6,5,4,4$, respectivamente, ya que $90p+176w$ disminuye al aumentar $p$ manteniendo $p+w$. Los únicos huecos son las dos ternas de (10).

Si $X\le3r$ y $D\ge r/6$, entonces $T=266X-176D<780r$. Para las dos ternas excepcionales la pendiente de la tercera banda basta porque $s\ge11v$. En las otras dos bandas se usan (3) y $T=266Y+90D$.
* Para $(5,16,4)$ se tiene $119Y-28X\le240r$ y $105X-35Y\le275r$. Si $D\le r/2$, entonces $Y\le254r/91$, de donde $T<790r$. Si $D\ge9r/10$, se tiene $70Y\le275r-105D$ y $T<780r$ al sustituir, pues el coeficiente resultante de $D$ es negativo.
* Para $(4,17,4)$ se tiene $149X-32Y\le364r$. Para $D\ge r/6$ la sustitución $117Y\le364r-149D$ da $T<790r$. Para $D\ge9r/10$ da $T<780r$.

Por tanto se conserva (8). En particular, el coste alto de la tercera banda no se cobra en la segunda. Los lemas `Sill.lowOrSum`, `limits`, `speedAt`, `sliceStep`, `transport` y `journey` comprueban esas implicaciones, incluidos los empates y el paso por varias fronteras. No se restringe el número de pasos.

## 5. Conclusión y empalme

Al final $J(D)\ge0$ y el presupuesto restante sigue siendo no negativo. Para arrancar con $W\ge14r$ y $h=H_*$ basta observar que
$$
 4180H_*=1252r,\qquad
 179r/16+11H_*\ge289r/20 .
$$
Esto prueba (1). Supongamos ahora (2). Si un recorrido consumiera más de $h$, podríamos cortarlo tras consumir $h-H_*$. Allí $W\ge14r$ por el incremento de $W$ y $2X\le15r$ por la monotonía de $X$. Quedaría un recorrido que consume más de $H_*$, imposible. El corte en tiempo racional está justificado por `Dune.atTime`.

Tomando el recorrido de todas las etapas y añadiendo la parte del cruce cuando es negativa, el tiempo es exactamente la pérdida que se debe cubrir. Si el cruce no es negativo basta el recorrido de etapas. Se demuestra así la financiación bajo (2) o (8), mediante `Sill.upper`, `extended`, `enough` y `paid`. En el código $W$ se mide en unidades multiplicadas por 576 y `V12` vale $12V$. El tiempo se mide en unidades simples, y el presupuesto entero $b$ en unidades dobles.

## 6. Ejemplo fuera de la región alta

Para $r=1000k$, $k\ge100$, tomemos el punto $(13132k-12,736k-1)$ y la llegada
$$
 (14,13,1)^{310k-1}\ (11,15,1)^{23k}\ (12,14,1)^{85k}\
 (10,16,1)^{23k}\ (10,15,2)^{31k}\ (11,14,2)^{78k}.
$$
Los extremos de los tramos, en unidades de $k$, son
$$
 (9412,426),\ (9090,518),\ (7985,688),\
 (7640,826),\ (7237,981),\ (6301,1215).
$$
En la última marca es posible la ventana negativa $(9,15,2)$. Los contactos enteros se verifican por el índice de cada tramo como en LXXXIX. El saldo es $310k-1$ y es máximo. El precio inicial es siete por `Rung.price`, luego $b=620k-9$. En el extremo,
$$
 W=27947k/2<14r,\qquad
 W+\tfrac74 b=\tfrac{30117}{2}k-\tfrac{63}{4}.
$$
Se cumple (2). Esta familia no satisface las condiciones de LXXXV, LXXXVIII o LXXXIX. También se comprueba que fallan `Quay.tested` y `Sound.shielded`. El ejemplo es una llegada del modelo auxiliar de ventanas. No se exige que cierre un periodo de la palabra original. Las comprobaciones simbólicas se encuentran en `SillArrival` y `SillTest`.

## 7. Alcance y reproducción

Para $r\ge26$ un déficit cíclico exigiría una llegada con una ventana negativa posible y una continuación no financiada que incumple (2), (8) y los criterios de LXXXV y LXXXIX. Para $r\ge300$ se pueden retener todas las restricciones de la conclusión de LXXXIX a la vez. Son `Sill.remained` y `Sill.residual`. Los lemas de transporte se demuestran desde $r=16$. Su aplicación a los ciclos en esos dos enunciados empieza en los umbrales indicados.

Queda pendiente excluir las llegadas restantes. En particular la familia de LXXXVII con $W/r=2401/200$ y $b<0.74r$ no cumple ninguna de las dos condiciones. No se ha eliminado la necesidad de una prueba adicional para esa región, para los rangos inferiores ni para los otros multiplicadores.

Extraer en una carpeta vacía con Lean 4.37.1 y Python 3 con las aserciones habilitadas. Ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls97.py
sh reproduce97.sh
~~~

El guion permite compilar los 413 módulos. Para esta auditoría se recompilaron en una carpeta temporal los 13 módulos nuevos con las 400 dependencias previamente compiladas y sus fuentes verificadas por huellas contra LXXXIX. Las 48 consultas de axiomas, 43 nuevas y cinco de enlace, usan solo `propext`, `Classical.choice` y `Quot.sound`. Los controles independientes incluyen los ejemplos $k=100,103$. La elección de parámetros usó exploración numérica. Las pruebas matemáticas y de Lean no requieren Python.
