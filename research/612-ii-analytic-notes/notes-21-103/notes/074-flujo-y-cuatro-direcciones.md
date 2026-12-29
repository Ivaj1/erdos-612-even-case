# Erdős 612(ii) · Flujo ordenado y fórmula exacta en la franja de cuatro direcciones

**Ivaj · Nota LXXIV.** Asistencia de IA en investigación, experimentación, programación, verificación y exposición. Se utilizan las reducciones de LXI–LXIX y LXXI–LXXIII. No se usa el inventario de certificados v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 74`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 74 --export nota-74` y entre en `nota-74`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y límites

Para $t=9$ y $r\ge16$ se transforma un descenso de LXXI, incluidas todas las devoluciones, en un camino poligonal ordenado con pérdida exactamente igual. El cruce final se corta en la diagonal y se reparte sin holgura entre los dos sentidos del recorrido. Para $r\ge26$ se prueba hasta el nivel de la palabra que basta una cota sobre este transporte desde los máximos alcanzables. Se prueba además una regla de composición por franjas con precios que pueden depender de ambos extremos de cada tramo.

En la franja $x\ge6\rho$, $y\le\rho$ del modelo racional, con $\rho=r+2$, hay solo cuatro direcciones de pérdida. La sección 5 da una **fórmula exacta de transporte entre extremos** bajo una condición explícita de entrada, válida en particular para toda la familia de LXXIII. Se permiten cualquier número y orden de intercambios entre las direcciones. En esa familia la pérdida máxima hasta la esquina $(6\rho,\rho)$ es
$$
 \boxed{\min\left(\frac{1833663r-23024434}{27417600},
                  \frac{566463r-491314}{9400320}\right)}. \tag{1}
$$
La segunda expresión pasa a ser la menor desde el entero 119. Este cambio ocurre en el modelo auxiliar. No demuestra un cambio de signo en la clasificación del problema.

**Queda abierta la prueba analítica completa.** En particular, (1) no paga por sí sola el camino hasta la diagonal. Las secciones 7 a 9 exhiben una trayectoria del modelo que cobra demasiado cuando $r=30$ y prueban un criterio entero con el que sí se pagan todas las continuaciones de esa entrada. Sigue pendiente cubrir todas las entradas.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


## 2. El modelo normalizado

Una marca entera $(x,L)$ tiene coordenadas positivas, $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$, las marcas $(x,L),(R,z)$ están relacionadas por
$$
 x-R=q-w,\qquad z-L=q-p,\qquad x+y+z=27r-9+q.
$$
Se usan $qx+py\le2rpq$ y $qz+wy\le2rqw$, el contacto en $y$ y los dos contactos laterales con el centro. Es el modelo auxiliar `Bank.Window`. Un camino superior tiene primera coordenada al menos igual a la segunda en todas sus marcas. El saldo de cada paso es $m=p+q+w-27$.

Las variables racionales de la trayectoria serán $(X,Y)=(x-3,L-3)$ y la escala será $\rho=r+2$. Se admiten coordenadas negativas. Cada tramo acaba en $(U,V)$ con $U\ge V$. Se permiten dos operaciones, concatenables sin límite.

* **Movimiento de pérdida cero.** $0\le X-U\le 10(V-Y)$.
* **Movimiento de pérdida positiva o nula.** Sean $p,w\ge1$, $q\ge14$ enteros, $v=27-p-q-w\ge1$, $E=2q-27$, $\alpha=q-w$, $\beta=q-p$. Para un tiempo racional $\tau\ge0$ se requiere
$$
 X-U=\alpha\tau,\qquad V-Y=\beta\tau,\qquad
 \beta X\le p(E\rho+Y),\qquad \alpha V\le w(E\rho+U). \tag{2}
$$
La pérdida es $v\tau$. La trayectoria se denota por `Sea.Flow`. Siempre $U\le X$, $V\ge Y$ y dos veces la pérdida no excede $(X-Y)-(U-V)$. Los contactos de (2) se imponen en los extremos más restrictivos. Por eso se puede partir un movimiento en cualquier punto. El modelo es homogéneo si se multiplican las coordenadas, la escala, los tiempos y la pérdida por una misma constante racional positiva.

### 2.1. Por qué el desplazamiento es tres

La pareja izquierda implica $(q-p)x\le p((2q-27)r+9-p+L)$. Para obtener la desigualdad izquierda de (2) con $(X,Y)=(x-3,L-3)$ basta
$$
 3(q-p)-p(12-p-2E)
  =(p-6)(p-7)+(q-14)(4p+3)\ge0 .
$$
Se usa que $p$ es entero. La pareja reflejada da la otra desigualdad al extremo $(R-3,z-3)$. Esta forma de absorber las correcciones discretas permite utilizar un único sistema de desigualdades para todos los rangos.

La escala $r+2$ es óptima si se mantiene la misma traslación en las dos coordenadas y se exige (2) para cada ventana negativa superior. Con $r=53$, la ventana $(1,56,1372,8,43)$ y $(p,q,w)=(7,14,1)$ es admisible. Cualquier traslación común $a$ y escala $r+b$ obligan a $56-a\le53+b+1-a$, luego $b\ge2$. Véase `Sea.sharp`.

### 2.2. Una etapa con devoluciones

Una etapa de LXXI sigue una ventana de saldo $-v\le0$ con un camino cuyo saldo $u$ está entre cero y $v$ y cuyas sumas parciales no exceden $u$. Sean $k=v-u$, $a$ el descenso total de la primera coordenada y $b$ el aumento total de la segunda. LXXI y `Sea.residual` dan
$$
 a\ge0,\quad 10b\ge a,\quad va\ge k\alpha,\quad vb\ge k\beta,\quad
 v(10b-a)\ge k(10\beta-\alpha). \tag{3}
$$
La última desigualdad se obtiene de `Lake.priceLimit`. Con su coeficiente $c$ se tiene $10b-a\ge10\beta-\alpha-c(v-k)$ y $10\beta-\alpha\ge cv$. Al multiplicar por $v$, el resto es $(v-k)(10\beta-\alpha-cv)\ge0$.

Para $k=0$ basta un movimiento de pérdida cero. Para $k>0$ tomamos $\tau=k/v$ en el primer paso y completamos con el desplazamiento $(a-\tau\alpha,b-\tau\beta)$ en los sentidos indicados. Por (3) es un movimiento de pérdida cero. La primera parte no sale del semiplano superior, porque el punto intermedio está antes del extremo de la etapa en ambos órdenes. Los dos contactos se deducen del apartado anterior, ya que $\tau\le1$. Sumando se obtiene `Sea.allStages`. Los cambios de signo y de centro durante las devoluciones no añaden hipótesis.

## 3. Cruce y ensamblaje con la palabra

En un cruce pongamos $\delta=x-L\ge0$, $\epsilon=z-R\ge0$, $\delta+\epsilon>0$. Para $m<0$ usamos tiempos $\delta/(\delta+\epsilon)$ en el sentido directo y $\epsilon/(\delta+\epsilon)$ en el reflejado. Las dos partes acaban en la misma marca diagonal con las coordenadas intercambiadas. En efecto, $\alpha+\beta=\delta+\epsilon$. Definimos el cargo doble
$$
 B(\delta,\epsilon,m)=
 \begin{cases}
 -2m\delta/(\delta+\epsilon)&m<0,\\
 -m&m\ge0.
 \end{cases}
$$
Vale $B(\delta,\epsilon,m)+B(\epsilon,\delta,m)=-2m$, y $B(\delta,\epsilon,m)\le\delta$ por $-2m\le\delta+\epsilon$.

Sea $\mathcal L_\rho(X,Y;c)$ la afirmación de que toda trayectoria de $(X,Y)$ a cualquier punto diagonal tiene pérdida a lo sumo $c$. Siempre es posible completar una trayectoria a la diagonal sin aumentar su pérdida, elevando la segunda coordenada. Para $r\ge26$ basta probar la siguiente condición, formalizada en `Sea.boundary`.
$$
 \mathcal L_{r+2}(x-3,L-3;H-j(A,B)/2). \tag{4}
$$
Se exige (4) para toda llegada superior a $(x,L)$ desde una marca positiva $(A,B)$ cuyo saldo total $H$ es máximo entre sus sumas parciales, incluido cero, si hay una ventana negativa disponible en el extremo. Aquí $j$ es el precio entero de LXIV.

Para verlo, en un prefijo de saldo $M$ anterior al cruce se separa el descenso desde un máximo. Se incorporan a la llegada las primeras etapas de pérdida neta cero, como en `Basin.lastPeak`. Si quedan etapas o si el cruce es negativo, (4) se aplica. Con (3) y la fracción del cruce resulta $2M-j(A,B)\ge B(\delta,\epsilon,m)$. Si se agotan las etapas y $m\ge0$, la misma conclusión se sigue de `Lake.noRefund`, pues fallarla implicaría $\min(r-4,3r-78)<0$.

Cuando los dos prefijos se encuentran en el cruce, los dos cargos dobles absorben exactamente el cruce. Si solo se aplica en un sentido, la cota del cargo reflejado por $\epsilon$ se concatena con `Bank.coast` en el resto. El ensamblaje con tramos unilaterales, huecos y periodicidad se demuestra en `SeaBill` y `SeaComplete`. La combinación de `Sea.sufficient` y `Sea.criterion` prueba la implicación desde (4) hasta $\sum a_i\ge9rN$ para todas las palabras. **La hipótesis (4) falla en el rango 30, como se demuestra en la sección 7.**

## 4. Precios según la salida de una franja

En una franja $a\le U\le X\le b$, $i\le Y\le V\le j$, se puede elegir $\mu$ de cualquier signo y una función $G$ con
$$
 G(z)-G(y)\ge\max(0,-10\mu)(z-y) \qquad(i\le y\le z\le j).
$$
Para los tipos de (2), con $d'=q-p-w$, se pide además
$$
 (v-\mu\alpha)(z-y)\le\beta(G(z)-G(y)) \tag{5}
$$
solo si se cumplen simultáneamente
$$
 \beta a\le p(E\rho+y),\quad\alpha z\le w(E\rho+b),\quad
 d'a\le pE\rho,\quad d'z\le wE\rho .
$$
La última pareja se obtiene eliminando la otra coordenada en (2), usando que los dos contactos valen en todo el segmento. Por ejemplo en el inicio se tiene $\beta X\le p(E\rho+Y)$ y $\alpha Y\le w(E\rho+X)$. Al eliminar $Y$ se obtiene $qd'X\le pqE\rho$.

Así toda pérdida entre los extremos se acota por
$$
 \mu(X-U)+G(V)-G(Y).
$$
En cada movimiento con pérdida se usa (5) y $z-y=\beta\tau$. En los de pérdida cero se usa la primera cota. Se suma telescópicamente con un solo precio en la franja. Esto es `Sea.atFlow`.

Supóngase que $P(a,z)$ ya acota la continuación desde $(a,z)$ para $z\le a$. Para controlar desde $(X,Y)$, $X\ge a$, basta que para cada $Y\le z\le X$ haya una elección de $\mu,G$ para la franja $[a,X]\times[Y,z]$ con
$$
 \mu(X-\max(a,z))+G(z)-G(Y)+
 \begin{cases}P(a,z)&z\le a,\\0&z>a\end{cases}
 \le c . \tag{6}
$$
Si el punto diagonal final tiene abscisa a lo sumo $a$, se corta en $a$ y se toma como $z$ la ordenada del corte. Si la abscisa final supera $a$ se toma el mismo final. La partición exacta es `Sea.split` y la extensión es `Sea.addStrip`, `Sea.extend`. Se puede escoger el precio después de conocer la salida. Esto conserva la dependencia entre las dos coordenadas que se perdía en los precios separados de LXXIII.

## 5. Fórmula de cuatro direcciones

Sean $\rho>0$, inicio $(X,Y)$ y fin $(U,V)$ con $U\ge6\rho$, $V\le\rho$. Los movimientos de pérdida positiva tienen $X'>6\rho$ en su propio inicio, pues desciende la primera coordenada. Por tanto
$$
 6(q-p-w)<p(2q-27), \qquad 6(q-p)<p(2q-26).
$$
Aquí la primera se sigue de la eliminación de la sección 4 y la segunda del contacto izquierdo y la cota superior de la segunda coordenada. La primera implica $q<19$, pues si $q\ge19$ entonces $p\le6$ y $q-p-w>2q-27$. Para $14\le q\le18$ sustituyendo en las dos desigualdades se obtiene
$$
 \boxed{15\le q\le18,\qquad w=1,\quad p=25-q,\quad v=1.} \tag{7}
$$
En particular, las velocidades $(\alpha,\beta)$ son $(14,5),(15,7),(16,9),(17,11)$. Esta deducción se formaliza en `Sea.directions`.

### 5.1. Necesidad para cualquier orden

Defínanse $R_j(X,Y)=X+(2j-27)\rho-(j-1)Y$, $15\le j\le18$. Para un movimiento de centro $q$ en (7), al final $R_q\ge0$. También $R_j\ge0$ para todo $j\ge q$, pues los incrementos en $j$ son $2\rho-Y'\ge\rho$ en la franja. Cada $R_j$ solo decrece durante la trayectoria.

Sean $a,b,c,d$ los tiempos totales de los cuatro centros, respectivamente. Hasta el último uso de un centro $q\le j$ se pueden cobrar sus consumos de $R_j$ contra $[R_j(X,Y)]_+$. Las interrupciones y los movimientos de pérdida cero también reducen $R_j$ o lo dejan igual. De aquí
$$
\begin{aligned}
 84a&\le[R_{15}]_+,\\
 89a+120b&\le[R_{16}]_+,\\
 94a+127b+160c&\le[R_{17}]_+,\\
 99a+134b+169c+204d&\le[R_{18}]_+ .
\end{aligned} \tag{8}
$$
Las cuatro desigualdades son simultáneas. `Sea.fits` guarda además la cota por el descenso efectivo de $R_j$, lo que permite concatenar dos trayectorias sin volver a disponer del consumo anterior. Véanse `Sea.merge` y `Sea.count`.

Bajo la condición de entrada
$$
 6\rho\le X\le6\rho+2Y,\qquad 14Y\le X+3\rho,\qquad
 2883647(5X+14Y)\le121863591\rho \tag{9}
$$
los $R_j$ iniciales son no negativos. Defínanse los cuatro tiempos acumulados
$$
\begin{aligned}
 84T_1 &=R_{15},\\
 120T_2&=R_{16}+31T_1,\\
 160T_3&=R_{17}+33(T_1+T_2),\\
 204T_4&=R_{18}+35(T_1+T_2+T_3).
\end{aligned} \tag{10}
$$
Por (8), $a\le T_1$, $a+b\le T_2$, $a+b+c\le T_3$, $K=a+b+c+d\le T_4$. Escribimos
$$
 M(K)=\sum_{j=1}^3\min(K,T_j),\qquad A=X-U,\qquad B=10(V-Y)-A .
$$
Las cuatro velocidades contribuyen a $A$ con tasas $14,15,16,17$ y a $B$ con tasas $36,55,74,93$. Los movimientos de pérdida cero contribuyen cantidades no negativas. Puesto que $3a+2b+c\le M(K)$, es necesario
$$
 \boxed{0\le K\le T_4,\qquad 17K-M(K)\le A,\qquad
 93K-19M(K)\le B.} \tag{11}
$$

### 5.2. Suficiencia y máximo exacto

Para cada $K$ que cumple (11), se usan en orden los centros $15,16,17,18$ hasta los tiempos acumulados $\min(K,T_1),\min(K,T_2),\min(K,T_3),K$. En cada movimiento se agota como máximo el contacto derecho. Para el izquierdo, en los tres puntos de cambio sin truncar basta
$$
\begin{aligned}
 7(X-14T_1)&\le9(5\rho+Y+5T_1),\\
 9(X-15T_2+T_1)&\le8(7\rho+Y+7T_2-2T_1),\\
 11(X-16T_3+T_1+T_2)&\le7(9\rho+Y+9T_3-2T_1-2T_2).
\end{aligned}
$$
El del primer movimiento ya está en (9). Al sustituir (10), las tres condiciones sobre $5X+14Y$ tienen cotas superiores $4209\rho/89$, $653463\rho/14351$ y $121863591\rho/2883647$. Se ha usado la menor en (9). La misma sustitución da $0\le T_1\le T_2\le T_3\le T_4$. En particular, solo es necesario el contacto izquierdo de los movimientos que realmente se toman.

Al terminar esta sucesión se han consumido exactamente $17K-M(K)$ y $93K-19M(K)$ en las dos coordenadas de presupuesto. Los dos residuos de (11) permiten llegar a $(U,V)$ con un movimiento de pérdida cero. Este es el teorema `Sea.explicitFormula`.

Como $M(K)$ es el mínimo de $3K,2K+T_1,K+T_1+T_2,T_1+T_2+T_3$, para $A,B\ge0$ la pérdida máxima se expresa sin resolver ninguna optimización sobre caminos. Con $S_j=\sum_{i=1}^j T_i$ y $S_0=0$ es
$$
 \boxed{K_{\max}=\min\left(T_4,\ \min_{0\le j\le3}\frac{A+S_j}{14+j},\
          \min_{0\le j\le3}\frac{B+19S_j}{36+19j}\right).} \tag{12}
$$
Si $A$ o $B$ es negativo, los extremos son incompatibles. `Sea.affine` prueba la equivalencia con las nueve desigualdades superiores y $K\ge0$. Por ejemplo para $\rho=1$, $(X,Y)=(7,1/2)$ se obtiene
$$
 (T_1,T_2,T_3,T_4)=
 (1/28,157/3360,9767/179200,188821/3133440).
$$

## 6. La entrada de LXXIII y lo que resta tras la franja

La familia entera de LXXIII tiene $r=2k\ge80$, marca inicial $(26k-9,2k-1)$ y máximo $(14k+1,k+4)$ a altura $H=k-1$. En el modelo de esta nota el inicio del descenso es
$$
 \rho=r+2,\qquad X=7r-2,\qquad Y=r/2+1.
$$
Estos valores cumplen (9) incluso para $r$ racional desde 80. Sustituyendo en (10) se obtiene
$$
 (T_1,T_2,T_3,T_4)=
 \left(\frac{3r-10}{84},\frac{471r-898}{10080},
 \frac{29301r-36518}{537600},\frac{566463r-491314}{9400320}\right).
$$
Para el extremo $(6\rho,\rho)$, $A=r-14$ y $B=4r+24$. Entre las ocho cotas de los mínimos interiores de (12), la menor para $r\ge80$ es $(A+S_3)/17$. Es la primera expresión de (1). La cota restante $T_4$ es menor o igual exactamente si $2177751r\ge259097218$. El punto de igualdad está entre 118 y 119. Esto se prueba en `Sea.exactGate`, `Sea.switch` y `Sea.age`.

Para cada $z\le\rho$ tal que $B(z)=10(z-Y)-(r-14)\ge0$, llámese $K_z$ al valor de (12) para el extremo $(6\rho,z)$. Dado un presupuesto $c\ge0$, las dos obligaciones siguientes son suficientes para $\mathcal L_\rho(X,Y;c)$.
$$
\begin{aligned}
 &\mathcal L_\rho(6\rho,z;c-K_z)
        &&\text{para todos esos }z,\\
 &\mathcal L_\rho(6\rho,\rho;c-(55r-722)/728). &&
\end{aligned} \tag{13}
$$
La primera obligación es también necesaria. Se puede concatenar la trayectoria óptima con cualquier continuación desde el extremo. En Lean se cuantifica sobre todos los $K$ admisibles de (11), incluido $K_z$.

Para justificar la segunda, si la primera coordenada supera $6\rho$ pero se libera la restricción de la segunda coordenada, aún se tiene $v=1$ y $\alpha\ge13$. La única posibilidad con $\alpha=13$ es $(9,15,2)$, para la que $X'\le27\rho/4$ por el rectángulo de la sección 4. En el recorrido desde $X$ hasta $6\rho$, cortando en $27\rho/4$, la pérdida es por tanto a lo sumo
$$
 \frac{X-27\rho/4}{14}+\frac{27\rho/4-6\rho}{13}=\frac{55r-722}{728}.
$$
Esta misma cota basta para quien termine en la diagonal antes de llegar al corte. Si al atravesar $6\rho$ se llega a $z>\rho$, es posible anteponer a la continuación un movimiento de pérdida cero de $(6\rho,\rho)$ a $(6\rho,z)$. Esto prueba la suficiencia de (13). Véanse `Sea.outerTwo`, `Sea.lowNecessary` y `Sea.endpoints`.

En la familia entera basta tomar $c=r/2-9/2$ porque $j\le7$. `Sea.familyCover` prueba esa implicación. **Las dos obligaciones de (13) no se dan aquí por probadas.** Además siguen pendientes otras entradas al descenso, el alcance de la relajación, el rango $16\le r<26$ para el ensamblaje nuevo y la prueba analítica de la clasificación en los restantes multiplicadores y rangos.

## 7. El fallo del transporte relajado en 30

En el rango 30 la condición (4) es **falsa**, incluso con una llegada entera verificada en el modelo de ventanas. Desde $(374,27)$ usamos, en orden,
$$
 (15,12,1)^2,\quad (14,13,1)^7,\quad (11,15,1),\quad (12,14,1),\quad
 (12,14,2)^2,\quad (10,15,2),\quad (11,14,2)^2.
$$
Los exponentes indican repeticiones. Se llega a $(180,35)$ con máximo $H=11$, precio inicial $j=7$ y la ventana disponible $(35,180,594,43,166)$ con $(p,q,w)=(8,16,2)$. Los contactos enteros y las alturas están comprobados en `Sea.reached30` y `Sea.tag30`.

En la escala $\rho=32$, desde $(177,32)$ se puede pasar gratis a $(129,184/5)$. Se toman entonces $(6,17,2),(6,16,3),(5,16,4)$ durante tiempos $3/5,8/5,8/5$, respectivamente. Los puntos sucesivos son
$$
 (120,217/5),\quad (496/5,297/5),\quad (80,77).
$$
Se completa gratis hasta $(80,80)$. Se cumplen las desigualdades (2) y la pérdida es $38/5>11-7/2$. Esto refuta (4) y la hipótesis `Sea.allEntries 30` mediante `Sea.openGap` y `Sea.fails30`. Esta trayectoria no se presenta como descenso de una palabra. A continuación se prueba que **todo descenso verdadero desde ese máximo, con su parte del cruce, cuesta como máximo $15/2$**.

## 8. Una segunda desigualdad para las devoluciones

Se vuelve a las anchuras enteras originales. Si $r\le L\le x$ y $2x\le15r$ al inicio de una etapa, se tiene, con la notación de (3),
$$
 \boxed{4b-a\ge6k,\qquad v(4b-a)\ge k(4\beta-\alpha).} \tag{14}
$$
La segunda mejora el factor 10 en el movimiento que se añade tras la fracción de una ventana. En el movimiento inicial de la sección 7 se exigiría $48\le4\cdot24/5$, imposible. La exclusión de esa trayectoria por sí sola no pagaría las otras trayectorias.

Damos los detalles de la propagación. Para una ventana superior con $z\ge r$ y $2x\le15r$ se cumple
$$
 8(z-L)-2(x-R)+c(x)m\ge0,\quad
 c(x)=\begin{cases}
 12&7x\le15r,\\
 15&7x>15r,\quad2x\le13r,\\
 22&2x>13r.
 \end{cases}
$$
Para $m<0$, sea $e=q-p-w=2q-27+v$. Se usan
$$
 ex\le p((2q-27)r+9-q),\qquad ez\le w((2q-27)r+9-q).
 \tag{15}
$$
Así $e<w(2q-27)$ y, si $a'x>b'r$ con $a'>0$, también $b'e<a'p(2q-27)$. Sustituyendo $14\le q\le24$ con estas restricciones se obtiene la afirmación para cada tramo de $c$. Para $m\ge0$, el contacto de la derecha exige $w\ge2$ o $q\ge19$, pues $z\ge r$ y $2x\le15r$. Se aplican las restricciones de LXXI cuando $q\le13$. Los detalles de las desigualdades, incluidas las separaciones enteras en $q$, se prueban en `SeaGain` y `SeaLoss`.

Para no presuponer $z\ge r$ en el interior de las devoluciones, sea $h$ la holgura hasta el techo de las sumas parciales en el punto actual. Al avanzar cambia a $h-m\ge0$. Del argumento de LXXI se conserva
$$
  2(x+h)\le15r,\qquad
  12(x+h+10r)\le12(x+10L)-\operatorname{pay}(r,x,h).
$$
En efecto, $x+h$ disminuye al menos dos y el miembro derecho de la segunda desigualdad es no decreciente. Como el coste reservado es no negativo, se tiene $L\ge r$, también en el punto siguiente. Se integra entonces $c$ desde $x$ hasta $x+h$, usando puntos de cambio enteros $\lfloor15r/7\rfloor,\lfloor13r/2\rfloor$. La cantidad
$$
 2x+8L-\int_x^{x+h}c(t)\,dt
$$
no disminuye. Para ello basta $R\le x+m$ y que $c$ sea no decreciente. La implementación conserva un factor 12 y usa diferencias de partes positivas. Al comienzo de las devoluciones se puede bajar el techo de $v$ a $u=v-k$, pues la reserva de LXXI crece con la holgura. Si $G=8\beta-2\alpha$, resulta
$$
 8b-2a\ge G-c(x)u,\qquad G\ge c(x)v.
$$
Se obtiene (14) usando $c(x)\ge12$ y multiplicando la primera desigualdad por $v$. Véanse `Sea.late`, `Sea.limit4` y `Sea.portion4`.

## 9. Compensación íntegra en una región

Sea $D=x-L$, $W=x+4L$. Imponemos al comienzo
$$
 r\le L\le x,\qquad 2x\le15r,\qquad
 2W>\max(21r,25r-130). \tag{16}
$$
Son condiciones que se conservan entre etapas por (3) y (14). En toda ventana negativa en esta región, con $s=2q-p-w$, se cumple
$$
  s\ge10v. \tag{17}
$$
Para probarlo, si $s<10v$, sustituyendo $v=27-p-q-w$ se obtiene $p+w\le11,9,8,7,5,4$ según $q=14,15,16,17,18,\ge19$, respectivamente. Por (15), con $\lambda=((2q-27)r+9-q)/(q-p-w)$,
$$
 W\le\min(5p\lambda,(p+4w)\lambda-4\beta,
                 5((p+w)\lambda-\beta)/2).
$$
Para 14, 15, 18 o más se usa la última cota. Para 16 y 17 se usa la primera si $p\le3$ y la segunda si $p\ge4$, separando $p=4$ en 16. En todos los casos se contradice (16). Por (3) el descenso de $D$ en cada etapa es al menos $10k$. En un cruce negativo el cargo simple es $vD/s\le D/10$. Por tanto la pérdida de **todo el descenso más la parte del cruce** está acotada por $D/10$ en (16).

Añadamos la condición persistente
$$
 2(3r-6+x)<13(L+6). \tag{18}
$$
Defínase
$$
 T(r)=\max\left(81r-245,\;
 13\left\lfloor\frac{6(5r-7)}7\right\rfloor+
 12\left(\left\lfloor\frac{3(5r-7)}7\right\rfloor-10\right)\right).
$$
Un presupuesto doble entero $b_0$ basta para el descenso y el cruce si
$$
 T(r)\le5W+40b_0,\qquad
 \begin{cases}
 2D\le19b_0,\quad \text{o bien}\\
 x>6r-12,\quad b_0\ge2,\quad 2D\le19b_0+6.
 \end{cases} \tag{19}
$$
Esto da un segundo criterio, que se puede utilizar independientemente del precio $D/10$.

**Prueba.** En cada etapa con pérdida neta positiva se examina solo su primera ventana. Si $s\ge19v$, también $4\beta-\alpha\ge16v$. En efecto (15) y $z\ge r$ dan $w\ge2$. La única excepción aritmética $(9,15,2)$ queda descartada por la pareja derecha y (18). Luego $D$ disminuye al menos $19k$ y $W$ aumenta al menos $16k$, por (3) y (14). Se conservan las dos cotas de (19) con $b_0$ reemplazado por $b_0-2k$. Si $x>6r-12$ al principio y $s\ge19v$, se tiene de hecho $s\ge22v$. En efecto para $q=15$ se tendría $p\le8$ y $x\le6r-12$, y si $v\ge2$ se requerirían $q\ge21$ y $p\le2$. Por ello la mejora de seis unidades en la segunda opción de (19) se usa solo al inicio. Una etapa con $k=0$ también permite retirarla, ya que el descenso de $D$ es al menos tres por LXXI.

En la primera ventana con $s<19v$ y pérdida neta positiva se usa la cota
$$
 5W+8D=13x+12L\le T(r). \tag{20}
$$
Se deduce de (15). Para $q=14,15,17,18$ las cotas sobre $13p+12w$ son $154,128,102,89$ y las de $q-p-w$ por abajo son $2,5,9,11$. Para $q\ge19$ bastan $p+w\le6$ y $p\le4$. Para $q=16$, se tiene $p+w\le9$. Si $p\le5$ se usa $13p+12w\le113$ y $q-p-w\ge7$. Si $p=7$, $w=2$, se contradice (16) por $7W\le15(5r-7)-252$. Si $p=6$ se mantienen los dos suelos de $T$.

Al llegar a (20), el presupuesto doble que queda cumple $2D\le10b_0$ por (19), lo que paga el resto **incluida la ventana que provoca el cambio**. Si antes de ese momento se alcanza el cruce, se aplica la misma disyunción a la fracción $D/s$ de la ventana negativa final. Los cruces no negativos tienen cargo no positivo. Esta inducción prueba `Sea.switchPay`. `Sea.assembly` verifica el ensamblaje con la palabra para $r\ge26$ condicionado a que todas las entradas estén cubiertas, permitiendo una prueba independiente para las que no cumplen los dos criterios.

En el ejemplo de 30, $D=145$, $W=320$, $T=2198$ y $b_0=15$. Se cumplen (16), (18) y la segunda opción de (19), pues $2198\le2200$ y $290\le291$. El resultado es `Sea.clears30`. Esta es una verificación para todas las continuaciones de esa entrada, no para todas las entradas del rango 30.

## 10. Reproducción

El paquete incluye 32 módulos nuevos en el espacio de nombres `E612.Sea` y 194 dependencias. Se ha comprobado en Lean 4.37.1 sin Mathlib. De 120 consultas de axiomas sobre los teoremas nuevos, dos no requieren ninguno y las otras 118 devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. Las pruebas no dependen de la exploración numérica ni de `controls81.py`, que comprueba ejemplos y construye los tiempos por saturación con aritmética racional de la biblioteca estándar de Python.

Extraer en una carpeta vacía con Lean 4.37.1 y Python 3 disponibles y ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce81.sh
```
