# Erdős 612(ii) · Intervalos disjuntos y pérdidas por niveles

**Ivaj · Nota CV.** Con asistencia de IA en la investigación, la programación, la formalización y la exposición.

> [Alcance y reproducción](../README.md) · [Auditoría](../AUDIT.md) · [Nota CIII](../../notes-21-103/notes/103-criterio-alternante.md). En `notes-104-105`, ejecute `python3 verify.py --replay`. Para los comandos individuales al final del texto, prepare primero `python3 verify.py --export 105 nota-105` y entre en `nota-105`.

## Qué se demuestra

La clasificación completa por una vía puramente analítica sigue abierta. Esta nota sustituye una de las condiciones de contacto por un problema exacto de intervalos que se puede plantear en una sola vuelta. También acota uniformemente la longitud de cada componente que produce pérdida al separar los cocientes por niveles. Las dos afirmaciones son independientes de los certificados de la clasificación.

**Teorema A.** Sean $r\ge3$, $1\le t\le r+2$. Se conservan las restricciones de cada pareja y se suspende el cobro simultáneo de ambos vecinos. En cada lugar donde el cobro conjunto fallaría se marcan intervalos de tres, cuatro o cinco posiciones según la regla de la sección 3. La cota eventual del problema equivale a la desigualdad
$$
 \boxed{rtN-\sum_i a_i\ \le\ \nu(a)}
 \tag{A}
$$
para toda palabra que cumpla las restricciones de pareja. Aquí $\nu(a)$ es el número máximo de intervalos marcados disjuntos que caben en una vuelta, con libertad para elegir el origen. Si falla (A), se construye una palabra deficitaria con **todos** los contactos, de periodo $N(N+1)$, sin exigir que sea el mínimo. Se da también un criterio exacto para incrementos de anchura en todos los rangos y multiplicadores.

**Teorema B.** Para todo $r\ge2,\ t\ge1$, en una palabra con los contactos completos, considérense las capas de razón $a_i/u_i-r$ superior o igual a un nivel positivo. Se conectan las que distan dos pasos consecutivos y se añaden las capas entre ellas y en ambos extremos. Una componente abierta con pérdida positiva $G$, definida en la sección 6, tiene $6m+3$ capas, y
$$
 \boxed{G+4m+3\le 3t.} \tag{B}
$$
Cada una de sus $m+1$ ternas alineadas pierde al menos $G+2m$ en la misma escala. En $t=9$ la longitud es como máximo 33 para cualquier rango. En $(16,9)$ y $(12,10)$ se mejora a 27. Se da una palabra con una componente de 27 capas y pérdida cuatro en $(5000,9)$. Una identidad de transporte conserva la contabilidad conjunta de todos los niveles, sin desechar los saldos exteriores.

**Límite de ambos resultados.** El teorema A no prueba (A) para los parámetros positivos. Las componentes del teorema B tampoco acotan los tramos de CIII, en los que puede haber muchos niveles solapados, ni la longitud de un periodo deficitario hipotético. Al final se explica el obstáculo restante y se incluyen controles en doce y en los seis rangos próximos de signo opuesto para $t=10$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Parejas y cobro conjunto

Con $d=t(3r-1)$ las anchuras enteras de una palabra de periodo $N>0$ satisfacen $1\le a_i\le2d$. Escribimos
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\qquad
 k_i=\left\lceil a_i/u_i\right\rceil\le 2r.
$$
Todos los índices de la palabra se prolongan periódicamente y los dos vecinos se cuentan con multiplicidad. Para el centro $i$ usamos
$$
 k=k_i,\quad C=2r-k,\quad h=u_i,\quad q=u_{i-1},\quad f=u_{i+1},
 \qquad Y=a_{i-1},\quad Z=a_i,\quad U=a_{i+1}.
$$
La holgura es $s=kh-Z$ y $l=h-s\ge1$. Los cobros son $[Y-Cq]_+$ y $[U-Cf]_+$, donde $[x]_+=\max(0,x)$. Se llama **palabra de parejas** cuando ambos cobros son por separado a lo sumo $s$ en cada centro y los dos conteos en cada pareja suman a lo sumo $2r+1$. Esta cota de conteos ya resulta de los dos controles individuales. Si se supera, el cobro de cada vecino excede el exceso de ese vecino. La holgura propia es menor que el exceso propio. Las dos comparaciones serían incompatibles.

La condición completa exige que la **suma** de ambos cobros sea a lo sumo $s$. En una palabra de parejas equivale a $E_i\le0$ para
$$
 E_i=Y+U-C(q+f)-s=d-(k-1)h-C(q+f). \tag{1}
$$
Si $E_i>0$, ambos cobros son positivos y los conteos en $Y,U$ valen $C+1$. En la desigualdad individual de cada uno el cobro desde $Z$ es $l$. Por tanto
$$
 Y-Cq+l\le q,\qquad U-Cf+l\le f.
$$
Se sigue $E_i\le s$, de modo que $h\ge E_i+1$, y además $q+f\ge h+E_i+1$. Insertando estas dos cotas en (1),
$$
 \boxed{(4r-k)(E_i+1)\le d+1.} \tag{2}
$$
En una capa baja, definida por $k\le r$, esto implica $E_i+2\le t$ siempre que $E_i>0$. En efecto $3r(E_i+1)\le3rt-t+1$ y $t=1$ no admite este fallo. En $r\ge3,\ t\le r+2$ vale $E_i\le2r-1$ en **todas** las capas, pues $2r(2r+1)>(r+2)(3r-1)+1$. En las bajas incluso $E_i\le C$.

## 2. Reparación simultánea exacta

Asignamos incrementos enteros no negativos a las anchuras, sin exceder $2d$. En las posiciones $i-2,\ldots,i+2$ se denotan por $p,x,y,z,w$. Los excesos de los tres centros interiores suben respectivamente en $p+x+y,\ x+y+z,\ y+z+w$. Los conteos no aumentan.

En cada pareja se conservan las dos condiciones individuales. Si el conteo del centro baja, la nueva suma de conteos es a lo sumo $2r$ y ambos cobros son cero. Si permanece, el cobro desde el vecino aumenta a lo sumo en el incremento de su anchura. El incremento de la holgura del centro es suficiente porque su exceso incorpora a la vez las variaciones propias y de sus dos vecinos.

Así el nuevo contacto completo en $i$ se cumple exactamente cuando
$$
 \begin{aligned}
 &Z+y\le(k-1)(h+x+y+z)\\
 &\quad\text{o bien}\\
 &E_i\le C(p+w)+(2r-1)(x+z)+(4r-k-1)y. \tag{3}
 \end{aligned}
$$
La primera alternativa es la bajada de conteo. Si el conteo se mantiene, la segunda es la expansión de (1). La prueba de (3) no exige que se modifique una sola posición. Cada incremento se paga una vez y puede servir en varias desigualdades.

Para cualesquiera parámetros, la ausencia de déficit es equivalente a que el coste total $\sum_i(a_i+\delta_i)$ sea al menos $rtN$ para cada palabra de parejas y cada vector de incrementos $\delta$ que cumpla (3) en todos los centros. La suficiencia usa incrementos cero en una palabra con los contactos completos. El otro sentido aplica (3) en todos los centros de la misma palabra. Son `Birch.exactRepair`, `iffPaid`, `realize` y `criterion`.

## 3. Qué intervalos hay que cubrir

Supongamos en adelante $r\ge3,\ 1\le t\le r+2$ en la prueba de A. Para $E_i>0$, por (2) basta un solo incremento en cualquiera de las tres posiciones interiores. Si no se toca ninguna, el conteo sigue fijo y (3) se reduce a $E_i\le C(p+w)$. Usamos la siguiente familia de intervalos, escritos con **ambos** extremos incluidos.

| Condición | Marcas añadidas |
|---|---|
| $E_i>0$ | $[i-2,i+2]$ |
| $E_i>C$ | además $[i-2,i+1]$ e $[i-1,i+2]$ |
| $E_i>2C$ | además $[i-1,i+1]$ |

No se añade nada para $E_i\le0$. Es suficiente poner al menos una unidad en cada intervalo marcado. Si el interior no recibe nada y $0<E_i\le C$, el intervalo de cinco asegura uno de los extremos. Si $C<E_i\le2C$, los dos de cuatro aseguran ambos extremos. Para $E_i>2C$ hay un intervalo interior obligatorio. Con incrementos binarios esta regla es también necesaria. Con incrementos enteros mayores se usa aquí solo la suficiencia, dado que pagar dos veces un mismo extremo podría ser otra solución de (3).

Llamaremos cobertura fraccionaria a una familia periódica $\rho_i\ge0$ racional tal que la suma, contando la multiplicidad, sea al menos uno en cada intervalo. Si alguna anchura ya vale $2d$, se elimina el pago en ella y en las demás se puede truncar en la capacidad $2d-a_i$. Esto conserva la cobertura. En efecto, en un centro defectuoso (1) y $q+f\ge h+E_i+1$ dan $h<d$, de modo que las tres anchuras interiores son menores que $2d$. Si $C>0$, los cobros positivos implican $Y>q,\ U>f$, y las dos anchuras exteriores son menores que $d$ por las ecuaciones de terna. Si $C=0$, el intervalo de tres es obligatorio y basta para los mayores. Son `Birch.free` y `covered`.

## 4. Redondear una vez para todos los intervalos

Escribamos $\rho_i=b_i/e$ con $e$ entero positivo y $b_i$ enteros no negativos. Tras el recorte anterior, pongamos
$$
 D(j)=\left\lfloor \frac{\sum_{0\le i<j} b_i}{e}\right\rfloor,
 \qquad \delta_j=D(j+1)-D(j).
$$
Cualquier intervalo $[i,j)$ cuya masa era al menos uno conserva suma entera al menos uno, pues $D(j)-D(i)\ge1$. Los incrementos respetan los topes enteros. La sucesión $\delta$ tiene periodo $eN$ porque al avanzar $eN$ la función $D$ aumenta en $\sum_{i=0}^{N-1}b_i$, independientemente del origen. Por tanto, si el déficit de la palabra de parejas es $\Delta=rtN-\sum a_i$ y $\sum b_i<e\Delta$, se obtiene una palabra genuina de periodo $eN$ con déficit de al menos $e\Delta-\sum b_i$.

El argumento incluye los intervalos que cruzan el origen. También sirve si $N$ es menor que la longitud de un intervalo. `Birch.roundWord`, `fractional` y `transfer` prueban esta conversión y el criterio fraccionario. La construcción es distinta de redondear los pagos uno por uno.

## 5. Un único periodo y una fórmula para la cobertura si faltan intervalos

Extendemos todas las marcas a la recta periódica y escribimos ahora los intervalos como $[s,s+l)$ con $l$ su cardinalidad. En $\nu(a)$ permitimos un origen arbitrario $i$ y solo intervalos contenidos por completo en $[i,i+N)$. Si un intervalo mide más de $N$ no cuenta para $\nu$, aunque sigue imponiendo su condición de cobertura al extender la palabra. Sea
$$
 F(i)=\min\big(\{i+N+1\}\cup\{s+l:s\ge i,\ [s,s+l)\text{ marcado}\}\big).
$$
Esta función es creciente en sentido amplio y $F(i+N)=F(i)+N$. La opción $i+N+1$ evita condiciones de existencia sobre las marcas. Si $F^m(i)\le i+N$, cada uno de los $m$ pasos escoge el final de un intervalo marcado que empieza después o justo al terminar el anterior. Se obtienen $m$ intervalos disjuntos. Aquí $F^j$ significa composición y $F^0(i)=i$.

Supongamos que falla (A), de modo que $m=\Delta>\nu(a)$. Entonces $F^m(i)\ge i+N+1$ para **todo** $i$. Definamos
$$
 P(i)=\sum_{j=0}^{m-1} F^j(i),
 \qquad \boxed{\rho_i=\frac{P(i+1)-P(i)}{N+1}.} \tag{4}
$$
Los numeradores son no negativos, periódicos y suman $mN$ en una vuelta, ya que $P(i+N)=P(i)+mN$. Para cualquier marca $[s,s+l)$ se tiene $F(s)\le s+l$. Por monotonía y telescopado,
$$
 P(s+l)-P(s)\ \ge\ P(F(s))-P(s)
 =F^m(s)-s\ \ge\ N+1.
$$
Por tanto (4) es una cobertura fraccionaria de coste $mN/(N+1)<m$. La sección 4 produce un periodo $N(N+1)$ con déficit al menos $m$. Esto prueba que la ausencia de déficit implica (A).

Recíprocamente, en una palabra genuina no hay marcas. Si tuviera déficit violaría (A). Esto demuestra A. Las dos direcciones están en `Birch.pack` con las especializaciones `allNine` para $r\ge7$ y `atTwelve`. El argumento de (4) solo usa la estructura de intervalos. No presupone integralidad de una relajación lineal en un círculo. `Birch.count` demuestra directamente que una familia disjunta impone su cardinalidad como cota inferior a cualquier cobertura de una vuelta.

**Dos fallos que se pagan juntos.** Con índices desde cero, en $(r,t)=(16,9)$ tomemos
$$
 (846,361,61,3,361,71,361,3,61,361,846).
$$
Los excesos son $(1630,845,2,2,12,370,12,2,2,845,1630)$ y los conteos $(1,1,31,2,31,1,31,2,31,1,1)$. Todos los controles de pareja valen. Solo fallan los centros 3 y 7, con $E=1$ en ambos. Hay dos marcas, $[1,5]$ y $[5,9]$. La única reparación de coste uno consiste en subir 71 a 72. En $(12,10)$ ocurre lo mismo con
$$
 (700,235,109,11,235,115,235,11,109,235,700),
$$
ahora con $E=4$ en ambos centros y el cambio $115\mapsto116$. Ninguno de estos dos ejemplos tiene déficit global. Muestran por qué contar fallos de manera independiente da un coste erróneo.

En cambio, en $(16,9)$ la palabra de parejas $(846,24,22,391,23,23,846)$ tiene un solo fallo, con $C=1$ y $E=5$. Subir únicamente una anchura a distancia dos en una unidad es insuficiente. Los ejemplos y otros del caso de cuatro posiciones se reconstruyen en el control de Python.

## 6. Separar por niveles de la razón

Volvemos a $r\ge2,\ t\ge1$ y a una palabra con los contactos completos. Usamos las ideas de cadenas alternantes de las notas VI y VII. La identidad por niveles sirve para clasificar los tramos que cuestan en una escala concreta. En lo que sigue no se identifica el coste de una capa en esa escala con su contribución completa al déficit.

Sea $\gamma_i=a_i/u_i-r$. Se cumple $\gamma_i+\gamma_{i+1}\le0$. Para verlo, en dos capas de anchuras $x,y$ y excesos $p\le q$, si el conteo de la primera es $k$, se suman $(q-p)(x\le kp)$ y $p(x+y\le kp+(2r-k)q)$ para obtener $qx+py\le2rpq$. Si $p>q$ se intercambian las capas. En una vuelta,
$$
 (3r-1)\Delta=\sum_i u_i\gamma_i.
$$
Para cada $\lambda>0$ se toman las altas $\gamma_i\ge\lambda$ y las bajas $\gamma_i\le-\lambda$. Las altas tienen ambas vecinas bajas. Se enlazan altas a distancia dos a lo largo de la palabra, incluyendo la baja intermedia, y se añaden las bajas de los extremos abiertos. Las componentes abiertas son disjuntas en ese nivel. Las bajas sobrantes se contabilizan con signo negativo. Una alternancia que se cierre alrededor de todo el periodo se trata aparte.

Sea una componente abierta con $k\ge1$ altas. Denotemos las anchuras y los excesos respectivamente por
$$
 X_0,A_0,X_1,A_1,\ldots,A_{k-1},X_k,\qquad
 L_0,H_0,L_1,H_1,\ldots,H_{k-1},L_k.
$$
Así $A_j>r H_j$ y $X_j<rL_j$. La contribución de ese nivel es
$$
 G=\sum_{j=0}^{k-1}H_j-\sum_{j=0}^k L_j.
$$
Al integrar sobre $\lambda$ se obtiene la identidad anterior, pues cada capa se cuenta durante un intervalo de longitud $|\gamma_i|$. Más abajo se da la identidad directa en enteros que hemos formalizado. El análisis de $G$ vale igualmente para subcadenas consecutivas que empiezan y terminan en baja, sean o no maximales en un nivel.

## 7. Una reserva interior y la eliminación por los extremos

En seis capas alternantes escribamos $(X,Y,Z,U,V,W)$ para sus anchuras y $(p,q,h,f,g,s)$ para sus excesos. Esta notación es local y aquí $g$ es un exceso, no una razón. Se tiene
$$
 U=X+h-q,\qquad V=Y+f-h,\qquad W=Z+g-f.
$$
Por los signos estrictos,
$$
 r(q-g)\le h-f-2,\qquad r(f-p)\le h-q-2. \tag{5}
$$
Las dos desigualdades solo usan las primeras cinco capas. En la alta $U$ de conteo $m\ge r+1$, el contacto desde $Z$ da $rh-Z\ge (m-r)(h-f)+U-rf$. Si $h\ge f$ se sigue $rh-Z\ge h-f+1$. Para $h<f$ basta $rh-Z\ge1$. Análogamente $rg-V\ge g-f+1$. Combinando con $W>rs,\ Y>rq$,
$$
 r(h-s)\ge h-g+2,\qquad r(g-q)\ge g-h+2.
$$
Así aparece la reserva interior
$$
 \boxed{h+g\ge q+s+1.} \tag{6}
$$
En una alternancia cerrada de un nivel, se suman estas desigualdades alrededor del ciclo. Cada baja y cada alta aparecen dos veces. El saldo de ese nivel es estrictamente negativo, incluso si hay posiciones repetidas módulo el periodo.

Para $k\ge2$ pongamos
$$
 B_0=H_0+H_1-2L_0-L_1,\qquad
 B_1=H_{k-2}+H_{k-1}-L_{k-1}-2L_k.
$$
Sumando (6) para los $k-2$ centros interiores se obtiene
$$
 2G+k-2\le B_0+B_1. \tag{7}
$$
Hay igualdad para $k=2$. Si $B_0>0$, resulta $H_0>L_0+L_1$. En efecto, si $q\le p+h$ y $q+f>2p+h$, entonces $f-p\ge p+h-q+1$, en contradicción con (5). La afirmación reflejada vale para $B_1$. Para $k=2$ no hay ganancia positiva por (5), ya que $q+f\ge p+h+g$ daría $rh\le2h-q-f-4$.

Supongamos $G>0$. Si hay al menos tres altas, (7) da una terna estrictamente dominante en al menos un extremo. Si está a la izquierda, $q>p+h$ implica $f<p$ por (5). Al sumar (6) se obtiene
$$
 p+h+g\ge q+f+s+2.
$$
Eliminar esas seis capas aumenta $G$ al menos en dos. Lo mismo ocurre a la derecha bajo la condición reflejada. La cadena vacía de altas tiene una sola baja y saldo negativo. Por inducción, los dos extremos de cualquier cadena con $G>0$ son estrictamente dominantes. En efecto, uno lo es por (7) y al eliminarlo el extremo opuesto se mantiene y es dominante por inducción. El caso de tres altas sería imposible porque la eliminación dejaría una baja sola.

Por tanto se puede eliminar en cualquier orden desde ambos lados hasta que quede una sola alta. Resulta
$$
 k=3m+1,\qquad H_{3j}-L_{3j}-L_{3j+1}\ge G+2m
 \quad(0\le j\le m). \tag{8}
$$
La prueba se encuentra en `Briar.reserve`, `ledger`, `polar`, `ends`, `shorter` y `spine`. No se afirma que toda ventana de seis entregue dos unidades. En $(16,9)$ la palabra admisible
$$
 (846,345,30,50,346,50,30,345,69,846)
$$
tiene en las seis posiciones que empiezan en 30 los excesos $2,3,23,3,2,21$. Las dos sumas alternas valen 27. La terna inicial no es dominante.

## 8. Cuánto cuesta cada hueco de tres capas

En (8) quedan $m+1$ ternas con excesos $(p_j,q_j,h_j)$ y $m$ ternas intermedias $(f_j,g_j,s_j)$, estas últimas en el orden alta, baja, alta. Para las flanqueantes inexistentes ponemos $s_{-1}=f_m=0$.

En la terna dominante $j$, de anchuras $X,Y,Z$, se tiene
$$
 X>r f_j+q_j-h_j,\qquad Z>r s_{j-1}+q_j-p_j.
$$
Para las interiores sale de las anchuras altas a derecha e izquierda. En los extremos se usa solo que la anchura exterior en la palabra es positiva. Sumando con $Y>r q_j$ y $X+Y+Z=d+q_j$,
$$
 q_j+f_j+s_{j-1}\le3t-1. \tag{9}
$$

En el hueco de anchuras $U,V,W$ se tiene $f_j<p_j$ y, por simetría, $s_j<h_{j+1}$. Por (6), $g_j-s_j\ge q_j-h_j+1>f_j$. Escribamos $f,g,s$ para los tres excesos. Como $g>f+s$ y $V<rg$, las dos desigualdades de pareja dan
$$
 g(U+V+W)\le 2rg(f+s)+(g-f-s)V<rg(f+g+s).
$$
Dado que $U+V+W=d+g$, si $g<t$ se tendría $f+g+s<2t$ y esto sería imposible. Luego $g\ge t$ y
$$
 f_j+g_j+s_j\ge3t+1. \tag{10}
$$
Estos pasos están en `Briar.highCost`, `lowCost` y `alignedLow`.

Restando (10) de (9) tras sumar las familias se obtiene
$$
 \sum q_j-\sum g_j\le 3t-1-2m .
$$
Además $\sum(p_j+h_j)-\sum(f_j+s_j)\ge2m+h_0+p_m$. Juntas dan
$$
 G+4m+h_0+p_m\le3t-1.
$$
Esto demuestra (B). `Briar.economy` lo prueba por inducción y `component` lo aplica a las capas de una palabra. Para $t=9$, $G\ge1$ implica $m\le5$, luego $6m+3\le33$.

### Mejora en rangos bajos

Entre ternas dominantes seguidas con $q-p-h\ge B>0$ y la misma cota en la siguiente, (5) da $p\ge2,\ q-h\ge B+2,\ g-f\ge B+3$. Para la tercera, si $q<g$ basta $q\ge f+1+h+B$. Si $q\ge g$, de (5) se tiene $q-g\le h-f-2$ y la conclusión se sigue igualmente. Reflejando en la siguiente terna, $g-s\ge B+3$. En consecuencia la primera anchura baja de la terna desciende al menos $2B+5$ hasta la siguiente y la última crece en al menos esa cantidad. En cualquier terna con otra a su derecha la primera anchura es al menos $r+B+3$, y análogamente para la última con otra a su izquierda.

Si $m\ge j+2$, usemos $B=2j+5$ en las primeras $j+3$ ternas de (8). En la segunda, escribimos $q$ para el exceso central y $x$ para la suma de las anchuras laterales. Las cotas anteriores y los signos dan
$$
 \begin{aligned}
 q&\ge2j+9,\qquad x\ge2(r+2j+8)+j(4j+15),\\
 x+2&\le r(q-2j-5),\qquad x+(r-1)q+1\le d.
 \end{aligned} \tag{11}
$$
En concreto las dos bajas tienen excesos al menos dos y anchuras estrictamente menores que $r$ veces sus respectivos excesos. Para $j=3$ en $(16,9)$ se exige $x\ge141$ y luego $q\ge20$. Así $x+15q+1\ge442>423$. En $(12,10)$ se exige $x\ge133$ y $q\ge23$, con $x+11q+1\ge387>350$. Por tanto $m\le4$ en ambos casos. Son `Briar.frame`, `witness`, `sixteen` y `twelve`.

### Una componente real de 27 capas

En $r=5000,\ t=9$ tomamos $m=4$, $Y=25r-175$, $X_j=r+1+47(4-j)$ y $Z_j=r+1+47j$. Usamos las cinco ternas $(X_j,Y,Z_j)$, para $0\le j\le4$, separadas por $(X_j-22,Y-1,Z_j+25)$ para $0\le j<4$. A la izquierda se anteponen $2d,r-21$ y a la derecha se añaden $r-21,2d$. Las 27 posiciones centrales tienen excesos $(2,24,2,1,26,1)$ cuatro veces y luego $(2,24,2)$. Los conteos laterales de las ternas dominantes son a lo sumo 2595, el central 5202. En las intermedias los conteos son a lo sumo 5167, 4801 y 5167. Los exteriores tienen conteo uno. Cada pareja suma a lo sumo $2r$, lo que comprueba los contactos. Todos los conteos de las altas son mayores que $r$. A nivel positivo suficientemente pequeño la componente abierta tiene 27 capas y $G=4$. El periodo completo tiene superávit de anchura.

## 9. Identidad global sin dividir el ciclo en componentes

Elegimos un entero $M>0$ que haga enteros todos los $g_i=M\gamma_i$. Sean
$$
 w_i=[g_i]_+,\quad R_i=[-g_i]_+-\max(w_{i-1},w_{i+1}),\quad
 T_i=u_i-u_{i-1}-u_{i+1}.
$$
Por la desigualdad de pareja, $R_i\ge0$. Es la reserva de los niveles de una baja en los que ninguna de sus vecinas está seleccionada. En una posición $i$ escribamos
$$
 (y,p,q,h,f)=(u_{i-2},u_{i-1},u_i,u_{i+1},u_{i+2}),
 \quad v=w_i,\quad a=\min(v,w_{i-2}),\quad b=\min(v,w_{i+2}).
$$
Definimos el saldo doble
$$
 C_i=2T_i v+(y-q+p)a+(f-q+h)b-2qR_i.
$$
Los dos términos de empalme corrigen el cobro repetido de una baja. Sean $m_i=\min(w_i,w_{i+2})$ y
$$
 F_i=2(u_{i+1}w_i-u_i w_{i+1})
 -(u_{i+2}-u_i+u_{i+1})m_i
 +(u_{i-1}-u_{i+1}+u_i)m_{i-1}.
$$
Expandiendo la igualdad $\max(a,b)+\min(a,b)=a+b$ en las reservas se obtiene
$$
 2u_i g_i=C_i+F_i-F_{i-1},\qquad
 \boxed{\sum_i C_i=2M(3r-1)\Delta.} \tag{12}
$$
El empalme es local, sin términos de borde que puedan quedar sin contar al dar la vuelta.

Pongamos $J=\min(a,b)$ y $K=\max(a,b)$. Entonces
$$
 C_i\le 2T_i(v-K)+([T_i]_+-1)(K-J)-J-2qR_i. \tag{13}
$$
En los niveles con las dos altas vecinas a distancia dos, la contribución por unidad es $y+f-p-h\le-1$ por (6). Cuando hay una sola, por ejemplo la derecha, es $T_i+f-p$. Si $T_i\ge0$, por (5) tenemos $f<p$. Si $T_i<0$, como $r(f-p)\le -T_i-p-2$, el entero $T_i+f-p$ es negativo. Si no hay vecina a distancia dos, el término es $2T_i$. Esta es la separación de los tres sumandos de (13). La última reserva se mantiene entera. `Briar.divergence`, `chainSum`, `cycle`, `invoice` y `bounded` verifican las identidades y la cota, con índices desplazados para evitar índices negativos.

La descomposición por niveles es la interpretación escrita de las fórmulas. La prueba formal de (12) y (13) usa directamente enteros y cubre también periodos con una alternancia cerrada. `Briar.setUp` construye el denominador común y `fieldFit` enlaza las ternas contiguas con el teorema B.

## 10. Estado, contrastes y reproducción

Para el control de CI con $r=12,t=10$ el periodo de 122 capas tiene déficit cero. Para $r=10,11,13,14,15,16$ con $t=10$ los seis periodos de CI tienen déficit uno. Todas estas palabras cumplen los contactos completos y tienen $\nu=0$. En las siete, (13) da igualdad al sumar. En concreto, (A) falla en los seis ejemplos negativos. En doce, la igualdad en una palabra no prueba la desigualdad universal. Los controles vuelven a calcular los contactos a partir de las anchuras, los saldos de todos los niveles distintos, las reservas y las coberturas.

**Qué queda por demostrar.** En el rango de A, basta probar para toda palabra de parejas con déficit $\Delta>0$ que algún origen permite colocar $\Delta$ marcas disjuntas en una vuelta. La fórmula (4) da una refutación si se encuentra una palabra que incumpla esa afirmación. La prueba de B localiza las componentes de pérdida en las palabras con contacto completo. No proporciona aún una asignación de los superávits de unas componentes a las pérdidas de las otras que pruebe el signo de (12). En particular, la igualdad de doce y los seis déficits vecinos advierten contra deducir el signo solo del tamaño máximo de las componentes.

La afirmación de A sobre intervalos incluye $t=9$ para todo $r\ge7$, $t=8$ desde $r=6$ y $t=7$ desde $r=5$. Para $r=3,\ t>5$, por ejemplo, se conserva (3) sin la simplificación a esos intervalos. La nota no incorpora nuevos rangos de signo a la tabla del índice. No usa monotonía en $t$. Se mantienen las dependencias previas de las demostraciones híbridas para los rangos que aún las necesitan.

La prueba de las afirmaciones sobre palabras se reproduce con Lean 4.37.1, Python 3 con las aserciones habilitadas y un intérprete de órdenes POSIX. En la carpeta exportada para esta nota ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce112.sh
~~~

Se recompilaron en limpio los 43 módulos, 29 de ellos nuevos. De las 114 consultas de axiomas, 111 usan únicamente `propext`, `Classical.choice` y `Quot.sound`, y tres no usan axiomas. Se incluyen `audit112.txt` con las firmas y los resultados, `controls112.py` y `examples112.txt` para los controles exactos. Véanse también [CIII](../../notes-21-103/notes/103-criterio-alternante.md) y [CIV](104-empalmes-y-redistribucion.md). Los controles de ejemplo de esta nota son externos y no intervienen en los teoremas de Lean. Se ha reutilizado la definición de palabra de las entregas previas y el argumento de aumento de anchuras de CIV. El paso anterior entre grafos y palabras se cita del proyecto de Ivaj, sin recompilarlo.
