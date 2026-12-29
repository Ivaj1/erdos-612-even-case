# Erdős 612(ii) · Obstrucción para el reparto proporcional y pagos simultáneos en el ciclo

**Ivaj · Nota CX.** Con asistencia de IA en investigación matemática, experimentación, programación, prueba formal y redacción. Se continúa CVII–CIX.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [CVII](../../notes-106-107/notes/107-precio-unico-y-deuda-acotada.md) · [CVIII](../../notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md) · [CIX](../../notes-108-109/notes/109-reparto-optimo-en-dos-pasos.md)

## Dos resultados

1. Para $t=9$ y cada $r\ge10^{65}$ **ningún precio real de dos anchuras** puede satisfacer simultáneamente la restricción de signo, la de parejas ponderadas y la de ternas dominantes de la sección 5 de CIX en todas las palabras admisibles. El precio puede variar con el rango. La constante no está optimizada. Se promedian desigualdades sobre cuadrados de la retícula y se suman a lo largo de una franja. No se presupone regularidad.
2. Para saldos enteros arbitrarios se da un intercambio simultáneo sin imponer la restricción de parejas. Cada pasada conserva exactamente el óptimo entre vecinos y el saldo total. El proceso termina en a lo sumo la suma de las demandas enteras. Una condición de prefijos permite obtener la deuda mínima y las reservas antes de terminar. Si no hay cadenas de tres demandas con todos los prefijos positivos bastan dos pasadas para evaluar el óptimo. Aún puede haber pagos disponibles.

La primera prueba descarta la extensión directa de CIX. No descarta la vía de CVIII, donde se usa otra condición. Para la segunda vía sigue faltando un precio o una estimación uniforme de las reservas. Los tres signos de CVIII conservan sus controles híbridos. La clasificación puramente analítica sigue abierta.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Marco de las dos pruebas

El periodo $n>0$ es arbitrario. Los índices se toman módulo $n$. Sean $d=(3r-1)t$, $1\le a_i\le2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $m_i=\lceil a_i/u_i\rceil\le2r$. En cada centro se exige
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i .
$$
Hay dos sumandos aunque los vecinos coincidan. Una capa alta tiene $a_i>ru_i$. Las altas no son consecutivas. De los contactos se deduce $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ como en CV. Se mantienen las hipótesis enteras completas para usar la reserva interior de esa nota.

El saldo original $a_i-ru_i$ suma $(3r-1)(rtn-\sum a_i)$. Normalizando a uno su coeficiente positivo, para un precio $P$ definimos
$$
 v_i=a_i-r u_i+P(a_{i-1},a_i)-P(a_i,a_{i+1}).
$$

Las tres condiciones simultáneas que se emplean en el criterio suficiente de CIX, §5, son
$$
\begin{aligned}
 a_i\le ru_i&\ \Longrightarrow\ v_i\le0,\\
 u_{i+1}v_i+u_iv_{i+1}&\le0,\\
 v_i>0,\quad u_i>u_{i-1}+u_{i+1}&\ \Longrightarrow\ v_{i-1}+v_i+v_{i+1}\le0 .
\end{aligned}\tag{1}
$$
Al precio $W$ de CVIII corresponde $P(s,t')=(3r-1)W(s,t')-r(t'-s)$, con $v_i=(3r-1)(W(a_{i-1},a_i)-W(a_i,a_{i+1})+rt-a_i)$.

## 2. Ventanas y oscilaciones

Supongamos $t=9$, $d=27r-9$, $r\ge10^{65}$. Podemos tomar $P$ antisimétrico. El reflejo $-P(t',s)$ funciona al invertir la palabra. En centros altos los vecinos son bajos. Si domina el exceso y el saldo central no es positivo, los tres saldos son ya no positivos. Por tanto, en un centro alto de exceso dominante puede imponerse directamente la última desigualdad de (1), sin condición sobre el signo del saldo. En centros bajos la implicación es vacía. Así, las condiciones son lineales y se conservan al promediar.

Usaremos una, dos o tres capas interiores y dos anchuras exteriores. Cuando todas las anchuras caben en $[1,2d]$, los excesos interiores son positivos, los conteos interiores son a lo sumo $2r-1$ y cada pareja interior tiene suma de conteos a lo sumo $2r$, se obtiene una palabra genuina insertando dos copias de $d$ entre los exteriores al cerrar el ciclo. Tanto los exteriores como las copias tienen conteo uno y todos los contactos son libres. Para dos cocientes positivos de suma a lo sumo $2r-1$ la suma de los techos es a lo sumo $2r$.

Con $Y=d-x-z$ pongamos
$$
 F(x,z)=P(z,x),\qquad T(x,z)=P(x,Y),\qquad U(x,z)=P(Y,z).
$$
Trabajamos en $0.9r\le x\le1.1r$, $0.9r\le z\le13.1r$. Todos los puntos que se usarán después quedan a más de mil unidades del borde. Al tomar tres capas bajas consecutivas con excesos $p,q,h\in\{30,31\}$ a partir de $(z,x)$, las anchuras siguientes son $Y+p,z+q-p,x+h-q$. La suma de las tres desigualdades individuales da
$$
 F(x,z)-F(x+h-q,z+q-p)\le r(p+q+h)-d-q<100r .
$$
Las ternas $(30,30,31),(31,31,30),(30,31,31),(31,30,30)$ dan respectivamente los desplazamientos $(1,0),(-1,0),(0,1),(0,-1)$. Por tanto cada diferencia unitaria de $F$ tiene módulo a lo sumo $100r$. Una sola baja de exceso $30$ da también
$$
 F(x,z)-T(x,z-30)\le30r,\quad T(x,z)-U(x-30,z+30)\le30r,\quad
 U(x,z)-F(x+30,z)\le30r .
$$
De cualquiera de las tres funciones a las otras se llega en uno o dos pasos. Desplazando el punto inicial o final donde aparece $F$ se recorren a lo sumo $90$ unidades. Por ello
$$
 |T-F|\le10000r,\qquad |U-F|\le10000r .                          \tag{2}
$$

## 3. Promedios

Tomamos
$$
 L=10^{42},\ M=10^{12},\ e=\lfloor r/10^{10}\rfloor,\quad
 R=\lfloor r/2\rfloor,\ g=\lfloor r/10^7\rfloor,\quad N=rL^2,\ E=N/10^8.
$$
Para $r\le j\le13r$ indicamos con corchetes angulares la suma sobre $r-L+1\le x\le r$, $j\le z<j+L$. Sean
$$
 \mathcal F(j)=\langle F\rangle_j,\quad B=\mathcal F(j+1)-\mathcal F(j),
 \qquad D=N+\langle F(x+1,z)-F(x,z)\rangle_j .
$$

Para una traslación entera $b$ en un eje de vector unitario $v$, $|b|\le M$, y $G=F,T,U$, vale
$$
 \left|\langle G(\cdot+bv)-G\rangle_j-b\langle F(\cdot+v)-F\rangle_j\right|
 \le (100b^2+20100|b|)rL<10^{-14}N .                              \tag{3}
$$
Para $F$ se suman diferencias unitarias trasladadas por distancias de cero a $b-1$ si $b>0$ y de uno a $|b|$ si $b<0$. Al trasladar la suma por $l$ unidades cambian a lo sumo $2lL$ términos de tamaño a lo sumo $100r$. Para $G-F$ solo quedan dos bandas de borde de ancho $|b|$ y se usa (2).

Con $y=26r-j$ se definen tres masas
$$
 X=N+\langle F-T\rangle_j,\quad A=yL^2+\langle T-U\rangle_j,\quad Z=jL^2+\langle U-F\rangle_j .
$$
En Lean $A$ se llama `Site.Y`. Los corchetes indican sumas sin dividir por el área. Escribimos $B$ y $D-N$ para las sumas de las diferencias unitarias en $z$ y en $x$, respectivamente. Se tiene $X+A+Z=27N$. Las anchuras $x,z,Y$ difieren de $r,j,y$ respectivamente en menos de $3L$. Incluso al añadir un exceso de hasta $M$ la diferencia es menor que $4L$. Cada error por suma de anchuras es a lo sumo $4L^3<10^{-20}N$.

Se deducen los siguientes controles para cada $r\le j<13r$.

* El corte $(z,x)$ permite una baja de exceso uno porque $x\le r$. La comparación $x-r+F(x,z)-T(x,z-1)\le0$ implica $X\le N-B+E$.
* Para $3\le l\le6$ y $j+e\le lr$, la baja $z$ de exceso $l$ da $z-rl+U(x,z)-F(x+l,z)\le0$ y entonces $Z\le lD+E$.
* Tomamos las capas $Y+q,z$ con exteriores $x,x+h-q$ y excesos enteros $1\le q,h\le M$, con $\min(q,h)\le13$. Se exige
$$
 (2qr-y)h-qj\ge eh\ \text{si }q<h,\qquad
 (2hr-j)q-hy\ge eq\ \text{si }h<q .                              \tag{4}
$$
Solo usaremos $q\ne h$. Los cocientes previstos suman a lo sumo $2r-e/\min(q,h)$. La variación debida al cuadrado y a $q$ es a lo sumo $8L/\min(q,h)$. El margen supera dos y la pareja tiene el cierre de la sección 2. Los saldos son
$$
 Y+q-rq+T(x,z-q)-U(x-q,z),\qquad z-rh+U(x-q,z)-F(x+h-q,z).
$$
Sus sumas, por (3), difieren de $A-q(2N+B-D)$ y $Z-hD$ en menos de $3\cdot10^{-14}N$ cada una. Dividiendo la comparación ponderada por el mayor exceso el error cabe en $E$. Así
$$
 hA+qZ\le hq(2N+B)+\max(q,h)E .                                  \tag{5}
$$
* Para $15\le Q\le16,\ 5\le W\le9$ imponemos $2y+e\le3Qr$ y $(2Qr-y)W-Qj\ge eW$. Se usan $x,Y+Q,z$ con exteriores $z+2-Q,x+W-Q$ y excesos $2,Q,W$. Las parejas tienen márgenes respectivos $e/(2Q)$ y $e/Q$ antes de las variaciones. Ambas admiten el cierre de la sección 2. Los extremos son bajos, pues $(Q-W)j\le W((2Q-26)r-e)$ y $Q+W\le25$ dan $z<Wr$. Como $2+W<Q$, el exceso central domina. Si el saldo central es positivo se aplica la tercera condición de (1). En otro caso los tres saldos son no positivos. En ambos casos la suma de los tres saldos es no positiva. Dicha suma es
$$
 d+Q-r(2+Q+W)+F(x,z+2-Q)-F(x+W-Q,z).
$$
Por tanto
$$
 (Q-W)D-(Q-2)B\le (2Q-25)N+E .                                  \tag{6}
$$

Finalmente $B\ge-100N$. En el cuadrado inicial se tiene $|F|\le200Lr$ por $F(x,x)=0$. En el final, de índice $r+24R$, se tiene $|z-Y|\le4L$ y $U(x,z)=-U(x,Y)$. Por (2) y las diferencias unitarias de $F$, $2|F(x,z)|\le20000r+400Lr$. Resulta
$$
 10000(\mathcal F(r+24R)-\mathcal F(r))\le rN ,                    \tag{7}
$$
pues la diferencia antes del factor $10000$ es a lo sumo $1000LN$.

## 4. La contradicción aritmética

Para $i=2,\ldots,25$ tomamos la banda de $R$ enteros a partir de $r+(i-2)R$. Descartamos de momento los $g$ enteros de cada extremo. En el resto,
$$
 ir+500e\le2j,\qquad 2j+500e\le(i+1)r .
$$
La holgura absorbe el redondeo de $R$.

### Ocho bandas interiores

Para $4\le i\le11$ elegimos
$$
\begin{aligned}
 l&=\lfloor(i+2)/2\rfloor,\qquad q=13-\lfloor i/4\rfloor,\quad b=26-2q,\\
 h&=\begin{cases}M&i=2b,\\ \lceil qi/(i-2b)\rceil&i>2b,\end{cases}\\
 Q&=\max(15,\lceil(52-i)/3\rceil),\qquad
 W=\left\lceil\frac{Q(i+1)}{4Q-52+i+1}\right\rceil.
\end{aligned}
$$
Estas elecciones satisfacen (4) y las hipótesis de los controles para $l,Q,W$ por sustitución en los dos extremos de cada banda, como prueba `Willow.middle`. Se corta la singularidad de $h$ usando $r\le 2\cdot10^{10} e$. Al eliminar $A,Z$ en (5),
$$
 h(26-2q)N\le(q-1)hB+l(h-q)D+(3h-q)E .
$$
La eliminación de $D$ con (6) da $10000B\ge m_iN$ con
$$
 m_i=\left\lfloor10000
 \frac{(Q-W)(26-2q)h-l(h-q)(2Q-25)}
 {(Q-W)(q-1)h+l(h-q)(Q-2)}\right\rfloor-1.
$$
En efecto, se suman las desigualdades $26N+B-E\le A+Z$, $Z\le lD+E$, (5) y (6) con pesos $h,h-q,1,l(h-q)/(Q-W)$, respectivamente. Los coeficientes de $A,Z,D$ se cancelan. La unidad restada cubre el error. Los ocho valores son $60,221,89,239,221,149,-1,174$. Suman $1152$.

### Dos flancos

Para $i=2,3$ usamos $q=13,f=1,K=14$. Para $12\le i\le25$ usamos $b=\lfloor i/4\rfloor$, $q=13-b,f=b+1,K=30$. En ambos casos $q+f=14$. Sean
$$
 \delta=2qr-y,\quad \eta=2fr-j,\qquad \delta+\eta=2r .
$$
Elegimos
$$
 h=1+\left\lfloor\frac{qj}{\delta-e}\right\rfloor,\qquad
 g'=1+\left\lfloor\frac{fy}{\eta-e}\right\rfloor ,
$$
salvo que en el primer flanco fijamos $h=14$. Para cada cociente utilizado se tiene $\delta\ge100e,\ qj\ge K\delta$ o la versión con $\eta,fy$. Por ejemplo, para las últimas bandas $2br+100e\le j\le2(b+1)r-100e$, con $3\le b\le6$, lo cual da las dos cotas al sustituir $q,f$. En la primera región $\eta=2r-j$, $fy=26r-j$. El redondeo da $q<h\le M,\ f<g'\le M$ y
$$
 eh\le\delta h-qj\le(\delta/K+e)h,\qquad
 eg'\le\eta g'-fy\le(\eta/K+e)g'.
$$
Para $h=14$ en la primera región el primer residuo es $j$, que también cumple ambas cotas.

Apliquemos (5) a los excesos $(q,h)$ y $(g',f)$ con pesos $g'-f$ y $h-q$. Sean
$$
 V=hg'-qf,\quad U_0=(g'-f)hq+(h-q)g'f .
$$
Resulta $V(A+Z)\le U_0(2N+B)+2VE$. Ahora $V>0$ y
$$
 2r(U_0-13V)=(g'-f)(\delta h-qj)+(h-q)(\eta g'-fy).
$$
Como $(g'-f)h,(h-q)g'\le V$,
$$
 13\le U_0/V\le 13+1/K+e/r .
$$
Los topes racionales $13.072$ y $13.034$ respectivamente, con $A+Z\ge26N+B-E$, dan $10000B\ge-125N$ en el primer flanco y $10000B\ge-57N$ en el segundo. Si $B<0$ se usa la cota inferior $13$ para el coeficiente de $B$ en el miembro derecho. Esto evita depender del signo de $2N+B$.

### Suma

Los coeficientes suman $1152-2\cdot125-14\cdot57=104$. En los extremos descartados usamos $B\ge-100N$. Por telescopado
$$
 10000(\mathcal F(r+24R)-\mathcal F(r))
 \ge\big(100(R-2g)-48\cdot10^6g\big)N>rN .
$$
Esto contradice (7). Concluye la prueba de imposibilidad de (1).

## 5. Alcance formal de la obstrucción

Las secciones 2 y 3 son una prueba en papel. La sección 4 está probada en Lean 4.37.1 desde `Willow.Profile` hasta `Willow.noProfile`, incluidos los redondeos, la elección de bandas, los dos flancos y el telescopado. El parámetro del teorema aritmético puede ser cualquiera desde $10^{12}$. Las ventanas de la prueba anterior necesitan la cota mayor.

Lean trabaja con enteros escalados. Para un rango fijo las comparaciones originales sobre los valores del precio son un sistema finito de desigualdades lineales con coeficientes racionales. En efecto solo intervienen ventanas acotadas, cada una en un alfabeto finito, y la implicación de la terna ya se ha linealizado. Se conservan también las igualdades racionales de antisimetría. Si hubiese solución real, habría solución racional por eliminación de variables con cotas racionales y elección inversa de puntos racionales en intervalos cerrados no vacíos, eventualmente no acotados. Se multiplican $N,E,\mathcal F,B,D,X,A,Z$ por un denominador común sin escalar $r,j,e$ ni los excesos. Esto da literalmente un perfil entero. También es posible leer la prueba aritmética sobre los reales dejando enteros solo los índices y los parámetros de las bandas.

## 6. Un intercambio que evita la restricción de parejas

Olvidemos ahora (1). Sea $v$ cualquier sucesión cíclica de enteros de periodo $n>0$. Cada demanda $B_i=[v_i]_+$ puede usar sus dos reservas vecinas $D_{i-1},D_{i+1}$ con $D_i=[-v_i]_+$. Un reparto asigna a la demanda $i$ los importes $L_i,R_i$ de izquierda y derecha, con
$$
 L_i,R_i\ge0,\quad L_i+R_i\le B_i,\quad R_i+L_{i+2}\le D_{i+1}.
$$
Se minimiza $\sum_i(B_i-L_i-R_i)$. La reserva de una capa se gasta como máximo una vez, incluso cuando los dos índices vecinos representan la misma posición.

Ponemos en paralelo, para todos los $i$,
$$
 T_i=\min\big(B_i,D_{i+1},\max(0,B_i-D_{i-1},D_{i+1}-B_{i+2})\big),
 \qquad v'_i=v_i-T_i+T_{i-1}.                                      \tag{8}
$$
Entonces $B'_i=B_i-T_i,\ D'_i=D_i-T_{i-1}$ porque $B_iD_i=0$. Se conserva la suma de los saldos y no aparecen demandas en posiciones nuevas. Si una reserva alcanza para sus dos vecinas, paga íntegramente la demanda de su izquierda en (8). Si una demanda alcanza la suma de sus dos reservas, absorbe por completo la de su derecha. El máximo en (8) permite ambos casos con una misma orientación.

**Teorema de intercambio.** El óptimo impagado es el mismo para $v$ y para $v'$. Se puede sustituir simultáneamente cada $T_i$ por cualquier cantidad entre cero y $T_i$. La cota de terminación de la sección 7 se refiere a pasadas completas con saldos enteros.

Prueba. Dado un reparto para $v'$, basta añadir los pagos fijados a las cantidades de la derecha para obtener un reparto original con el mismo impagado. En sentido contrario, sea $L,R$ un reparto original. Elevamos las cantidades de la derecha a $C_i=\max(R_i,T_i)$ y ponemos
$$
 L_i^*=\min(L_i,B_i-C_i,D_{i-1}-C_{i-2}).
$$
Los tres argumentos son no negativos. Las dos pérdidas potenciales causadas por elevar $R_i$ son
$$
 [L_i+C_i-B_i]_+,\qquad [L_{i+2}+C_i-D_{i+1}]_+ .
$$
Cada una es a lo sumo $C_i-R_i$. Si $C_i>R_i$, entonces $T_i+D_{i-1}\le B_i$ o $T_i+B_{i+2}\le D_{i+1}$, de modo que **una de las dos pérdidas se anula**. La suma de las dos es a lo sumo el aumento, y para cada importe izquierdo la pérdida efectiva es el máximo de las dos que lo afectan. El total asignado no disminuye. Restando los pagos fijados de $C_i$ queda el reparto para $v'$.

Para pagos parciales se aplica el mismo argumento con los importes elegidos en lugar de los máximos. La disyunción que anula al menos una pérdida se conserva al disminuir el importe. El argumento local admite cantidades reales. La prueba formal usa enteros. En `Willow.pressure` se acota la suma de pérdidas. `Willow.improves` y `Willow.preserve` prueban las dos direcciones con todos los desplazamientos. En Lean una pasada deja la lista girada tres posiciones para evitar subíndices negativos. El importe `move v i` es $T_{i+1}$ y `rem v (move v) i` es $v'_{i+3}$. El [corolario `partialPass`](../checks/AuditCycle.lean) formula la conservación para pagos enteros periódicos parciales.

## 7. Fórmula final y profundidad de las cadenas

Escribimos $v^{(j)}$ tras $j$ pasadas completas. Una pasada con algún pago positivo reduce $\sum B_i$ en al menos uno. En a lo sumo $\sum B_i$ pasadas se llega a una sucesión con todos los pagos de (8) nulos. En ella, para todo $i$,
$$
 B_i>D_{i-1}\quad\Longrightarrow\quad D_{i+1}=0 .                 \tag{9}
$$
Basta que se cumpla (9) para obtener el resultado siguiente. Poniendo
$$
 E_i=[B_i-D_{i-1}-D_{i+1}]_+,\qquad S_i=[D_{i-1}-B_i]_+,
$$
el mínimo impagado de la sucesión inicial es $\sum E_i$ y el saldo inicial es $\sum E_i-\sum S_i$, calculados **en la sucesión actual**. En efecto el pago $L_i=\min(B_i,D_{i-1}), R_i=0$ alcanza la cota individual $E_i$ por (9). El intercambio preserva el óptimo y el saldo. El mínimo es también óptimo frente a repartos fraccionarios por la misma cota y la prueba real del intercambio.

Hay una condición explícita que permite cortar antes. Llamamos cadena de longitud $l$ desde $i$ a las demandas estrictamente positivas en $i,i+2,\ldots,i+2l-2$ con
$$
 \sum_{a=0}^{b-1}(B_{i+2a}-D_{i+2a-1})>0
 \qquad(1\le b\le l).                                              \tag{10}
$$
**Si falla (9) tras $j$ pasadas, la sucesión inicial tenía una cadena de longitud $j+1$.**

Para verlo sea $J_i=B_i-D_{i-1}$. Se tiene $J'_i=J_i-T_i+T_{i-2}$. Si $J'_i>0$ y $D'_{i+1}>0$, queda también $B'_i>0$. Por ello $T_i\ge J_i$, luego $T_{i-2}>0$ y $T_{i-2}>-J_i$. En el máximo para $T_{i-2}$ solo puede servir $J_{i-2}$, de forma que $0<T_{i-2}\le J_{i-2}$. Se deduce $D_{i-1}>0$. Tenemos un fallo de (9) en $i-2$ antes de la pasada. Además, para cada prefijo a partir de $i$,
$$
 \sum_{a=0}^{b-1}J'_{i+2a}
 =\sum_{a=0}^{b-1}J_{i+2a}+T_{i-2}-T_{i+2b-2}
 \le\sum_{a=-1}^{b-1}J_{i+2a}.
$$
Las demandas que eran positivas al final ya lo eran antes. Retroceder una pasada alarga la cadena por la izquierda y conserva la primera posición con fallo de (9). Esto prueba la afirmación por inducción. Los índices de la cadena pueden repetir posiciones cuando dan la vuelta al ciclo. En Lean es `Willow.trace`. La fórmula exacta del óptimo a esta profundidad es `Willow.depth`. Por ejemplo, $(-1,1,-2,0)$ ya permite calcular el óptimo por (9), aunque la demanda en la segunda posición aún puede recibir un pago por (8).

La altura por sí sola no da un límite fijo de pasadas. En el ciclo de saldos $0,(1,-1)^{m-1},1,0$, con $m\ge1$, para $m=1$ no hay reserva y bastan cero pasadas. Para $m\ge2$ la primera demanda se paga con la reserva inmediatamente posterior y los demás pagos son cero. Se repite el argumento con un par menos hasta quedar una demanda impagada después de $m-1$ pasadas. Esta obstrucción se refiere a saldos abstractos. No se afirma que toda la familia venga de un precio sobre palabras admisibles.

## 8. Precios y aplicación a la pregunta original

Para cualquier precio entero $W$ usamos directamente los saldos
$$
 v_i=W(a_{i-1},a_i)-W(a_i,a_{i+1})+rt-a_i .
$$
Ahora $\sum v_i=rtn-\sum a_i$. Si se excluyen las cadenas de longitud $j+1$, `Willow.finalCost` da exactamente
$$
 rtn-\sum a_i=\sum E_i(v^{(j)})-\sum S_i(v^{(j)}).                   \tag{11}
$$
En particular basta que las pérdidas de la derecha se anulen. `Willow.symbolic` formaliza la implicación en toda palabra admisible. Ni la identidad ni este test exigen (1). Alternativamente, si el precio es regular en el sentido siguiente, se pueden imponer las dos últimas condiciones de (1) **después** de cualquier número de pasadas, por `Willow.criterion`. El signo de las capas bajas se conserva y se usan los excesos originales con la misma rotación que los saldos.

Pedimos que en toda terna baja dentro del dominio de anchuras el saldo sea no positivo y que al aumentar la segunda coordenada del precio el incremento sea a lo sumo el incremento de anchura. Para $H\ge0$, $3t\le2H$ y $H\le r+t+1$ se tiene $B_i\le H$. En una alta de anchura $a$ y exceso $p$ basta aumentar la anchura de la derecha en $c=\min(p,H)$. Si $p\le H$ se usa $a\le2rp$. Si $p>H$ se tiene
$$
 a\le d+p-2\le r(p+H)
$$
por $(r-1)(p-H-1)\ge0$ y las dos cotas sobre $H$. La nueva anchura derecha es a lo sumo $d$ porque $a>rp$. La comparación en la terna baja y el incremento del precio dan la cota. `Willow.height` enlaza este hecho y el teorema del óptimo. En particular bastan $14n$ pasadas para $t=9,\ r\ge16$ y $15n$ para $(12,10)$. La longitud del periodo sigue presente.

Cuando el precio satisface la regla de las bajas, cada demanda positiva de (10) corresponde a una alta de la palabra. La posición que la precede es baja y $J_i$ en esa demanda es exactamente la suma de ambos saldos. Por ello (10) produce las emisiones y transmisiones contiguas de CVIII con los contactos reales. Si se ha descartado la tercera transmisión contando la emisión como primera, bastan dos pasadas para (11). Si se ha descartado la cuarta, bastan tres. Esta lectura de las hipótesis de CVIII usa sus comprobaciones externas y no las sustituye. El ejemplo interior de treinta de aquella nota, con saldos $0,1,-1,1,-1,1$, explica por qué no se puede descartar siempre el tercer prefijo para aquel precio.

**Qué falta.** No se ha excluido uniformemente (10) a profundidad fija para un precio útil, ni se ha demostrado $\sum E_i\le\sum S_i$ en (11) para todas las mezclas. Aun cuando un precio pague todas las cadenas, la nueva fórmula general no da por sí misma ese precio. No se obtiene un signo analítico nuevo para nueve, para doce con diez ni para los demás rangos. El obstáculo de la primera parte indica por qué exigir (1) al saldo inicial no puede resolverlo.

## 9. Reproducción

Desde `notes-110-111` de la rama analítica, con Lean 4.37.1, Python 3.10 o posterior y un intérprete POSIX, ejecutar

~~~sh
set -e
python3 verify.py --export 110 nota-110
cd nota-110
sha256sum -c SHA256SUMS
sh reproduce117.sh
~~~

Los 36 módulos de prueba, 16 nuevos, se recompilaron desde las fuentes en un directorio limpio. De las 70 consultas de axiomas, 68 solo usan `propext`, `Classical.choice` y `Quot.sound`, y dos no dependen de axiomas. `controls117.py` recalcula los márgenes de las ocho bandas y compara con programación dinámica el intercambio y su resultado en los 3905 ciclos de longitudes uno a cinco con saldos entre $-2$ y $2$. Comprueba además los contactos y saldos originales de las siete palabras de CI. El déficit de esas palabras es uno para $r=10,11,13,14,15,16$ y cero para $r=12$. La igualdad de una palabra no implica el signo universal. En la prueba auxiliar de la lista de seis saldos de CVIII se añaden ceros para aislar el ejemplo sin atribuir al precio valores exteriores. Los controles de Python no se usan como axiomas en Lean. El paso de grafos a palabras se cita del proyecto anterior y no se recompila.

La [reproducción conjunta](../README.md) añade la comprobación de márgenes y ventanas de [bands.py](../checks/bands.py), el contraste por cortes mínimos de [payments.py](../checks/payments.py) y [consultas Lean adicionales](../checks/AuditCycle.lean).
