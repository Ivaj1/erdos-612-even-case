# Erdős 612(ii) · Cierre del tramo entre los déficits extremos

**Ivaj · Adenda a la cuarta nota analítica · Contribución parcial.** Investigación, redacción y formalización asistidas por IA. Se usan las definiciones y las fuentes de [las notas publicadas](https://github.com/Ivaj1/erdos-612-even-case/tree/239ebd5ff6b037bf373f727716f0672f4ecb7a91/research/612-ii-analytic-notes) y de la [cuarta nota](Erdos612-ii-transporte.md).

## Qué cambia

Para $t=9$ y **$r\ge71$** se paga un camino que empieza y termina con pasos de suma estrictamente menor que 27, con **cualquier** secuencia intermedia admisible. No importa dónde estén los máximos de déficit ni cuánto muevan las anchuras los pasos positivos. El margen obtenido permite cargar una parte de los flancos exteriores.

Para $r\ge500$ se demuestra un resultado distinto y complementario. Se puede extender el tramo hasta el primer y último pasos de suma **a lo sumo** 27, admitir todos los pasos con $q\ge13$ en el interior y acotar las pérdidas interiores restantes. Cada una exige, a ambos lados del paso, $S>12r$ y $|D|\ge9r-12$. Esta separación usa un perfil que se actualiza según el déficit ya cobrado.

La dificultad pendiente se puede formular enteramente como un problema de extremos y dos flancos de suma al menos 27, más el posible aprovechamiento de la holgura de la cota interior. En particular no se ha probado que los flancos estén siempre cubiertos. Tampoco se deduce una regla para todos los multiplicadores.

## 1. Notación y enunciado principal

Sean $d=27r-9$, $S=A+B$, $D=A-B$, $K=3r-1$. El paso $(A,B)=(x,L)\to(R,z)$ de etiquetas $(p,q,w)$ verifica (2) de la cuarta nota y las dos marcas. Escribimos $m=p+q+w-27$, $c=m+(9-q)/r$. Entonces $3rc=Km+\Delta D$. Llamamos negativos a los pasos con $m<0$. Se mantiene la reserva $\rho=[\ell-15]_+/6$.

Sea $B_-$ el tramo desde el **primer** paso negativo hasta el **último**, ambos incluidos. Denotemos sus cortes extremos por $i,f$ y sea
$$
G_r=\frac{13r}{100}-\frac{475}{52}.
$$

**Teorema.** Para $r\ge71$ se cumple
$$
\boxed{\rho_i+\sum_{B_-}c+\rho_f\ge\frac{2K}{3r}G_r>0.} \tag{A}
$$

En los dos flancos, recorriendo cada uno desde el exterior hacia el centro y reflejando el derecho, sea $H=12r[\Delta\rho-c]_+$. Si un camino no está pagado, entonces
$$
\boxed{8K G_r<\sum_{\rm flancos} H\le(24r+192)N_{\rm flancos}.} \tag{B}
$$
$N_{\rm flancos}$ cuenta pasos de esos dos flancos con $H>0$. Cada uno tiene suma 27, 28 o 29. Por ejemplo para $r=1600$ se requieren al menos 198 pasos de esos tipos en los flancos de un solo camino. Simultáneamente, por la cuarta nota, el mismo camino necesita una ventana negativa de altura $y>19r-32$ y al menos 25 pasos positivos con las pérdidas allí indicadas. Los dos recuentos pueden solaparse.

## 2. Demostración de (A)

Conservamos la coordenada $J(A,B)=A+F_r(B)$, las pérdidas $X,Y$ multiplicadas por cuatro y el área $E(u)$ del apartado 3 de la cuarta nota. En particular los pasos no positivos tienen $X=Y=0$.

### Aumento del coste imputable a un paso positivo

Esta vez usamos en **todos** los pasos con $m\ge1$
$$
X+Y+52[\Delta D]_+\le122m.                                     \tag{C}
$$
Para comprobarlo se escribe $a=q-w,\ b=q-p$. La suma $X+Y$ está acotada por
$$
\max(22[-a-b]_+,\ 4\max(a,b),\ 4\max(a,b)-26\min(a,b)).
$$
En efecto se suman $\max(0,4a-8b,4a-26b)$ y su reflejo según los signos de $a,b$. Sustituyendo $p+w=27+m-q$, $p,w\ge1$, $\Delta D=m-3(q-9)$ basta usar
$$
q\ge7,\quad m=1\Rightarrow q\ge12,\qquad
q=7,8,9,10\ \Longrightarrow\ m\ge79,19,8,4\ \text{respectivamente}.
$$
Las cuatro cotas proceden de las parejas como en la cuarta nota. `Center.low` y `Center.allSteps` verifican (C). En particular se ha conservado el coste íntegro de desplazamientos grandes.

### Reserva superior en los extremos negativos

En la entrada de un paso negativo, $s=S/r\le25/3$ y $2x\le15r-21$ por `Seams.peak` y `Seams.coordinate`. Ponemos
$$
b_-(s)=[s-15/2]_+,\qquad j_-(s)=s+11b_-(s)/2,\qquad
C_-(s)=(27/2-s+b_-(s)/2)/6 .
$$
Se cumple $L/r\ge b_-(s)$ y por tanto $J(x,L)/r\ge j_-(s)$. Si $D\ge0$,
$$
\rho_i\ge r C_-(s)-13/4 .
$$
En efecto $b_-\le5/6$, así que $r(1-b_-)\ge9$ y también la forma de $\ell$ que solo depende de $S$ alcanza la cota. Si $D<0$ basta $\rho_i\ge10r/12$, usando también $2z\le15r-21$ y $L<z$. Véanse `Center.cut` y `Center.entrance`.

En este dominio más pequeño, la nueva comparación de áreas es
$$
E(u)+13/100\le\min_{0\le s\le25/3}\left(C_-(s)+\frac{2[j_-(s)-u]_+}{61}\right),\qquad 0\le u\le155/12 . \tag{D}
$$
Los vértices $(j_-,C_-)$ son $(0,9/4),(15/2,1),(155/12,67/72)$. La verificación exacta por monotonía de la cuarta nota da 26 intervalos en `moving.py`.

### Suma sin términos interiores pendientes

Tomamos $I=\sum_{B_-}X,\ I'=\sum_{B_-}Y$, $u=\min(155/12,[4J_i-I]_+/(4r))$ y $v$ análogo desde el otro extremo. Con las dos densidades del apartado 3 de la cuarta nota formamos $f$. Por (C), $122\cdot11/26\le52$ y los pasos no positivos se obtiene en cualquier ventana
$$
122\Delta f+X+Y\le122m.
$$
Por (D), si $D_i\ge0$,
$$
f(D_i)-I/122\le 44/13+r C_-(s)-13r/100.
$$
Para $D_i<0$ el lado izquierdo es no positivo. La constante $475/52=13/4+5/2+44/13$ y $D_i\le(15r-21)/2$ dan
$$
D_i+K(f(D_i)-I/122+G_r)\le3r\rho_i .
$$
La desigualdad reflejada y el telescopado prueban (A). `Core.lean` formaliza la suma para los perfiles con la pendiente y cobertura indicadas y la conversión de los extremos. La verificación de (D) y la construcción del perfil se dan en aritmética racional y en papel.

### Inecuación que queda en los flancos

Para $m\ge0$ se usa
$$
12\Delta\rho\le \max(2(m+25-q),m+24,2m+51-3q)\le4m+24 .
$$
Esto y $q\le m+25$ implican $H\le24r+192$. Para $m\ge4$ el mismo cálculo da $H=0$. Para $m=3$, $q\ge11$ por `Center.low`. Si $q\le18$ se tiene $12\Delta\rho\le34$ y si $q>18$ se tiene $12\Delta\rho\le27$. De nuevo $H=0$. Las desigualdades de los flancos y la deducción de (B) a partir de (A) se comprueban en `Flanks.lean`.

También se puede evitar la parte positiva al sumar. En particular bastaría demostrar
$$
\sum_{\rm flancos}(\Delta\rho-c)\le\frac{2K}{3r}G_r .
$$
Esta última condición es solo suficiente. El centro puede entregar un margen mayor que el estimado en (A).

## 3. Umbral móvil y localización de las pérdidas

Ahora $r\ge500$. Consideremos $B_0$ desde el primer paso con $m\le0$ hasta el último de ellos. Estos extremos pueden ser de suma 27. Escribimos
$$
T_{74}=[X+Y+32[\Delta D]_+-74[m]_+]_+,\qquad
M'_r=r/40-4-11/3-121/26 .
$$
Mostraremos
$$
\rho_i+\sum_{B_0} c+\rho_f\ge
\frac{K}{3r}\left(2M'_r-\frac1{74}\sum_{B_0} T_{74}\right).       \tag{E}
$$
A diferencia del $T$ de la cuarta nota, $T_{74}$ se anula incluso en $(14,13,1)$. En particular (E) paga el ejemplo explícito de 3550 capas que incumplía la condición suficiente (11) de aquella nota.

### Una actualización garantizada en cada paso negativo

Usaremos $\gamma=32/5,\ \kappa=11/26$. En un paso negativo con $D>11$ ponemos $e=-m,\ a=q-w,\ b=q-p,\ h=2q-27,\ Z=\min(z,L+11)/r$. Se tiene
$$
J(R,z)\ge J(x,L)+\gamma e,\qquad
J^\sharp=x+F_r(rZ)\ge J(x,L)+\gamma e.                         \tag{F}
$$
Para probarlo, $z/r\le wh/(h+e)$. Si $2p<q$, también
$$
\frac zr\le \frac{ph}{q-2p}+
\frac{[b(b-11)-p(q-9)]_+}{500(q-2p)}.
$$
La segunda desigualdad sigue de $x>L+11=z-b+11$ y $bx\le p(z+hr+9-q)$. Sea $\tau$ la menor de las pendientes de $F_r$ hasta esta cota para $z$, usando el mínimo de ambas cuando proceda. Se comprueba $\min(\tau b-a,\tau\min(b,11))\ge\gamma e$ en las 286 etiquetas de la cuarta nota. Es el cálculo `check_drift` de `moving.py`. Esto prueba (F).

La proyección geométrica del apartado 3 de la cuarta nota sigue valiendo con el nuevo $Z$, desplazamiento 11 y cualquier umbral de elegibilidad menor o igual que $J^\sharp/r$. En particular todo punto de la parte positiva de $(D'-11,D-11]$, dividido por $r$, está en la base del rectángulo de la etiqueta. La anchura máxima de todos los rectángulos es $27/4$.

### Integración desde fuera hacia dentro

Tomemos primero un valor inicial $u\ge0$. En $s\ge7$ definamos $P_u(s)=0$. Recorremos los 21 intervalos consecutivos de longitud $1/3$ desde $7$ hasta cero, en orden decreciente. Si $[l,h]$ es el siguiente, definimos para $l\le s\le h$
$$
P_u(s)=P_u(h)+\int_s^h g_{u+\gamma P_u(h)}(t)\,dt.                \tag{G}
$$
Aquí $g$ es la densidad de rectángulos de la cuarta nota. $P_u$ es no creciente en $s$, de pendiente absoluta a lo sumo $\kappa$. El umbral crece con la masa que ya se ha usado. No se necesita monotonía en el parámetro inicial $u$.

Para aplicar (G) a un camino, sea $u_0=(4J_i-I)/(4r)$ con $I=\sum X$. Si $u_0\ge0$, se puede elegir **cualquier** $0\le u\le\min(u_0,37/2)$. A lo largo del camino ponemos $d=[D-11]_+$ y llevamos la suma parcial $A$, inicialmente cero. Un paso negativo aporta $k(d-d')$ con $k=e/(3(q-9)+e)$, y cualquier otro aporta $-\kappa[d'-d]_+$. Denotemos por $I_{\rm futuro}$ la suma de $X$ que aún falta recorrer. En todo corte se cumple
$$
ru+\gamma A\le J-I_{\rm futuro}/4,\qquad A\le rP_u(d/r).         \tag{H}
$$
La primera desigualdad se mantiene por (F), por (4) de la cuarta nota en los demás pasos no positivos y por la definición de $X$ en los positivos. La segunda se mantiene por la cota de pendiente cuando $d$ crece y por monotonía cuando disminuye sin cobro. Supongamos que falla tras un paso negativo con $d>0$. Entonces, por (F),
$$
J^\sharp\ge ru+\gamma A'>r(u+\gamma P_u(d'/r)).
$$
En cada subintervalo de (G) que se atraviesa entre $d/r$ y $d'/r$, el umbral usado es a lo sumo $u+\gamma P_u(d'/r)$. El rectángulo de este paso da densidad al menos $k$ en todo lo recorrido. Se deduce $r(P_u(d'/r)-P_u(d/r))\ge k(d-d')$, contradicción. Este es el argumento de comparación de `Moving.hit`. Si $u_0<0$ se usa en su lugar la densidad fija $g_0$ y la cota estática $E(0)$.

Aplicamos lo mismo al camino reflejado y a $[-D-11]_+$. Entre $-11$ y $11$ basta la densidad $\kappa$. En concreto, las tres coordenadas $[D-11]_+$, $\min(11,\max(-11,D))$ y $-[-D-11]_+$ son no decrecientes y suman $D$. Los incrementos positivos también se suman. Las partes de los pasos negativos situadas en el intervalo central, menos $\kappa$ por cada incremento de esa coordenada, cuestan en conjunto a lo sumo $22\kappa=2\cdot121/26$. Así
$$
\sum_{m<0} e-\kappa\sum[\Delta D]_+
\le rE_{\rm izq}+rE_{\rm der}+2\cdot121/26,                    \tag{I}
$$
donde cada $E$ es $P_u(0)$ o el valor estático antes indicado.

### Cómo se elige el umbral inicial

Usamos $j,C$ de la cuarta nota y
$$
W_{74}(v)=\min_{0\le s\le13}\left(C(s)+\frac{2[j(s)-v]_+}{37}\right).
$$
Se verifica $E(0)+1/40\le W_{74}(0)$ para el caso $u_0<0$. Para el resto, en `moving.py` se cubre $[0,37/2]$ con 39 intervalos $[l,h]$ que cumplen
$$
P_l(0)+1/40\le W_{74}(h).
$$
Se elige el intervalo que contiene $\min(u_0,37/2)$ **y se usa su extremo izquierdo como $u$**. Es válido en (H), y $W_{74}$ es no creciente. En cualquier orientación esto da $rE_{\rm izq}\le r C(s)-r/40+I/74$.

En efecto, la cota $L/r\ge b(s)$ de la cuarta nota también vale para $x/r$. Si $x\ge L$ ya está probado. Para $x<L$, sea $a=q-w$. Por (2), $qL\le w(S+(2q-27)r+9-p)-q(q-p)\le w(S+(2q-27)r)$, pues $w\le q$ y $9\le q$. Además $L\le z\le wr$. Se repite la prueba de `Drift.line` con $L$ como coordenada mayor y $w$ en lugar de $p$. Se concluye $\rho_i\ge rC(s)-4$ en ambas orientaciones. También $D_i\le11r$. La misma reserva se aplica en el extremo reflejado.

Para concluir, $74\kappa\le32$ y (5) con los coeficientes nuevos implican
$$
\sum_{B_0}m\ge -rE_{\rm izq}-rE_{\rm der}-2\cdot121/26+
(I+I'-\sum T_{74})/74 .
$$
Sumando con $3rc=Km+\Delta D$ y las dos reservas se obtiene (E), como en el apartado 5 de la cuarta nota. En particular $M'_r>0$ para $r\ge500$.

### Ubicación de las pérdidas

Por la misma cota elemental de $X+Y$ del apartado 2, se tiene $T_{74}\le112$. Si $T_{74}>0$ se cumple uno de los siguientes casos, con $j=\min(p,w)$.

| $q$ | $m$ | $j$ |
|---|---|---|
| 12 | 1 | $\le2$ |
| 11 | 2 | $\le2$ |
| 10 | 4 a 5 | $\le2$ |
| 9 | 8 a 14 | $\le4$ |
| 8 | 19 a 23 | $\le3$ |

Para verlo, la cota lineal necesaria es $74m<26m+702-48q-30j+32[m-3(q-9)]_+$. Las cotas inferiores de $m$ anteriores dan los cinco casos. Tras reflejar si hace falta, $w=j$. Poniendo $U=x+z$, se tiene
$$
qU\le(p+w)(U+(2q-27)r+9-q),\qquad qz\le j(U+(2q-27)r+9-q).
$$
En las cinco filas basta usar $p+w\le16,18,22,32,42$ respectivamente. Resulta
$$
S,S'>12r,\qquad D,D'\ge9r-12.
$$
En la orientación opuesta ambas diferencias cambian de signo. `Exteriors.lean` verifica las categorías y la separación. En particular ningún paso de pérdida puede estar pegado a uno negativo, ya que este último exige $S,S'<25r/3$. El control de $q=13$ y la comparación (G) se aprovechan sin presuponer que los patrones cambien monótonamente.

## 4. Los dos criterios pueden fallar juntos en una palabra admisible

¿Basta la cota uniforme (A) para cubrir los flancos si se conserva su coste con signo? La respuesta es negativa, incluso en una palabra que supera el presupuesto de perfiles del apartado 6 de la cuarta nota.

En `junction.py` se fija $r=4000$ y $(x,L)=(42800,3200)$. Usamos los siguientes bloques $(p,q,w;n)$, cada uno repetido $4n$ veces.

$
\begin{array}{rrrr}
(14,13,1;250)&(13,14,1;45)&(9,16,1;15)&(10,15,2;69)\\
(8,16,2;45)&(9,15,3;27)&(8,15,3;34)&(7,16,3;29)\\
(7,15,4;40)&(6,16,4;31)&(5,16,4;5)&(5,16,5;60)\\
(4,16,6;60)&&&
\end{array}
$

Como en la cuarta nota se empieza la palabra con $2d,L$, se añaden $x,y,z$ en cada paso y se concluye con $R,2d$. El control exacto comprueba los 8524 contactos cíclicos y las dos marcas de todos los pasos indicados. El primer negativo arranca en $(28460,2380)$ y el camino acaba en $(8488,16524)$. Se obtienen a la vez los hechos siguientes.

- $D$ decrece estrictamente en todos los pasos. Los intervalos negativos tienen interiores disjuntos y la suma de sus déficits es 1296. La menor $y$ negativa es 77160. Incluso para este solo camino un perfil no decreciente que atienda esos intervalos requiere oscilación al menos 1296, frente a $C_r^*=64743603/83993$ de la cuarta nota.
- Los pasos negativos extremos tienen déficit uno y hay pasos intermedios de déficit dos. El flanco izquierdo pierde $153547/120$ con signo. El derecho está vacío. El margen de (A) es solo $1634633/1600$. También son insuficientes por sí solos los márgenes de (10) de la cuarta nota y (E) de esta adenda. En este ejemplo $B_0=B_-$.
- El coste del camino es $-2999/25$, pero al sumar sus dos reservas queda $1991237/300>0$. El excedente de la palabra entera es 315492.

El ejemplo obliga a conservar información sobre los extremos concretos. No demuestra que el precio dependiente del estado sea insuficiente si se usa la integral real de cada lado, en vez de sustituir ambos lados por el mismo margen uniforme.

## 5. Alcance y reproducción

Las cuentas escalares parten del mismo criterio de cinco capas y del mismo reparto que la cuarta nota. (A) y (E) son demostraciones en papel con lemas de Lean y cotas finitas racionales en Python. En especial `Center.interior` requiere un perfil que satisface las hipótesis descritas y `Moving.hit` requiere la cota de masa local obtenida de los rectángulos. `moving.py` usa solo aritmética racional, las desigualdades de etiquetas y `transport.py`. La comparación de áreas y la formación del perfil desde los rectángulos no se han mecanizado en Lean. No se repiten las certificaciones de v29. Para $t=10$ se mantiene el control negativo de la cuarta nota. Por ejemplo, la primera etiqueta interior $(11,17,1)$ de ese periodo tiene $m=-1$ para $t=10$, mientras que la familia de rectángulos con $q=17,e=1$ de $t=9$ exige $p+w=9$. El control también conserva los costes externos e internos de $154/16$ y $-234/16$ calculados en la segunda nota. No hay paso de un multiplicador al otro por monotonía.

Con Lean 4.37.1 y Python 3 en el `PATH`, ejecutar `sh reproduce5.sh` y `sha256sum -c SHA256SUMS`. El script reproduce primero la cuarta nota y comprueba los cinco módulos nuevos, `Center`, `Core`, `Moving`, `Flanks` y `Exteriors`, y las cotas de `moving.py`. Termina con el control de `junction.py`. La auditoría adicional consulta 20 declaraciones.

Sigue pendiente controlar los dos flancos cuando exceden (B) y las pérdidas exteriores o alejadas de (E). Una condición necesaria para un contraejemplo no lo construye. Tampoco se ha deducido el caso de los otros multiplicadores ni se ha probado la clasificación analítica completa.
