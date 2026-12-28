# Erdős 612(ii) · Una transferencia racional para todos los pasos marcados

**Ivaj · Novena nota analítica · Borrador para revisión.** Investigación, redacción y comprobaciones asistidas por IA. Se usan los resultados de Ivaj sobre palabras escalares, la [rama analítica hasta la quinta nota](https://github.com/Ivaj1/erdos-612-even-case/tree/ed495d04448cb62d0e5d95a28d214faa7f27920d/research/612-ii-analytic-notes), y las notas sexta, séptima y octava. En particular, el argumento de la octava nota para ternas centrales y los lemas anteriores sobre extremos son dependencias de esta prueba. El paquete incluye la octava nota y todas las fuentes Lean locales necesarias.

## Qué se demuestra

Para $t=9$ y **todo entero $r\ge16$** se obtiene una sola función racional por tramos que paga **todas las transiciones entre cortes marcados**, incluso con exceso lateral uno, con giros y con cualquier mezcla de sumas menores, iguales o mayores que 27. No se necesita una lista de planos ni una tabla de coeficientes. La función puede exceder el crédito disponible en los extremos abiertos.

* Queda pagada toda órbita cerrada de pasos marcados. Queda pagado también todo camino marcado cuyos dos cortes extremos cumplan
$$
\max(A,B)\le8r-14,\qquad A+B\le10r-20. \tag{1}
$$
En particular queda pagado, con esas reservas de extremo, **el tramo desde el primer paso de suma inferior a 27 hasta el último**, incluidos ambos. La quinta nota garantizaba esta última conclusión desde 71 con un control auxiliar finito. La prueba de aquí es uniforme desde 16.
* De una palabra deficitaria se extrae un intervalo **real de esa palabra**, entre dos cortes sin marca separados por pasos de tres. Conserva el coste de la entrada y salida y todo el superávit del tramo central. Al menos uno de los dos flancos incumple su pago. Orientado desde el exterior, tiene longitud $\ell$ en pasos, suma de excedentes enteros $J$, y cumple
$$
 0<\ell,\qquad 30\ell\le31r+47,\qquad 8J\le7r+29 .
$$
Empieza fuera de (1) y llega a la primera terna deficitaria con diferencia de anchuras **estrictamente positiva**.
* Se da un ejemplo admisible de 982 capas en $r=200$. Los dos flancos **juntos** requieren más del 69 % del superávit calculado en el centro, aun si en vez de las reservas mínimas se asignan los pagos reales de entrada y salida. Este mismo ejemplo, con las desigualdades de la octava nota, obstruye el pago separado por cualquier precio separable de la clase que se especifica en la sección 6.
* En $r=16$ un camino de 22 pasos satisface las desigualdades de pares y supera las reservas de los dos extremos en 548 unidades de la escala de esta nota. Siete ventanas incumplen alguna de las condiciones enteras que se detallan en la sección 7.

**Alcance.** Sigue abierta aquí la prueba puramente analítica de que todos los caminos que aparecen en una palabra admisible pueden pagarse globalmente. El nuevo resultado resuelve el transporte interior y la extracción cíclica. Queda por garantizar la compensación entre las dos pérdidas exteriores y el superávit interior. No se deduce la clasificación general, ni se sustituyen las verificaciones previas para los demás parámetros.

## 1. Reducción y unidades

Para enteros $r\ge2,\ t\ge1,\ d=t(3r-1)$, se estudia la cota eventual de diámetro $|V|/(rt)+C$ para grafos simples finitos conexos sin $K_{2r+1}$ de grado mínimo **igual** a $d$. Las constantes se fijan antes del grafo. Se cita la equivalencia previa con la ausencia de una palabra cíclica deficitaria, de periodo $n>0$, en los trabajos de Ivaj [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean). Las restricciones de tamaño adicionales de la extracción no son necesarias en dirección positiva. Una palabra admisible consta de anchuras enteras positivas $a_i$ y verifica
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le2r,
$$
$$
 a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
       +[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i,\qquad [v]_+=\max(0,v).
$$
Es deficitaria si $\sum a_i<rtn$. En adelante $t=9$, $r\ge16$, $N=r-1$, $K=3r-1$.

En la ventana $(L,x,y,z,R)$ sean $p,q,w$ los excesos de $x,y,z$, respectivamente. Se pasa de $(A,B)=(x,L)$ a $(A',B')=(R,z)=(x-a,L+b)$, donde
$$
 a=q-w,\quad b=q-p,\quad m=p+q+w-27,\quad c=rm+9-q.
$$
Con $D=A-B$ se tiene
$$
 D-D'=a+b=3(q-9)-m,\qquad 3c=Km+D'-D. \tag{2}
$$
Un corte $(A,B)$ está marcado si $A+B+9<14r$ y $A+B+\max(A,B)<d$. Un paso marcado une dos de esos cortes. Para cualquier ventana válida los pares dan
$$
 x+y+z=d+q,\qquad qx\le pH,\quad qz\le wH,\quad
 H=x+z+(2q-27)r+9-q=2rq-y>0.
$$
En los pasos marcados se tiene $q\ge7,\ x+z\le14r+q-11$, y $q\ge14$ cuando $m\le0$, por `Seams.sum_pair` y `minimum_cap`.

Medimos el coste como **$12c$**. En un camino de $(A,B)$ a $(U,V)$ las reservas son $R_0(A,B)$ y $R_0(V,U)$, con
$$
 L_2=\min(28r-18-2A-2B,\ 27r-9-A-B-\max(A,B)),\qquad
 R_0(A,B)=\max(r[L_2-30]_+,11r-12B).
$$
Se debe conservar el orden de los argumentos. El saldo garantizado del camino es
$$
 R_0(A,B)+12\sum c+R_0(V,U). \tag{3}
$$
Se justifica la aplicación a toda la palabra en la sección 4.

## 2. Fórmula y transferencia

Definimos
$$
 d_X=15N+4X+8,\qquad
 f(X)=-X-\frac{475N^2}{d_X}+4[X-8N]_+,\qquad
 P(A,B)=4(A-B)+\frac K4(f(A)-f(B)). \tag{4}
$$
Para **todo paso marcado**,
$$
 \boxed{P(R,z)-P(x,L)\le12c.} \tag{5}
$$
La corrección en $8N$ aumenta la pendiente donde puede retroceder la segunda coordenada en un paso de coste entero pequeño. Por (2), basta
$$
 16m+J(x,a)+J(z,b)\ge0,\qquad J(x,a)=f(x)-f(x-a). \tag{6}
$$
Se puede comprobar la prueba entera con `Elastic`, `Arms`, `Travel` y `Packet`. Lean elimina denominadores mediante un entero común positivo $M$, de modo que `T` vale $4MP$ y `f` vale $Mf$. Se prueba que $M$ existe por inducción sobre un intervalo finito de anchuras, sin calcularlo. El precio es antisimétrico.

**Cotas elementales.** Para $a\ge0$ y $x,x-a\ge1$,
$$
 -a/2\le J(x,a)\le8a,\qquad
 x-a\ge8N\ \Longrightarrow\ J(x,a)\ge3a,\qquad
 x\ge9N,\ a\le24\ \Longrightarrow\ 2J(x,a)\ge3a.
$$
En efecto, con $v=[x-8N]_+-[x-a-8N]_+$,
$$
 J(x,a)=a\left(\frac{1900N^2}{d_xd_{x-a}}-1\right)+4v .
$$
Si $x\le10N$ el producto es a lo sumo $3136N^2$, y si $x>10N$ vale $8v\ge a$. Para la cota superior el producto es al menos $225N^2$, y al menos $705N^2$ si $x>8N$. En el último supuesto de la fórmula de cotas, $8v\ge5a$ porque $N\ge15$. Para saltos de cualquier signo resulta
$$
 2J(x,a)\ge-\lambda(a),\qquad \lambda(a)=\max(a,-16a).
$$
Por tanto (6) se cumple salvo, a lo sumo, si $\lambda(a)+\lambda(b)>32m$. En lo que sigue suponemos esa desigualdad estricta.

**Centro de exceso al menos 13.** Las desigualdades lineales y `minimum_cap` dan $q\ge14,\ m\le1,\ a,b\ge0$. Si $x,z\le9N$, el lema racional de la octava nota da (6) sin los términos $4v$. Estos son no negativos. La prueba usada aquí es `Balance.inside`, incluida con `Ridge`, `Secant`, `SmallJump` e `Inner` en el paquete. Si $x\ge9N$, entonces $m\ge0$ por $3(x+z)\le25r-35$ cuando $m<0$. Además $p\ge5$ por $qx\le2rpq$ y $9N>8r$. De $q+p+w\le28,\ q\ge14$ y $p\ge5$ siguen $a\le24,\ b\le3a$. Bastan $2J(x,a)\ge3a$ y $2J(z,b)\ge-b$. Se usa el reflejo si $z\ge9N$.

**Centro de exceso a lo sumo 12.** Reflejamos para tener $w\le p$. Usando $q(x+z)\le(p+w)H$ y $x+z\le14r+q-11$ se obtienen, para $q=7,8,9,10,11,12$, los respectivos mínimos suficientes $40,38,26,21,18,16$ de $p+w$. La condición estricta sobre $\lambda$ deja solo
$$
 \begin{aligned}
 &q=9,\ p+w\le26,\ w\le1,\qquad
 q=10,\ p+w\le23,\ w\le3,\\
 &q=11,\ p+w\le20,\ w\le3,\qquad
 q=12,\ p+w\le17,\ w\le2 .
 \end{aligned}
$$
Si $s,h$ son esas cotas de $p+w,w$, se usan $q(x+z)\le sH,\ qz\le hH$. En cada una de las cuatro alternativas implican $R=x-a\ge8N$. Además $a\ge0$ y $\lambda(b)\le32m+6a$. Así, $2J(x,a)\ge6a$ paga la diferencia. Esto concluye (5). El único uso del redondeo en la hipótesis del paso fue la obtención previa de los pares. No se ha introducido un límite al tamaño de $m$.

## 3. Reserva uniforme de la región interior

Para los cortes de (1),
$$
 -R_0(B,A)\le P(A,B)\le R_0(A,B). \tag{7}
$$
En efecto, basta la cota superior. En la escala $4P$ se compara $16(A-B)+K(f(A)-f(B))$ con $4r(L_2-30)$. En el dominio considerado el término $[X-8N]_+$ de (4) desaparece. Se usan
$$
 f(A)\le2-18N,\quad
 f(B)\ge-26N\quad(B\ge N),\qquad
 f(B)\ge3(B-1)-1-\frac{475N^2}{15N+12}\quad(B\le N).
$$
La primera se obtiene completando el cuadrado $(2d_A-87N)^2$. La segunda usa $(B-N)(85N-4B)\ge0$ y la tercera la secante desde uno con $d_1d_B\le320N^2$.

Con $B\ge N$ se tiene $L_2-30\ge8N$, $A-B\le7N$ y basta $8N^2-102N-4\ge0$. Con $B<N$ se tiene $L_2-30\ge11N-1-2(B-1)$. Las cotas anteriores dejan el caso extremo $A=8N-6,\ B=1$. Después de multiplicar por $15N+12$ la diferencia a favor de la reserva se acota inferiormente por
$$
 45v^3+1336v^2+10503v+10044,\qquad v=N-15 .
$$
Véanse los teoremas `budget` y `bound` de los archivos `Cradle` y `Packet`, en el espacio de nombres `E612.Spine`.

Si $m<0$ en un paso marcado, la cota `Balance.outer` de la octava nota da $2x,2z\le15r-21$ y `Seams.peak` da $3(x+z)\le25r-35$. Como $L\le z,\ R\le x$, ambos cortes cumplen (1), incluido $r=16$. Este es `seedBand`. Sumando (5) se obtiene $P_{\rm fin}-P_{\rm inicio}\le12\sum c$ en cualquier cadena. Con (7) se concluye la no negatividad de (3) cuando los dos extremos cumplen (1), por `travel` y `paired`. Si el camino cierra, la suma de costes es no negativa sin ninguna condición adicional en el corte.

## 4. Del ciclo al intervalo real

El uso de (4) como precio global acotado sería incorrecto. Para aislar los extremos abiertos se vuelve al reparto de las medias aristas de Ivaj. Para una capa de anchura $x$, exceso $p$ y vecino de anchura $y$ ponemos
$$
 g=1-\frac{x}{rp},\qquad H(x,p;y)=pg^2+\frac{2(x+y)-d}{r}g,\qquad
 \alpha=\frac{1+1/r}{6r}.
$$
Sea $e_i$ la suma de las dos medias aristas entre $i,i+1$. Las dos medias aristas propias de una capa suman $U_i=2(1+1/r)(u_i-a_i/r)$. Por periodicidad
$$
 \sum e_i=\sum U_i=2(1+1/r)(3-1/r)(\sum a_i-9rn).
$$
Se dice que $i$ está marcado cuando lo está $(a_{i+1},a_i)$. No puede haber simultáneamente otras marcas en $i+1,i+2$.

Para el salto de $i$ a $i+3$ definimos su asignación $b_i$ como sigue.

* Si los dos cortes están marcados tomamos las dos medias aristas propias de cada una de las capas $i+1,i+2,i+3$. Su valor es $12\alpha c$.
* Si solo está marcado el final tomamos $e_{i+1}/2$, la media arista de $i+2$ hacia $i+3$, y $U_{i+3}$. Se obtiene al menos $\alpha R_0(a_{i+4},a_{i+3})$. Con solo el inicio marcado se refleja el salto y la reserva es $\alpha R_0(a_i,a_{i+1})$.
* Sin marcas tomamos cero.

Por `Ledger.cover` las asignaciones a una misma arista no exceden su coste. La cota en los extremos es `Charges.spare`. Por tanto $\sum b_i\le\sum e_i$. Los pagos individuales en esta comparación pueden tener signo negativo. El desarrollo de las cuatro alternativas y la suma están en `Actual`.

Si la palabra fuese deficitaria habría un recorrido de $n$ saltos de tres con suma de $b_i$ negativa. Basta sumar todos los recorridos posibles desde los $n$ índices, obteniendo $n\sum b_i$. Si todas sus posiciones estuvieran marcadas, (5) y la periodicidad de (4) darían una contradicción. Se rota hasta un índice sin marca y se toma un subrecorrido de suma negativa de longitud mínima entre índices sin marca. No puede tener longitud uno. Tiene una entrada, $k$ pasos entre cortes marcados y una salida, con $k+2\le n$. No se exige coprimalidad con tres. La suma real de las asignaciones del subrecorrido es negativa y (3) es negativa. Los módulos `Strides`, `Hinge` e `Island` prueban esta extracción.

Si sus $k$ pasos tienen $m\ge0$, `Mixed.compensation` ya da (3) no negativa, usando los contactos laterales de los pasos con $m=0$ cuando $16\le r\le27$. Quedan así bien definidos el primer y el último paso con $m<0$. Se separa el camino como $L,C,R$, donde $C$ los incluye y $L,R$ solo contienen $m\ge0$. Denotemos los cuatro cortes, en orden físico, por $X,Y,Z,W$, y la inversión de las coordenadas por $X^*$. Valen
$$
\begin{aligned}
 B_L &= R_0(X)+12\sum_Lc-P(Y),\\
 G_C &= 12\sum_Cc+P(Y)-P(Z),\\
 B_R &= R_0(W^*)+12\sum_Rc+P(Z).
\end{aligned}
$$
Aquí $R_0(X)$ abrevia $R_0(A,B)$ si $X=(A,B)$. Tenemos
$$
 \boxed{G_C\ge0,\qquad B_L+G_C+B_R\le-1.} \tag{8}
$$
La segunda desigualdad sigue de la identidad exacta con (3) y su integridad. Las mismas fórmulas admiten sustituir las reservas de los extremos por $b_i/\alpha$ de entrada y salida, con suma estrictamente negativa en lugar de la cota entera. Los dos cortes $Y,Z$ cumplen (1). El centro, con reservas propias, está pagado. Esas reservas no se agregan a (8). El teorema `whole` de `Lobes` comprueba la identidad sin contar dos veces ningún pago. El nombre Lean `lossL` designa $4MB_L$, negativo si el flanco falla, y de modo análogo `lossR`. El teorema `enough` de `Crossing` da una condición suficiente mediante $B_L+B_R\ge0$ en todos los intervalos de la forma extraída. La sección 6 muestra por qué se necesita aprovechar $G_C$ para ir más lejos.

## 5. Orientación, coste y longitud de un flanco fallido

Orientemos un flanco desde el exterior, invirtiendo el orden y permutando las coordenadas para el flanco derecho. Sean $(A,B)$ el primer corte y $(X,Y)$ el último, $D_0=A-B,\ D_1=X-Y$, $J=\sum m$ y $\ell$ su longitud. El último corte cumple (1). El saldo es
$$
 B_*=R_0(A,B)+4(KJ-D_0)-\frac K4(f(X)-f(Y)). \tag{9}
$$
Si falla, el primer corte queda fuera de (1) por (5) y (7). En particular $\ell>0$.

La primera parte de (9) es siempre no negativa,
$$
 R_0(A,B)+4(KJ-D_0)\ge0. \tag{10}
$$
Para $r\ge28$, el precio de `Mixed.large` es el recorte de $32D$ a módulo $3r[27r-38-2S]_+$, con $S$ la suma de las dos anchuras. En (1) este recorte es inactivo. Usando `priceSize` en el primer corte se obtiene (10).

Para $16\le r\le27$ se aplica `Mixed.advance` al saldo $4D_0-R_0(A,B)$ descontando $4Km$ en cada paso. Si al final quedase un valor $H>0$, sería `Safe`. La alternativa `highExit` contradice $X\le8r-14$. La otra exige un entero $j\ge0$ con
$$
 H+4Kj\le54r,\qquad H\le36(X+Y)-432r+608+316j.
$$
La primera da $j\le4$ y la segunda implica $H\le-72r+1152\le0$. Esto prueba (10).

Por consiguiente $B_*<0$ implica $f(X)>f(Y)$. Con (1) se tiene $d_Xd_Y\le(35N)^2<1900N^2$, por la cota de la suma. Así $D_1>0$. Además
$$
 16J-74<f(X)-f(Y)\le14N,\qquad
 7(f(X)-f(Y))\le32N+16D_1.
$$
La primera cota inferior usa $16D_0\le74K$ y $R_0\ge0$. La superior sale de las cotas de la sección 3. La segunda desigualdad usa $d_Xd_Y\ge15N(15N+4D_1)$ y
$$
 7200N^2-6205ND_1+1380D_1^2\ge0
$$
por discriminante negativo. Se deducen $8J\le7r+29$ y $7J-D_1\le2r+30$.

Cada paso con $m\ge0$ tiene $D-D'\ge15-7m$ por (2). Para $m=0,1,2,3$ bastan respectivamente $q\ge14,12,11,8$, y desde cuatro basta $q\ge7$. Sumando, $15\ell\le D_0-D_1+7J\le D_0+2r+30$. Como $2D_0\le27r-13$, queda
$$
 \boxed{30\ell\le31r+47.}
$$
Los resultados `anchor`, `shortSide`, `lengthL` y `lengthR` prueban estos hechos para los dos sentidos de recorrido. Por `Spine.fromChecks`, desde la ecuación de las ternas, los contactos y la periodicidad, toda palabra deficitaria tiene un intervalo real que cumple simultáneamente (8) y las restricciones del flanco fallido. La afirmación incluye la existencia del centro de (8) con sus dos extremos pagados.

## 6. Por qué se debe conservar el superávit del centro

Se usa una palabra completa en $r=200,d=5391$. Empieza con $a_0=12$ y el corte $(2690,12)$. Para cada fila $(h,p,q,w)$ de la siguiente lista aplicamos $h$ veces la regla de concatenación que añade $x,y=d+p-x-L,z=L+q-p$ y cambia el corte a $(x+w-q,z)$. Se empieza con $x=2690,L=12$.

```text
81 13 14  1
16 12 14  1
 3 10 15  1
 2  9 16  1
 1  8 17  1
 2  8 18  1
 9 11 14  2
 1  8 16  2
 7  9 15  2
 4  8 16  2
 1  7 17  2
10  8 15  3
 3  7 16  3
11  7 15  4
 1  6 16  4
 4  6 15  5
 2  5 16  4
 4  6 15  5
 1  5 16  5
```

Se llega al corte $(616,602)$. Se añaden $616,4177$ y se refleja la lista omitiendo ambos extremos. El paso de reflexión tiene excesos $(4,18,4)$. El cierre en 12 es válido porque $2\cdot2690+12=d+1$. En todos los pares vecinos la suma de techos es a lo sumo 400, condición suficiente para los dos contactos simultáneos. La palabra tiene **982 capas y masa $982\cdot1800+13$**. No es deficitaria.

Los únicos cortes marcados se encuentran en los índices $3,6,\ldots,978$. El primer y el último paso con $m<0$ empiezan en $291$ y $687$. Hay 96 pasos en cada flanco. El centro, de 133 pasos, consta solo de valores $m\in\{-2,-1,0\}$, con 111 estrictamente negativos. El flanco izquierdo llega al corte $(1429,125)$ y el derecho a su reflejo en el sentido físico. Cada flanco aporta $186240$ en coste y el centro aporta $-285972$. La reserva de cada extremo es 2044 y (3) es $90596>0$.

El pago real por extremo calculado mediante las medias aristas es
$$
 E_0=\frac{2001869}{871},
 \qquad P(1429,125)=\frac{8911120359454}{30420537}.
$$
Con los pagos reales, los dos saldos de flanco valen cada uno $E_0+186240-P(1429,125)<0$. Si se conserva solo una fracción $\eta$ de $G_C$, el pago requiere
$$
 \eta\ \ge\
 \frac{2(P(1429,125)-186240-E_0)}{2P(1429,125)-285972}
 =\frac{2766019276824301}{3972987636151612}>0.69 .
$$
La conclusión se refiere a (4) y a esta manera de descomponer el saldo.

**Obstrucción más general.** Si se usa $P_F(A,B)=4(A-B)+4K(F(A)-F(B))$, el pago interior requiere
$$
 F(x)-F(x-q+w)+F(z)-F(z-q+p)\ge27-q-p-w .
$$
Basta exigirlo en las series concretas de la sección 5 de la octava nota. Allí se demostró $F(1429)-F(125)\ge80$. Todas las ventanas usadas en esas series están marcadas en los dos extremos, tienen $q$ entre 14 y 17 y cumplen la condición suficiente de los techos. Por tanto, en el ejemplo nuevo,
$$
 E_0+186240-P_F(1429,125)\le-\frac{7279507}{871}<0.
$$
Los dos flancos juntos fallan al omitir el centro incluso con esos pagos reales. Vale para cualquier función real $F$ que satisfaga las desigualdades indicadas, por la misma suma finita de la octava nota. En Lean, `eachSeparate` prueba la incompatibilidad bajo `InnerLaw` con escala entera positiva arbitraria. El contraejemplo no excluye dependencias conjuntas de $A,B$, ni una garantía inferior para el superávit en función de los dos flancos.

## 7. Límite de la relajación por pares en rango 16

Sea $r=16$ y el corte inicial $(186,3)$. Se usan estas etiquetas $(p,q,w)$ en orden.

```text
13 14  1     15 13  1     13 14  1     13 14  1
11 15  1     12 14  1     10 15  2      8 16  2
 7 16  3      7 15  4      6 15  5      5 15  6
 4 15  7      3 15  8      2 16  8      2 15 10
 1 14 12      1 14 13      1 14 13      1 14 13
 1 14 13      1 14 13
```

Todos los cortes están marcados y se cumplen los dos pares de cada paso y los pares entre pasos. El corte final es $(3,187)$. El coste es $-1092$ y las reservas de ambos extremos son 288 y 256. El saldo de (3) es **$-548$**. Es imposible que un precio acotado por estas reservas pague todos los pasos relajados por pares en este rango. No contradice (5), que no impone cota exterior.

Ya el quinto paso tiene $x=135,y=295,p=11,q=15$. El contacto en $x$ exigiría
$$
 135+295\le32\cdot15+(11-15)\left\lceil135/11\right\rceil=428 ,
$$
imposible. Hay fallos en las ventanas numeradas desde cero $4,5,8,10,11,13,16$. Este ensayo es un camino abierto. No se concluye que exista un ciclo deficitario ni siquiera en la relajación de pares.

## 8. Auditoría, reproducción y problema restante

El paquete autónomo contiene 44 módulos de la octava nota y 15 nuevos. El archivo `Audit10.lean` realiza 72 consultas de axiomas. Tres comprobaciones de ejemplo no usan axiomas y las otras 69 solo emplean `propext`, `Classical.choice` y `Quot.sound`. El núcleo de Lean comprueba las dos listas de etiquetas de los ejemplos y las identidades indicadas en `Witness.lean`. El ensamblaje por reflexión de las dos mitades y la identificación de todos los índices marcados en la palabra concreta se explican en papel y se comprueban de extremo a extremo en `controls10.py`. Se incluye el periodo negativo previo de Ivaj para $t=10,r=16$ con 79 capas y déficit uno como control independiente. Los ejemplos no son hipótesis del teorema. La prueba principal no usa optimizadores, una malla o un inventario de palabras. La equivalencia previa con los grafos queda citada fuera de este paquete.

Con Lean 4.37.1, Python 3 y una terminal POSIX, en el directorio descomprimido, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce10.sh
```

El script compila todos los módulos en un directorio temporal y compara las salidas con las referencias, sin red. La octava nota incluida se acompaña de su propio script de reproducción.

El objetivo abierto desde esta reducción es demostrar que el superávit $G_C$ alcanza al menos $-B_L-B_R$ para los tramos reales de (8), o identificar una compensación entre tramos si ese enunciado local resultase falso. La palabra de 982 capas invalida sustituir $G_C$ por cero, y el camino de 22 pasos invalida usar solo los pares con las reservas dadas en todo el rango. Falta además resolver por argumentos analíticos los otros parámetros no cubiertos por estas notas y justificar la clasificación completa, incluidas las excepciones del multiplicador diez. No se presupone monotonía entre multiplicadores. La [clasificación anterior de referencia](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md) y las certificaciones del proyecto global tienen un alcance distinto.
