# Erdős 612(ii) · Un precio de dos anchuras y una deuda de altura acotada

**Ivaj · Nota CVII.** Con asistencia de IA en investigación, programación, formalización y exposición. Se continúa el análisis de CIII–CVI. Esta entrega no usa los certificados de la clasificación por rangos.

[Guía de lectura y reproducción](../README.md) · [Auditoría](../AUDIT.md) · [CIII](../../notes-21-103/notes/103-criterio-alternante.md) · [CIV y CV](../../notes-104-105/README.md) · [CVI](106-reparto-local-y-diez-desde-130.md)

## Qué cambia

El teorema central elimina la elección de las funciones auxiliares de reparto de CVI. Fijados los enteros $r\ge2$, $t\ge1$ con $d=t(3r-1)<4r^2$, queda una sola incógnita, un precio entero $W(a,x)$ de dos anchuras con incrementos acotados por uno. Una regla explícita de propagación, definida en la sección 2, comprueba si el precio sirve. Solo se transmiten deudas positivas de altura a lo sumo
$$
 h=\lceil 3t/2\rceil .
$$
El límite se exige en la prueba del precio. Si se supera al aplicar la regla, el precio falla. Las obligaciones de propagación tienen cuatro anchuras y un único nivel de entrada. No hay que recorrer todas las particiones de los presupuestos de contacto.

En particular, con $\nu$ el número de intervalos disjuntos de CV, para $t=9,\ r\ge16$ y para $(r,t)=(12,10)$ se demuestra
$$
 \boxed{\left[\forall a\text{ de parejas},\quad rtN-\sum_i a_i\le\nu(a)\right]
 \iff \exists W\text{ suave con propagación válida}.}                  \tag{1}
$$
Aquí «suave» significa la desigualdad discreta (2). La altura es **14** en nueve y **15** en doce con diez. Una versión equivalente permite dar directamente catorce o quince umbrales por par de anchuras. Su suficiencia es local, sin cuantificar sobre recorridos ni longitudes. En CVI las cotas brutas eran 106 y 136 valores adicionales, con una cota de magnitud que depende de $r$.

**Alcance.** Falta una construcción analítica uniforme de $W$ para los dos casos prioritarios sin presuponer el signo. La equivalencia por sí sola no establece ese signo. La equivalencia incluye el ensamblaje de todos los empalmes y ciclos en Lean. No se ha deducido la clasificación analítica. También se prueba que permitir únicamente deuda cero falla en $t=9$ para $r=16$ y todos los $r\ge22$, y en $(12,10)$. El fallo se refiere al criterio sin transporte. Las sucesiones usadas para demostrarlo no son contraejemplos al problema de grafos.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Notación y datos del corte

Sean enteros $r\ge2,t\ge1$. La palabra periódica consta de anchuras $1\le a_i\le2d$ con excesos $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$. Una capa $X=(x,p,k)$ tiene anchura $x$, exceso $p$ y conteo $k=\lceil x/p\rceil\le2r$. Es baja para $k\le r$ y alta en otro caso. Sean
$$
 s_X=kp-x,\qquad l_X=x-(k-1)p,\qquad
 \tau_X(Y)=[y-(2r-k)q]_+,\quad Y=(y,q,m).
$$
Se exige en cada centro que la suma de ambos cobros $\tau$ no supere $s_X$, contando los vecinos con multiplicidad. No hay altas consecutivas. El coste de una capa es $x-rt$ y hay déficit si el coste de la vuelta es negativo.

En las palabras de parejas cada cobro se exige por separado y los conteos vecinos suman a lo sumo $2r+1$. En el centro $X$ de conteo $k$ con excesos vecinos $u,v$ se pone $C=2r-k$ y $E=d-(k-1)p-C(u+v)$. Si $E>0$ se marca el intervalo de cinco centrado en $X$. Si $E>C$ se añaden los dos subintervalos de cuatro y si $E>2C$ también el interior de tres. En $\nu$ se maximiza el número de marcas disjuntas contenidas en un periodo de origen libre de la prolongación periódica. Para $r\ge3,\ t\le r+2$ se usa el teorema `Birch.pack` de CV, que identifica la izquierda de (1) con la ausencia de una palabra de contactos completos con déficit.

Una terna $(a,X,b)$ significa que $a,b$ son anchuras admisibles, $X$ es una capa y $a+x+b=d+p$. En una pieza se añaden presupuestos $i,j\ge0$, $i+j\le s_X$, con la condición adicional $i\ge a,\ j\ge b$ si $k=2r$. Recordamos la ordenación escalar de las caras de CVI. Sean
$$
 \alpha(x,k)=\begin{cases}x&k=1,\\1+((x-1)\bmod(k-1))&k>1,\end{cases}
 \quad \alpha=\alpha(x,k),\quad\beta=\alpha(a,2r+1-k).
$$
Escribimos $S=2d+2$, $B=4rS$, $M=B/2$ y
$$
 Q(X,a,i)=(2k-1)S+
 \begin{cases}
  2d+1&i<\beta,\\
  -\min(2d,i-\beta)&i\ge\beta,\ l_X=\alpha,\\
  l_X-\alpha&i\ge\beta,\ l_X>\alpha .
 \end{cases}
$$
La carga $Q$ está en $[0,B]$ y no aumenta al crecer el presupuesto. Es menor o igual que $M$ en bajas y mayor que $M$ en altas. En las caras de dos piezas que se encuentran por sus anchuras, la compatibilidad de los dos cobros es equivalente a que las dos cargas sumen a lo sumo $B$, bajo $d<4r^2$. Es `Cedar.compatible`. CVI explica el uso de la hipótesis y da un ejemplo donde, al quitarla, fallan los dos empalmes cruzados.

Para una capa $X$ junto a $a$ sea $I(X,a,c)$ el menor presupuesto permitido en esa cara para tener $Q(X,a,i)\le c$, con cualquier valor mayor que $s_X$ si no existe. Su fórmula es la siguiente. Sea $v=c-(2k-1)S$.
$$
 I_0=\begin{cases}
 0&v\ge2d+1,\\
 \beta+[-v]_+&v<2d+1,\ l_X=\alpha,\ v\ge-2d,\\
 \beta&v<2d+1,\ l_X>\alpha,\ v\ge l_X-\alpha,\\
 s_X+1&\text{en los demás casos}.
 \end{cases}
$$
Ponemos $I=I_0$ salvo para $k=2r$, donde $I=\max(a,I_0)$. Para $0\le i\le s_X$, $I\le i$ equivale a que $Q(X,a,i)\le c$ y se respete la condición adicional de esa cara. En particular dos cotas superiores de carga, una a cada lado, se pueden cumplir simultáneamente si y solo si la suma de los dos $I$ cabe en $s_X$. Son `Juniper.needIff` y `splitBudget`.

## 2. El test con un precio

Se busca una función entera $W$ con $|W(a,x)|\le2d$ en las anchuras admisibles. Puede imponerse, como en CIV, que esté definida para todo par entero y cumpla
$$
 W(a,x)-W(f,g)\le[f-a]_++[x-g]_+.                                    \tag{2}
$$
Por tanto decrece en sentido amplio en la primera variable y crece en sentido amplio en la segunda, con variación de a lo sumo uno por unidad. Definimos
$$
 G(a,x,b)=W(a,x)-W(x,b)-x+rt .
$$
Las dos ganancias sucesivas de una baja $X$ y una alta $Y$ suman $W(a,x)-W(y,b)-x-y+2rt$.

**Regla de propagación.** Los estados son $(a,x,k,u)$, donde $k$ designa ahora una deuda, no el conteo de la capa, y $u$ es una cota de carga. Iniciamos cada corte en $(a,x,0,0)$. En un estado alcanzado con $0\le k\le h$ y para cada terna baja $(a,X,y)$, usamos
$$
 L=\begin{cases}0&k=0,\\ I(X,a,B-u)&k>0.\end{cases}
$$

1. Si $L\le s_X$ se exige
$$
                      k+G(a,x,y)\le0 .                              \tag{3}
$$
2. Si además existe una terna alta $(x,Y,b)$, se consideran todas las que cumplan
$$
 L+\tau_X(Y)\le s_X,\qquad R=s_Y-\tau_Y(X)\ge0,\qquad
 m=2r\ \Longrightarrow\ b\le R .
$$
Aquí $m$ es el conteo de $Y$. Se calcula
$$
 j=k+G(a,x,y)+G(x,y,b).
$$
Solo si $j>0$ se añade el estado
$$
                    (y,b,j,Q(Y,b,R)).                               \tag{4}
$$

Para un precio acotado por $2d$ en valor absoluto en los pares admisibles, se llama válida la propagación si todo estado alcanzado tiene $k\le h$ y nunca falla (3). La relación inductiva `Juniper.Reach` expresa exactamente estas reglas. La condición se llama `Clear`. El teorema `Juniper.onePrice` prueba que, bajo $d<4r^2$, la ausencia de déficit equivale a la existencia de un precio (2) con propagación válida. Los teoremas `Juniper.critical` y `exceptional` son (1). El límite de altura no limita por sí solo la longitud de los recorridos. Un estado de igual altura puede tener otra pareja de anchuras o una carga distinta.

**Versión de verificación local.** En vez de propagar, podemos asignar $h$ umbrales enteros $N_k(a,x)$ por par para $1\le k\le h$. En cada terna baja probamos (3) para $0\le k\le h$ con $u=N_k(a,x)$ si $k>0$. Si $k=0$ se usa $L=0$ sin consultar un umbral. Para toda continuación alta en las condiciones de (4), si $j>0$, exigimos
$$
                    j\le h,\qquad N_j(y,b)\le Q(Y,b,R).               \tag{5}
$$
Llamamos a estas obligaciones `Half`. La suficiencia permite umbrales arbitrarios, sin monotonía y sin (2). Solo necesita la cota de $W$ en los pares admisibles. En la construcción de necesidad se pueden tomar ordenados en $k$, con $M<N_k\le B+1$ en las anchuras válidas para $k>0$.

## 3. Por qué la propagación elimina exactamente los umbrales

Si se satisfacen las obligaciones locales, en todo estado alcanzado se tiene $k\le h$ y, para $k>0$, $N_k(a,x)\le u$. En efecto, una cota de entrada menor no aumenta el presupuesto necesario. Por ello todos los pasos de (4) están cubiertos por (5) y los tests (3) siguen valiendo. La inducción aparece en `Juniper.reached` y `clean`.

A la inversa, dada una propagación válida, para $k>0$ tomamos
$$
 N_k(a,x)=\min\big(\{B+1\}\cup\{u:(a,x,k,u)\text{ alcanzado}\}\big).
$$
La opción $B+1$ impide activar una cara porque $Q\ge0$. Si una demanda de entrada cabe y $k>0$, el mínimo se ha alcanzado de verdad. Aplicar (3) y (4) desde ese estado da todos los tests locales. Son `Juniper.fired`, `source`, `realize` y `remove`. Este mínimo específico no necesita ser monótono en el índice.

Para el argumento finito basta considerar anchuras válidas. Los estados iniciales fuera del dominio no admiten ninguna terna y no generan obligaciones. En el dominio basta guardar la menor carga ya alcanzada para cada par y deuda. Hay una cota directa para el número de cambios. La alta $Y$ de (4) tiene $1\le q\le U=\lfloor(d-3)/(r-1)\rfloor$ por $y>rq$ y $y+2\le d+q$. Una vez que se fijan $y,b,q$, solo varía $R$, entre cero y $q-1$. Por tanto hay a lo sumo $U(U+1)/2$ cargas positivas distintas posibles para una terna de datos $(y,b,j)$. Desde las inicializaciones, antes de detectar un desbordamiento o estabilizar, bastan a lo sumo $(2d)^2hU(U+1)/2$ descensos estrictos de los mínimos. Esta cuenta en papel solo explica la terminación. Ni se utiliza como prueba de signo ni se ejecuta la propagación exhaustiva para la clasificación.

## 4. Suficiencia global, incluidas todas las concatenaciones

Supongamos $d<4r^2$, $h\ge0$ y `Half`. Dadas capas adyacentes $X,Y$, definimos la mayor deuda señalada en ese corte
$$
 J(X,Y)=\max\left(\{0\}\cup
 \{1\le k\le h:X\text{ alta},\quad N_k(x,y)\le Q(X,y,\tau_X(Y))\}\right).
$$
Para $X$ baja resulta cero. Cada corte usa los datos reales de ambas capas.

Si $Y$ es baja con anterior $X$ y siguiente $Z$, la deuda $J(X,Y)$ puede entrar. Para deuda positiva esto se debe a
$$
 N_{J(X,Y)}(x,y)\le Q(X,y,\tau_X(Y))\le B-Q(Y,x,\tau_Y(X)).
$$
Por la fórmula inversa, $L\le\tau_Y(X)$. Para deuda cero también vale. Así (3) da $J(X,Y)+G(x,y,z)\le0$. Si además $Z$ es alta y la capa siguiente es $U$, queda presupuesto para pasar al par $Y,Z$. Se tiene $s_Z-\tau_Z(Y)\ge\tau_Z(U)$ y (5) obliga a
$$
 J(X,Y)+G(x,y,z)+G(y,z,u)\le J(Z,U) .
$$
Para probarlo con miembro izquierdo positivo basta que $Q$ no aumente al crecer su último argumento. En este párrafo $u$ es la anchura de $U$. El mismo gasto en $Y$ financia lo que le llega por la izquierda y limita lo que puede enviar hacia la derecha.

Sea el precio efectivo
$$
 \Pi(X,Y,Z)=W(x,y)+
 \begin{cases}
 J(X,Y)&Y\text{ baja},\\
 \min(0,J(Y,Z)-G(x,y,z))&Y\text{ alta}.
 \end{cases}
$$
Las dos desigualdades anteriores para una baja y el hecho de que a toda alta le siga una baja implican
$$
          \Pi(X,Y,Z)-\Pi(Y,Z,U)\le y-rt.                             \tag{6}
$$
En una baja seguida de una alta se necesitan precisamente las dos ramas del mínimo. Si $Y$ es alta, (6) es inmediata por la segunda rama. Así se suman todos los tipos de paso con el mismo precio. La vuelta completa da $\Delta\le0$. La prueba formal usa $-3d\le\Pi\le 2d+h$ y la repetición de un periodo deficitario para superar cualquier diferencia de extremos. Son `Juniper.payLow`, `transfer`, `totalCost` y `settled`.

## 5. Necesidad y altura del transporte

### 5.1. Un precio con la carga central fijada

Suponemos que no hay palabra deficitaria. Usamos de CIV, `Beach.choose`, un precio $W$ con (2) que cumple
$$
 W(a,x)-W(z,b)\le\sum_{\rm interior}(\text{anchura}-rt)
$$
en toda lista admisible de extremos interiores bajos $x,z$ y exteriores $a,b$, con demanda nula desde el exterior. En la formulación de `Quoin.arc` se permiten datos auxiliares exteriores. Tomando el parámetro cero en CIV, las cotas del precio implican $|W|\le2d$ en las anchuras válidas.

Consideremos el estado $(a,x,n)$ con carga inicial $n$. Desde él se permite una pieza $(a,X,b;i,j)$ si $n+Q(X,a,i)\le B$, se paga $x-rt$ y se pasa a $(x,b,Q(X,b,j))$. Permitimos terminar a coste $W(a,x)$ solo si $n\le M$. Para anchuras válidas tomamos como $P(a,x,n)$ el mínimo de los costes de estos recorridos terminados, junto con la opción $4d$. Para anchuras fuera del dominio se toma $4d$. El mínimo existe porque `Cedar.lower` da una cota inferior uniforme a la suma de los costes interiores y el término terminal es al menos $-2d$.

Este precio no decrece en $n$ y en los cortes válidos verifica
$$
 P(a,x,M)=W(a,x),\qquad
 P(a,x,B-Q(X,a,i))-P(x,b,Q(X,b,j))\le x-rt.                           \tag{7}
$$
Para la primera igualdad, un recorrido no vacío con carga de partida $M$ ha de empezar y terminar en una baja. Por compatibilidad se lee como un tramo de CIV, de modo que el coste con su término terminal es al menos $W(a,x)$. La parada inmediata lo alcanza. Para la segunda, se antepone la pieza al recorrido que minimiza a la derecha. Si solo se dispone de la opción $4d$ en la derecha, la pieza es alta, pues tras una baja se podía parar por a lo sumo $2d$. Entonces $B-Q(X,a,i)\le M$, el primer precio vale a lo sumo $2d$ y basta $rt\le d$. Son `Juniper.floorMid` y `extend`.

### 5.2. Recorte uniforme

En toda terna alta $(a,X,b)$ con una pieza disponible, pongamos $p_0=\lceil x/r\rceil$. Se cumple $p_0>p$. Aumentando $b$ en $p_0-p$ se obtiene una terna baja con la misma capa central en anchura. La nueva anchura exterior $d+p_0-a-x$ sigue dentro del dominio porque $p_0\le x$. Al aplicar la desigualdad de una capa a esa terna y (2) al aumento de $b$,
$$
 G(a,x,b)\le p_0-p\le h.                                             \tag{8}
$$
En efecto, si $p\le h$ basta $x\le2rp$. Si $p\ge h+1$ usamos $x\le d+p-2$ y
$$
 d+p-2\le r(p+h).
$$
La última desigualdad es más difícil en $p=h+1$ y allí equivale a $r(2h+1-3t)\ge h-t-1$. Basta $2h\ge3t$ y $t\le2r$, que se deduce de $d<4r^2$. Esto prueba la cota de altura con el mismo argumento en todos los multiplicadores del dominio.

Recortamos cada precio $P$ al intervalo $[W-h,W+h]$ en su corte. Se conservan la monotonía y el valor central. En (7), si la pieza es baja, el primer valor antes del recorte es al menos el $W$ correspondiente y el segundo a lo sumo su $W$. El recorte ayuda. Si es alta ocurre lo inverso. Escribiendo $P_{\rm izq}=W_{\rm izq}-e$ y $P_{\rm der}=W_{\rm der}+f$, con $e,f\ge0$, basta que $e+f\ge G$. Sustituir ambos por sus mínimos con $h$ conserva esta cota por (8). Son `Juniper.debt`, `general` y `trimLaw`.

### 5.3. Devolver solo las deudas positivas

Denotamos de nuevo por $P$ el precio ya recortado. Para todo entero $k$ tomamos como $N_k(a,x)$ la menor carga entera de $[0,B]$ para la que $P(a,x,n)\ge W(a,x)+k$, o $B+1$ si no existe. Así $N_k=0$ para $k\le-h$ y $N_k=B+1$ para $k>h$. En anchuras válidas $N_0\le M<N_1$ y $N_k$ no decrece en $k$. Por (7), si una pieza satisface
$$
 N_k(a,x)\le B-Q(X,a,i),
$$
entonces
$$
 N_{k+G(a,x,b)}(x,b)\le Q(X,b,j).                                    \tag{9}
$$
Para una baja usamos la entrada $k\ge0$ con presupuesto $L$ de la sección 2. Si $k=0$ el valor $L=0$ basta porque la carga de la baja es a lo sumo $M$. Si $L\le s_X$, se aplica (9) con presupuesto derecho cero. Como la salida de una baja tiene carga a lo sumo $M$, el índice de salida debe ser no positivo. Es (3).

En una continuación baja–alta damos a la baja presupuesto derecho $\tau_X(Y)$ y a la alta los presupuestos $\tau_Y(X)$ y $R$. Por compatibilidad se puede aplicar (9) a ambas. Si el nuevo índice $j$ es positivo, (8) exige que el intermedio haya sido mayor que $-h$. De la segunda aplicación se obtienen $j\le h$ y (5). Se han eliminado todos los umbrales de índice no positivo de las obligaciones finales. Son `Juniper.normalize`, `half` y `compress`. Junto con las secciones 3 y 4 esto prueba (1).

## 6. Por qué no basta ignorar la deuda

Para $h=0$ se obtendrían dos desigualdades. Toda terna baja cumpliría $W(a,x)-W(x,b)\le x-rt$. Para una baja $X$ seguida de una capa $Y$ de conteo menor que $2r$ con contacto admisible **de esa pareja** se tendría
$$
 W(a,x)-W(y,b)\le x+y-2rt.
$$
Cuando $Y$ es baja se suman dos desigualdades individuales. Cuando es alta se usa (5) para excluir cualquier salida positiva. En este segundo uso falta la prueba del contacto de $Y$ con su vecino derecho y ahí interviene la pérdida de información. Son `Juniper.first` y `both`.

Sea $V(x)=W(d-x,1)$. Para $1\le q\le x\le d-1$ pongamos $y=d+q-1-x$. Un paso escribe $(1,x,y)$ y deja el siguiente valor $x'=x-(q-1)$. Las anchuras exteriores son $d-x$ y uno. Los excesos son $1,q,q$. Supongamos
$$
 x,y\le(2r-1)q,\qquad (y\le rq\quad\text{o}\quad x+y\le2rq).           \tag{10}
$$
Entonces las dos desigualdades anteriores implican
$$
                   V(x)-V(x')\le q-t .                              \tag{11}
$$
Si $y\le rq$ se usa la pareja $1,x$ y luego la baja $y$. Si $y>rq$, la otra condición fuerza $x\le rq$ y garantiza la pareja $x,y$ por tener excesos iguales, de modo que se usa el uno y luego esa pareja. El arranque en $x=d-1$ y el final en $x'=1$ permiten añadir un uno con vecinos $d-1,1$, de coste $1-rt$. Este último paso da $V(1)-V(d-1)\le1-rt$. Aquí $y$ y $x'$ son respectivamente la anchura inmediatamente anterior y la inmediatamente posterior al siguiente uno. El paso final añadido cambia la orientación de su corte. Las fórmulas se formalizan en `Juniper.equalEdge`, `unit` y `closing`.

Si se va de $d-1$ a $1$ en $n$ pasos, $\sum(q-1)=d-2$. La suma de (11) y del cierre obligaría a
$$
                    (t-1)n\le(2r-1)t-1 .                            \tag{12}
$$
La proyección que olvida la deuda puede incumplir (12). Se trata de una contradicción para `Half` con altura cero. En el ciclo escrito no se imponen todos los contactos.

### Construcción uniforme para nueve desde 22

Para $r\ge22$ partimos de $x_0=27r-10$. Aplicamos en orden las siguientes parejas $(b_i,u_i)$, con $q_i=b_i+1$, y en cada etapa repetimos el paso hasta alcanzar por primera vez un valor menor o igual que $u_i$.
$$
 \begin{aligned}
 (b_i)&=(13,12,11,10,9,10,11,12,13),\\
 (u_i)&=(26r-13,24r-12,22r-11,20r-10,17r-1,16r,15r+1,14r+2,13).
 \end{aligned}
$$
Con índices desde uno, $n_i=\lceil(x_{i-1}-u_i)/b_i\rceil$ y $x_i=x_{i-1}-b_i n_i$ cumplen $u_i-b_i<x_i\le u_i$. Las cantidades $n_i$ son positivas. En la última etapa $1\le x_9\le13$. Se cambia únicamente su último paso, de modo que desde $x_9+13$ se toma $q=x_9+13$ y se llega a uno. Se mantiene $n=\sum_i n_i$.

La comprobación de (10) se hace en los extremos. En las etapas segunda a octava $x$ comienza a lo sumo en $(2r-1)q$ y no cae, antes de ejecutar un paso, por debajo de $d+q-1-rq$. En las etapas primera y novena, incluido el ajuste final, $q\ge14$ y $x+y=d+q-1\le2rq$. Las dos anchuras están entre uno y $d-1\le(2r-1)14$. Para contar, se usa
$$
 n=\frac{x_0-x_9}{13}+\sum_{i=1}^{8}\left(\frac1{b_{i+1}}-\frac1{b_i}\right)x_i .
$$
Los cuatro primeros coeficientes son positivos y los otros cuatro negativos. Sustituyendo $x_9\le13$, $x_i\ge u_i-b_i+1$ en los cuatro primeros y $x_i\le u_i$ en los últimos se obtiene
$$
 8n-18r+10\ \ge\ \frac{1028r-21708}{2145}\ \ge\ \frac{908}{2145}>0 .
$$
Contradice (12) para todo el intervalo. Lean usa directamente las desigualdades enteras en `Juniper.boundCount` y prueba `zeroNine` sin recorrer rangos.

### Controles en los dos rangos de interés

En $(16,9)$ tomamos los pares $(q,\text{repeticiones})$
$$
 (14,2),(13,2),(12,3),(11,3),(10,5),(11,1),(12,2),(13,1),(14,15),(25,1).
$$
Son 35 pasos. El exceso del miembro izquierdo de (12) sobre el derecho es dos. En $(12,10)$ sirven
$$
 (16,1),(15,1),(14,2),(13,2),(12,2),(11,3),(12,1),(13,1),(15,1),(16,12).
$$
Son 26 pasos y la diferencia es cinco. Las dos contradicciones están verificadas en `Juniper.zero16` y `zero12`. En estas proyecciones hay, respectivamente, 17 y 13 parejas con $x+y>2rq$, que no serían admisibles. A modo de contraste, en $(17,9)$ la fórmula de las nueve etapas da igualdad en (12). La nota no hace una afirmación de imposibilidad para la altura cero en todo el intervalo 17–21.

## 7. Dos enfoques que no se pueden usar sin cambios

### Precio lineal con cualquier fase

Una primera elección es
$$
 W(a,x)=\left\lfloor \frac{r(x-a)}{3r-1}+\lambda\right\rfloor .
$$
Paga una baja aislada porque antes del redondeo la diferencia es $x-rt+(x-rp)/(3r-1)$. La comparación con un entero se conserva al redondear ambos precios hacia abajo. Pero ni siquiera una elección arbitraria de la fase resuelve el transporte.

Para $t=9,r\ge16$, entre exteriores de anchura uno tomemos $16,27r-24,16$ de excesos $2,17,2$. Los conteos exteriores de esta terna son ocho. El del centro es mayor que $r$ y a lo sumo $2r-8$, pues $27r-24\le17(2r-8)$. Todos los contactos caben. El arco exigiría $W(1,16)-W(16,1)\le8$, cuando la diferencia redondeada es al menos $\lfloor 30r/(3r-1)\rfloor=10$. En $(12,10)$ se usa $17,335,17$, con excesos $3,19,3$ y conteos $6,18,6$. El tope es nueve y la diferencia mínima es $\lfloor384/35\rfloor=10$. La obligación sobre estos arcos también se deduce directamente de (3) y (5). La pareja inicial baja–alta se lee con deuda cero. Si emite deuda, la baja final la acepta por compatibilidad y (3) la paga. Al sumar quedan los dos precios del arco. Este contraste se da en papel. CIV ya refuta en general los precios separables del criterio de tramos.

### Ampliación de rango por repetición de ternas

Se podría intentar trasladar un supuesto déficit pequeño a rangos donde ya se tiene una cota. Una ampliación natural de factor $K=3j+1$ para pasar de $r$ a $Kr$ reemplaza una posición de exceso $p$, con excesos vecinos $m,q$, por $j$ copias de $(p,q,m)$ seguidas de $p$. Las sumas de los excesos y la longitud se multiplicarían por $K$. Para el corte de anchuras $b,x$ anterior a esa posición se eligen los datos
$$
 Kb+j(t-p),\qquad Kx+j(t-m).
$$
Si la anchura siguiente era $y=d+p-b-x$, la primera anchura posterior a $Kx+j(t-m)$ debe ser $Ky+j(t-2p+m)$. Tras las $j$ repeticiones, las coordenadas llegan al siguiente corte esperado, $Kx+j(t-q)$ y $Ky+j(t-p)$. El empalme algebraico de las ternas, por tanto, sí funciona.

Los contactos pueden fallar. La palabra admisible
$$
                 (846,220,211,2,211,220,846)
$$
en $(16,9)$ tiene alrededor del dos los excesos $(10,1,10)$. En el primer grupo ampliado resultan dos anchuras adyacentes $650j+211$ y $641j+220$, ambas de exceso diez. Para todo $j\ge1$ su suma es mayor que $2(16K)10$. No pueden satisfacer las dos condiciones individuales de contacto. `Juniper.initial`, `returnPair`, `admissible` y `broken` verifican las identidades, la admisibilidad de la palabra inicial y la desigualdad que impide el empalme. El ejemplo original tiene superávit. Descarta una preservación local indiscriminada de los contactos. No excluye ampliaciones que elijan otros pasos a partir del estado o de una hipótesis de déficit.

## 8. Auditoría y cuestión pendiente

Con Lean 4.37.1 y Python 3.10 o posterior con las aserciones habilitadas, ejecutar desde `notes-106-107` en un clon de la rama analítica.

~~~sh
python3 verify.py --export 107 nota-107
cd nota-107
sha256sum -c SHA256SUMS
sh reproduce114.sh
~~~

El guion vuelve a compilar desde fuentes los 73 módulos, 17 de ellos nuevos. La salida de las 86 consultas de `Audit114.lean` se contrasta con `audit114.txt`. Todas dependen únicamente de `propext`, `Classical.choice` y `Quot.sound`. El guion `controls114.py` reproduce los ejemplos y compara con `examples114.txt`. Comprueba por separado la inversión de carga sobre las siete palabras de CI, sus contactos completos, el empate de 122 capas en doce, las proyecciones, el cálculo racional de la cota de la sección 6 y los datos de la ampliación fallida. No es premisa de ningún teorema Lean. El contexto de CIII–CVI está enlazado al principio de la nota. El último paso hacia los grafos se cita de los resultados previos.

La reducción precisa lo que queda por explicar. Para cada par de anchuras hace falta escoger $W$ de manera que toda baja pueda pagar las deudas que sí le llegan. La suma de (6) ya incluye las cadenas de longitud arbitraria. Los umbrales pueden calcularse a partir de $W$ sin otra elección, pero falta controlar la propagación de manera simbólica para las familias positivas. Aquí no se da una fórmula uniforme para nueve desde 16 ni una construcción explícita para doce con diez. También quedan los rangos inferiores y multiplicadores indicados en el índice. Esta nota no usa la verificación global de v30 ni convierte una enumeración finita en una demostración analítica del signo.
