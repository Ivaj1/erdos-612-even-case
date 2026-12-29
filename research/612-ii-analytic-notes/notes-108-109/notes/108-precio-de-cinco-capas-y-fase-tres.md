# Erdős 612(ii) · Un precio corregido en cinco capas y la fase tres de doce con diez

**Ivaj · Nota CVIII.** Con asistencia de IA en investigación, experimentación, programación, formalización y exposición. Se usan las reducciones de CI y CVII. No se consulta la clasificación computacional de v30 ni se incluyen listas de valores del precio.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [CI](../../notes-21-103/notes/101-tres-precios-en-doce.md) · [CV](../../notes-104-105/notes/105-intervalos-disjuntos-y-niveles.md) · [CVII](../../notes-106-107/notes/107-precio-unico-y-deuda-acotada.md)

## Resultado y alcance

Se construye un precio entero $W(a,x)$ por la misma fórmula en tres casos. Las comprobaciones exactas de esta nota, junto con el teorema de transporte de la sección 2, dan una prueba **híbrida** de

$$
  \sum_{i=0}^{N-1} a_i\ge rtN
  \qquad\text{para }(r,t)=(12,10),\ (16,9),\ (30,9).
$$

La desigualdad vale para toda palabra admisible de período positivo con los contactos completos de la sección 1, sin límite de longitud ni restricciones sobre las mezclas. En doce, la comprobación adicional de frontera de la sección 7 permite usar la alternativa $U_3$ de CI para **todos** sus tramos `hand`. La palabra de 122 capas de CI da igualdad. Las palabras negativas del diez en 10, 11, 13, 14, 15 y 16 tienen déficit uno. Por tanto este argumento separa el caso de doce de esos seis vecinos sin presuponer monotonía. No se afirma unicidad del precio.

La idea es comprobar cuántas parejas baja–alta seguidas pueden conservar una deuda estrictamente positiva tras pagar las bajas intermedias. Se reemplaza una condición sobre longitudes arbitrarias por un test suficiente de profundidad dos o tres. En los dos primeros casos toda deuda positiva se extingue antes de atravesar la tercera pareja. En treinta hay una tercera transmisión de importe uno. Una desigualdad sobre la suma de los dos conteos la extingue sin tener que elegir el presupuesto de una cuarta alta.

**Qué está formalizado.** La deducción del test local a todos los ciclos, las fórmulas de contacto de una cara, la implicación desde la igualdad de frontera en doce y el ejemplo de tres deudas bajo cuatro valores de precio se prueban en Lean. Los precios concretos se generan en C++ y se verifican en Python con enteros. Una [segunda implementación](../checks/direct.cpp) recibe el precio final y comprueba los conjuntos completos de registros. Ambas verificaciones de las hipótesis numéricas son externas a Lean. La comprobación todavía recorre anchuras y contactos. Aunque no utiliza un inventario preexistente de certificados, no constituye una demostración puramente analítica ni un teorema Lean sin hipótesis para los tres signos. Los casos nueve en 16 y 30 no implican los rangos intermedios.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Capas, contactos y deudas

Sean enteros $r\ge2$, $t\ge1$, $d=(3r-1)t$ y $m=rt$. Se trabaja con anchuras entre $1$ y $2d$. Una capa $X=(x,p,e)$ tiene anchura $x$, exceso positivo $p$ y conteo $e=\lceil x/p\rceil\le 2r$. En una terna $a,X,b$ se exige $a+x+b=d+p$. Llamamos baja a la capa si $e\le r$, alta en caso contrario. Sean

$$
 s_X=ep-x,\qquad l_X=x-(e-1)p,\qquad
 \tau_X(Y)=[y-(2r-e)q]_+ \qquad(Y=(y,q,g)).
$$

En una palabra se exige $\tau_X(A)+\tau_X(Y)\le s_X$ para los dos vecinos $A,Y$ de cada centro $X$, con multiplicidad. Dos altas nunca son adyacentes. En efecto, en toda pareja se tiene $e+g\le2r+1$. Si la suma fuese mayor, el cobro desde $Y$ en $X$ sería mayor que $q$, pero $s_X<p$. Intercambiar las capas daría la contradicción inversa.

Sea $W$ un precio entero sobre pares de anchuras, con $|W|\le2d$. Definimos las ganancias de una capa y de dos consecutivas por

$$
 G(a,x,b)=W(a,x)-W(x,b)-x+m,\qquad
 J(a,X,Y,b)=W(a,x)-W(y,b)-x-y+2m.
$$

Se llama **pareja** a $a,X,Y,b$ si ambas ternas son correctas, $X$ es baja, $Y$ alta y

$$
 \tau_X(Y)\le s_X,\qquad R=s_Y-\tau_Y(X)\ge0,\qquad
 g=2r\ \Longrightarrow\ R\ge b.
$$

La última condición importa porque con $2r$ clases el cobro del vecino derecho es necesariamente $b$.

Un registro $(A,x,R,k)$ significa que se llega tras la alta $A=(a,u,f)$ a la anchura $x$, con presupuesto $R$ en $A$ y deuda positiva $k$. Las reglas son las siguientes.

* **Emisión.** Cada pareja con $J>0$ emite $(Y,b,R,J)$.
* **Pago.** Se exige $G\le0$ en todas las bajas. Para un registro y una terna baja $a,X,y$ con $\tau_A(X)\le R$ y $\tau_X(A)\le s_X$ se exige además $k+G(a,x,y)\le0$.
* **Transmisión.** Desde ese registro, para toda pareja $a,X,Y,b$ con $\tau_A(X)\le R$ y $\tau_X(A)+\tau_X(Y)\le s_X$, sea $j=k+J(a,X,Y,b)$. Si $j>0$ se emite $(Y,b,s_Y-\tau_Y(X),j)$. Una deuda no positiva se puede descartar.

Dentro de una comprobación de suficiencia se puede sustituir un registro por otro con la misma alta y la misma anchura, **mayor o igual presupuesto y mayor o igual deuda**. Una prueba que paga el segundo cubre al primero. La alta debe conservar también su exceso. Esta observación se usa en `Pine.leads` y `less`.

## 2. Cierre global y versión corta

**Teorema.** Supongamos que un conjunto de registros contiene o domina todas las emisiones y todas las transmisiones desde el propio conjunto, que cumple la regla de pago y que las deudas están entre $1$ y $h$ para un entero $h\ge0$. Entonces no hay palabra deficitaria.

Para cada pareja de capas consecutivas $A,X$ de la palabra sea $M(A,X)$ el máximo entre cero y las deudas de los registros $(A,x,R,k)$ con $\tau_A(X)\le R$. Es cero si $A$ es baja. Si la siguiente capa es $Y$ y $X$ es baja,

$$
 M(A,X)+G(a,x,y)\le0.
$$

Si además $Y$ es alta y después viene una capa $Z$ de anchura $b$, se tiene
$$
 M(A,X)+J(a,X,Y,b)\le M(Y,Z).
$$

En ambos casos se usa el registro que realiza el máximo, o la regla de partida si el máximo vale cero. Al transmitir, el contacto verdadero en $Y$ garantiza que el presupuesto restante cubre $\tau_Y(Z)$. No se cobra dos veces la holgura de la baja común.

Usamos el precio de corte de CVII
$$
 \Pi(A,X,Y)=W(a,x)+
 \begin{cases}
 M(A,X)&X\text{ baja},\\
 \min(0,M(X,Y)-G(a,x,y))&X\text{ alta}.
 \end{cases}
$$
Por las dos desigualdades, $\Pi(A,X,Y)-\Pi(X,Y,Z)\le x-m$ en cualquier centro bajo. Si el centro es alto, la siguiente capa es baja y la segunda rama del mínimo basta. La suma se cancela en el ciclo. `Pine.coverLow`, `transfer`, `totalCost` y `closed` prueban el resultado para todos $r,t$, incluso cuando $d\ge4r^2$. Se evita la ordenación escalar de caras porque se conservan directamente los dos cobros.

Sea $D_1$ la familia de emisiones, $D_2$ la de transmisiones desde $D_1$, y así sucesivamente. Si se cumplen las cotas de precio y deuda, las bajas pagan y $D_3$ está vacío, basta $D_1\cup D_2$. Se pueden usar conjuntos dominantes en cada etapa. Son `Pine.two` y `compactTwo`. La variante con $D_3$ no vacío se describe en la sección 4. Estos resultados no acotan el periodo ni la longitud de una alternancia de conteos. Solo cortan la propagación de las deudas positivas del precio propuesto. En particular, ignorar las deudas entre empalmes es una condición distinta, refutada en CVII.

Para $r\ge3,\ t\le r+2$, el teorema `Birch.pack` de CV permite concluir también $rtN-\sum a_i\le\nu(a)$ en toda palabra de parejas del mismo rango. Aquí se pide cada cobro por separado y $\nu$ es el máximo número de intervalos disjuntos de reparación de CV, con origen libre. Los corolarios condicionales `Pine.twelve` y `nine` exigen la extinción en dos etapas. En treinta se utiliza `Pine.three` y después `Birch.pack`.


## 3. Resolver exactamente un contacto

Sea $A=(a,u,f)$ con presupuesto restante $0\le R\le s_A$. Frente a $A$ se da una capa $X=(x,p,e)$ con su holgura entera. Siempre se mantienen los límites de las capas y $1+a+x\le d+\min(p,u)$, necesarios para las dos ternas. Poniendo $c=2r-f$, la condición de contacto en los dos sentidos equivale a

$$
  x\le cp+R\quad\text{y}\quad
   (x\le cp\ \text{o}\ x+l_A\le(c+1)p).
$$

En efecto, $x\le cp$ significa $e+f\le2r$, y entonces ambos cobros se anulan. Si $x>cp$, la cota de la suma de los conteos exige $e=c+1$. La demanda de $A$ en $X$ pasa a ser $l_A$. Recíprocamente, si $x>cp$ y $x+l_A\le(c+1)p$, se tiene $e=c+1$ y caben los dos cobros. Omitir la alternativa libre $x\le cp$ descartaría contactos válidos.

Para $c>0$ el mínimo de $p$ exigido por estas dos condiciones es

$$
 B(x;c,l,R)=\max\left(
  \left\lceil\frac{x-R}{c}\right\rceil,\quad
  \min\left(\left\lceil\frac{x}{c}\right\rceil,
            \left\lceil\frac{x+l}{c+1}\right\rceil\right)\right)
 \qquad(l=l_A).
$$

Con $c=0$ se exige $x\le R$ y entonces $B=x+l$. Aún se imponen $p\ge1$, $p\ge a+x+1-d$ y el límite superior sobre el tercer ancho. Si $A$ es alta, estas condiciones de contacto implican que $X$ es baja. Las equivalencias y la monotonía están en `Pine.exactSide`, `boundary`, `full` y `mono`.

Para $X,Y,Z$ con $Y=(y,q,g)$, $Z=(z,w,i)$ y $C=2r-g$, una vez que cada vecino de $Y$ respeta por separado su presupuesto $s_Y$, ambos caben juntos si y solo si
$$
 x+z\le C(p+w)+s_Y.
$$
Basta separar los signos de $x-Cp$ y $z-Cw$ en la suma de las dos partes positivas. Es `Pine.jointly`.

## 4. Una condición para extinguir la tercera deuda

Supongamos $W$ no decreciente en la segunda anchura. Para un registro $(A,x,R,k)$ de $D_3$ y una terna $a,X,y$ de pago, pongamos

$$
 b_*=\max\left(1,d+\left\lceil\frac{y}{2r+1-e}\right\rceil-x-y\right).
$$

La condición suficiente es que, además del pago,
$$
 k+W(a,x)+2m\le x+y+W(y,b_*).
$$

En toda posible pareja siguiente, $e+g\le2r+1$ implica $q\ge\lceil y/(2r+1-e)\rceil$, y por tanto $b\ge b_*$. La condición da $j\le0$ y elimina la cuarta transmisión. Se puede imponer incluso si no existe alta que continúe esa terna. `Pine.angle`, `parked` y `three` prueban la cota y el cierre con $D_1\cup D_2\cup D_3$. El pago individual sigue siendo necesario.

## 5. Fórmula de construcción

Esta sección especifica el candidato. Su validez se comprueba desde cero en la sección 6. En particular no hay que certificar que una iteración de Bellman se estabilice.

Sobre el cuadrado de pares en $[1,2d]^2$ se ponen los siguientes arcos dirigidos.

1. Desde $(a,x)$ hacia $(a+1,x),(a-1,x),(a,x+1),(a,x-1)$ con costes respectivos $1,0,0,1$.
2. Desde $(a,x)$ hacia $(x,\max(1,d+\lceil x/r\rceil-a-x))$ con coste $x-m$.
3. Para $x+y+z=d+q$, con $rq<y\le2rq$ y $g=\lceil y/q\rceil$, sea $C=2r-g$. Cuando $C=0$ se descarta $x+z>s_Y$. Sean
$$
 p=\max(q+1-z,B(x;C,l_Y,s_Y)),\qquad
 w=\max(q+1-x,B(z;C,l_Y,s_Y)).
$$
Para $C>0$ tomamos $v=[\lceil(x+z-s_Y)/C\rceil-p-w]_+$ y para $C=0$ tomamos $v=0$. Para cada entero $0\le i\le v$ se añade el arco
$$
 (z-q+p+i,x)\longrightarrow (z,x-q+w+v-i),\qquad
 \text{coste } q-t.
$$
Se reparten las unidades que faltan para que quepan ambos cobros en $Y$. El coste es $x+y+z-3m$.

En todos los casos se omiten arcos fuera del cuadrado. Sea $\mathcal B_\lambda(V)(s)$ el mínimo de $\lambda$ por el coste del camino más $V$ en el destino, entre todos los caminos que parten de $s$ y usan de cero a $2d$ arcos. Con $\sigma=3r-1$, sea

$$
 V=\mathcal B_\sigma\big((a,x)\mapsto r(x-a)\big),\qquad
 W^{(0)}(a,x)=\left\lfloor\frac{V(a,x)-V(x,a)+\sigma}{2\sigma}\right\rfloor .
$$

Se hacen dos correcciones. Para cada una se calcula una lista de candidatos de segunda etapa para el precio actual $W$ con las reglas de `Formula115.cpp`. Esta lista solo se usa para proponer el siguiente precio. El generador toma los mínimos de la sección 3. Al emitir, si $C>0$ avanza a lo sumo hasta el primer $p$ libre y, si $C=0$, usa solo el mínimo. Al transmitir, utiliza para la alta siguiente la holgura que queda en la baja y descarta colas con $k+G\le-\lceil3t/2\rceil$, además de los límites de anchura y de signo. No hace falta suponer que esos atajos sean correctos para los precios provisionales. Se inicializa $T=W$. Para cada registro $(A,x,R,k)$ así obtenido se calcula
$$
 p_0=\max(a+x+1-d,B(x;2r-f,l_A,R)),\qquad b_0=d+p_0-a-x.
$$
Si existe el mínimo y $b_0$ cabe, se efectúa
$$
 T(x,b_0)\gets\max\{T(x,b_0),k+W(a,x)-x+m\}.
$$
La corrección completa es $W^{\rm nuevo}=-\mathcal B_1(-T^\top)^\top$. El precio que se somete al control es $W^{(2)}$. La construcción sigue dependiendo de minimizaciones sobre un grafo de anchuras. La longitud $2d$ es parte de la definición del candidato. No se deduce de una cota de periodos.


## 6. Comprobación externa de los precios

El programa `controls115.py` solo consume los precios generados a partir de $r,t$. Lee las tres versiones para los ensayos de regresión. Para la prueba del signo solo necesita la final. Usa enteros de Python, con las aserciones activadas. Los siguientes detalles justifican las acotaciones de los bucles.

* Se comprueba la cota absoluta $2d$, el decrecimiento débil en la primera anchura y el crecimiento débil en la segunda, ambos con saltos a lo sumo uno. En todas las bajas basta tomar $b=\max(1,d+\lceil x/r\rceil-a-x)$, por `Pine.minLow` y `singleton`.
* En una alta, $rq+1\le y\le d+q-2$, de modo que $q\le U=\lfloor(d-3)/(r-1)\rfloor$. Por monotonía, para obtener una cota $E$ sobre $G(x,y,z)$ en las altas basta usar $q=\max(\lceil y/(2r)\rceil,x+y+1-d)$ cuando $rq<y$. Se incluyen todas las posibilidades sin exigir contactos, y el máximo se toma junto con cero.
* Para $D_1$ se recorren $x,y,q$ y $z=d+q-x-y$ en todas las ternas altas. Si $C=0$ y $x+z>s_Y$, la condición del borde elimina la terna. Se empieza en $p=\max(\lceil x/(C+1)\rceil,x+y+1-d)$ por la suma de conteos. Se calculan $e$, los dos cobros, el presupuesto y la condición de borde directamente. Un $J$ no positivo permite detenerse pues $a$ aumenta con $p$. Si $C>0$ basta llegar hasta el primer $Cp\ge x$. Allí el presupuesto es máximo. Si $C=0$, basta el primer $p\ge x+l_Y$, pues el presupuesto es constante y el otro cobro ya cabe. En ambos casos `Pine.issueLater` explica la dominación. El límite $a\le2d$ sigue vigente.
* Para un registro $(A,x,R,k)$ se empieza en $p=\max(\lceil x/(2r+1-f)\rceil,a+x+1-d)$ y se avanza con $y=d+p-a-x$. Se para si $y>2d$ o $k+G(a,x,y)\le-E$. En este último caso todas las bajas posteriores pagan y ninguna pareja puede emitir, por `Pine.discard` y `stopLater`. Se comprueban directamente los dos contactos con $A$ y el pago para cada opción aplicable. Si $y>d+U-2$ no puede haber alta y, una vez verificado el pago, este se conserva al aumentar $y$.
* Para transmitir se prueban todos los enteros
$$
 \max(x+y+1-d,\lceil y/(2r+1-e)\rceil)
 \le q\le\min(U,\lfloor(y-1)/r\rfloor).
$$
Se comprueban el presupuesto conjunto de $X$, el de $Y$ y el borde. Si $j\le0$ se detiene este bucle, pues $b=d+q-x-y$ aumenta. En la tercera familia se prueban directamente todas las opciones $1\le y\le2d$ compatibles con la baja, su pago y la cota de la sección 4.

Los tamaños con tilde corresponden a los conjuntos de registros distintos tras las omisiones indicadas. Son conjuntos dominantes y no cuentan ciclos. Se usa $h=\lceil3t/2\rceil$ y se comprueba explícitamente cada importe almacenado.

| $(r,t)$ | $E$ | $\#\widetilde D_1$ | $\#\widetilde D_2$ | $\#\widetilde D_3$ | Deudas máximas | Cambios en las dos correcciones |
|---|---|---|---|---|---|---|
| $(12,10)$ | 6 | 74 812 | 1 458 | 0 | 6, 3 | 4 y 0 |
| $(16,9)$ | 6 | 85 829 | 1 259 | 0 | 5, 3 | 126 y 1 |
| $(30,9)$ | 7 | 306 113 | 6 581 | 47 | 6, 3, 1 | 850 y 31 |

**Contraste sin podas.** Para evitar depender de esas omisiones se enumeraron también las familias exactas de la sección 2, identificando solo los registros iguales en todos sus datos. La [salida de la segunda implementación](../evidence/direct.txt) da

| $(r,t)$ | $\# D_1$ | $\# D_2$ | $\# D_3$ | $\# D_4$ |
|---|---:|---:|---:|---:|
| $(12,10)$ | 102 314 | 1 458 | 0 | 0 |
| $(16,9)$ | 116 059 | 1 259 | 0 | 0 |
| $(30,9)$ | 417 027 | 6 581 | 47 | 0 |

El control recorre cada terna de anchuras, todas las emisiones y las continuaciones altas desde cada baja que admite la deuda. En treinta, además de comprobar la desigualdad de la sección 4, verifica directamente que ninguna continuación desde la tercera familia origina una deuda positiva. La diferencia entre $\#\widetilde D_1$ y $\#D_1$ procede de conservar en la segunda tabla también los registros dominados. Para esta vía de comprobación bastan los conjuntos exactos.

Cada cambio fue una unidad positiva. En doce los únicos cambios fueron en $(76,27),(90,20),(103,16),(183,4)$. En dieciséis el único cambio de la segunda corrección fue en $(242,13)$. La suma de los dos conteos es útil en treinta. Si se sustituye en $b_*$ el mínimo del exceso por $1$ o por $\lceil y/(2r)\rceil$, en ambos ensayos la desigualdad suficiente falla en dos registros. Con el mínimo de la sección 4 ambos márgenes terminales mínimos son cero.

### Por qué se comprueban las correcciones y la tercera transmisión

En los siguientes caminos locales se dan las dos anchuras exteriores y las cinco interiores alternantes. Se comprueban los contactos entre las interiores. Sean $C_5$ la suma de las cinco anchuras interiores menos $5m$, y $g_i$ la diferencia de los precios $W^{(i)}$ de entrada y salida menos $C_5$.

| $(r,t)$ | Camino | $C_5$ | $(g_0,g_1,g_2)$ |
|---|---|---|---|
| $(12,10)$ | 55, 256, 62, 37, 255, 76, 27 | 86 | $(1,0,0)$ |
| $(16,9)$ | 12, 249, 178, 7, 239, 190, 8 | 143 | $(1,0,0)$ |
| $(16,9)$ | 9, 196, 232, 8, 184, 242, 13 | 142 | $(0,1,0)$ |

La última fila muestra que corregir un precio puede romper una igualdad en otro lugar. En treinta, para el precio final, tómese el camino
$$
 381,\quad 403,31,368,417,28,358,\quad 423.
$$
Sus excesos interiores son $(14,1,15,12,2,8)$, con conteos $(29,31,25,35,14,45)$. Los precios son $(8,-125,113,16,-132,111,22)$, las ganancias $(0,1,-1,1,-1,1)$. La deuda al final de cada una de las tres parejas es uno. `Pine.carry` deduce de los cuatro precios de los cortes pares que el registro $((358,8,45),423,2,1)$ pertenece a la tercera familia exacta. `Pine.thirdHeight` muestra que la siguiente baja debe tener exceso al menos 29 y vecino derecho de anchura al menos 49. Se refuta el vaciado en dos etapas para esta fórmula. La cadena no es una palabra cíclica deficitaria.

## 7. La elección entre las fases de CI

En doce se fija $H=(5,1,5)$ e $I=\{160,\ldots,173\}$. Una ruta `road` de $x$ a $y$ tiene capas interiores desde $x$ hasta $346-y$, con $H$ en ambos exteriores y conteos en los dos extremos a lo sumo 19. Respeta todas las condiciones interiores. Su coste es $b=\sum_{\rm interiores}(a_i-120)-115$. Un tramo `hand` de extremos $x,z$ termina en la propia anchura $z$.

Sea $B_x$ el máximo entre cero y las deudas de $D_1\cup D_2$ cuya alta tiene anchura $346-x$, conteo a lo sumo 19 y anchura siguiente 5. El cobro de $H$ en esa alta se anula. Para el valor cero puede usarse la capa auxiliar $(346-x,346-x,1)$. El control sobre la unión de las dos familias exactas y el control reducido dan $B_x=1$ en $162,164$ y cero en el resto. En los catorce puntos se obtiene
$$
 F(x)=W(346-x,5)+B_x+115=55+P_5(x),\qquad
 P_5(x)=\left\lfloor\frac{5(x-5)+3}{14}\right\rfloor-57.
$$

Se antepone a la ruta una $H$ y se elige antes de ella la capa que realiza el máximo en $x$. La suma de sus dos vecinos es $346$, y ambos contactos caben por la condición de conteo. Al otro extremo el precio se acota desde arriba por el máximo en $y$. El telescopado da $P_5(x)-P_5(y)\le b$ para toda ruta. `Pine.entry` y `Pine.pin` formalizan este paso bajo la regla de la sección 2 y la igualdad de frontera `aligned` comprobada numéricamente.

Para $z<173$ sea $\rho(z)=332-z$ y $J(z)=5$. Para $173$ se toma $\rho(173)=173$ y $J(173)=0$. Aplicando `Slate.asWay` al tramo y a su inverso se obtienen rutas de $x$ a $\rho(z)$ y de $z$ a $\rho(x)$ con costes $b+J(z)$ y $b+J(x)$. Sumando las cotas y usando `Slate.formula` se concluye
$$
 2b\ge U_3(x)+U_3(z),\qquad
 U_3(x)=\left\lfloor\frac{5(x-173)+3}{14}\right\rfloor+
        \left\lfloor\frac{5(x-173)+10}{14}\right\rfloor .
$$
Es `Pine.phaseThree`. La selección de esta fase cubre longitudes arbitrarias. La validación externa se concentra en los precios de pares y en los registros locales, sin enumerar tramos irreducibles. Como contraste, se reconstruyen también los siete periodos de CI, de longitudes $101,110,122,192,143,149,79$ en orden de $r=10$ a $16$, y se prueban sus contactos y saldos.

## 8. Reproducción y cuestión abierta

Desde `notes-108-109` de la rama analítica, con Lean 4.37.1, un compilador de C++17 y Python 3.10 o posterior con las aserciones habilitadas, se puede exportar el paquete de ejecución original y reproducir sus resultados.

```sh
python3 verify.py --export 108 nota-108
cd nota-108
sha256sum -c SHA256SUMS
sh reproduce115.sh
```

Se recompilaron desde un directorio limpio 90 módulos, nueve de ellos nuevos. De 42 consultas de axiomas, 40 usaron `propext`, `Classical.choice` y `Quot.sound`, una solo `propext` y una ninguno. El resultado se compara con `audit115.txt`. El control se reproduce y compara con `examples115.txt`. Las notas de contexto están enlazadas al principio. La [reproducción conjunta](../README.md) incluye además la segunda enumeración y los enlaces formales de esta edición.

Queda por sustituir el cálculo sobre pares de anchuras por una desigualdad uniforme que garantice el pago y el cierre de los registros, o por una construcción que los evite. Ni la cota de deuda ni la de longitud de los componentes de CV demuestran que la tercera familia baste para todo $r$. Los tres casos comprobados no resuelven el problema analítico general, tampoco los demás multiplicadores ni los rangos pequeños aún abiertos por esta vía.
