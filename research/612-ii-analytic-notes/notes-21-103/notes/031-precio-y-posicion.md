# Erdős 612(ii) · El coste de trasladar una dirección fuera de su región

**Ivaj · Nota XXXI.** Trabajo asistido por IA. Se emplean la reducción escalar de Ivaj y las notas XI, XXI y XXVII. En la elección inicial de las series se usó optimización numérica. La prueba solo requiere las fórmulas enteras siguientes. La v30 y la triangulación de la quinta nota no intervienen.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 31`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 31 --export nota-31` y entre en `nota-31`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

El criterio de la sección 6 de XXVII es una implicación válida, pero **sus hipótesis son incompatibles** en cada rango $r=10000k$, $k\ge1$, y en todo $r\ge10\,000\,000$. Basta una sola de las direcciones del polígono de los pasos grandes. La terna $(17,11,1)$ logra un coste dos cerca de la frontera. Si se le concede ese coste en el interior se obtiene una contradicción con las condiciones de los pasos de suma a lo sumo 28 y la reserva de extremos, incluso para precios enteros arbitrarios con un denominador común por rango.

Damos tres umbrales óptimos para la componente de cambio de suma y una versión del criterio que separa esa terna y su reflejo. Los pasos restantes tienen un polígono exacto de trece vértices. El nuevo criterio paga cualquier combinación de pasos **si existe el precio exigido**. No se ha demostrado esa existencia. La contradicción es una obstrucción a un método y no una palabra deficitaria.

## 2. Notación

Fijamos $t=9$, $r\ge16$, $d=27r-9$. En una palabra de enteros positivos, $u_i=a_{i-1}+a_i+a_{i+1}-d>0$, $k_i=\lceil a_i/u_i\rceil\le 2r$, y se exigen los contactos
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
El objetivo escalar es $\sum_i a_i\ge9rn$ en todo periodo $n>0$. Se usa la equivalencia previa citada en XXX. Un corte positivo $(A,B)$ está marcado cuando $A+B+9<14r$ y $A+B+\max(A,B)<d$. Se escribe $S=A+B,\ D=A-B$.

En las cinco capas $L,x,y,z,R$ denotamos por $p,q,w$ los excesos en $x,y,z$. Para un paso $X=(x,L)\to Y=(R,z)$ entre dos marcas se tiene
$$
 y=d+p-x-L,\qquad R=x+w-q,\quad z=L+q-p,\qquad
 qx\le p(2rq-y),\quad qz\le w(2rq-y).
$$
Estas condiciones, las dos marcas y la positividad definen `Jump`. Son necesarias por los contactos. El coste y las dos componentes del desplazamiento son
$$
 m=p+q+w-27,\qquad U=S(X)-S(Y)=p-w,\qquad V=D(X)-D(Y)=2q-p-w .
$$

El precio $P$ de XXVII está a escala $K>0$. En cada marca $X$ y su reflejo $X^*=(B,A)$ se pide
$$
 -KH(X^*)\le P(X)\le KH(X),\qquad
 H(X)=\frac{\max(r[M(X)-30]_+,11r-12B)-4(A-B)}{4(3r-1)},
$$
$$
 M(X)=\min(28r-18-2A-2B,d-2A-B,d-A-2B).
$$
Para todo paso con $m\le1$ se pide $P(Y)-P(X)\le Km$. El paso reflejado $Y^*\to X^*$ tiene el mismo coste. Por tanto $O(X)=P(X)-P(X^*)$ cumple
$$
 O(Y)-O(X)\le2Km.
$$
La tercera condición de XXVII pide, para cada cuerda entre marcas, una mayoración del incremento de $P$ por $aU+bV$ con $8|a|+2b\le K$ y otras cinco restricciones. Aquí se permitirá incluso que $a,b$ dependan de la cuerda, con solo esta desigualdad.

## 3. Una traslación imposible

Tomemos enteros
$$
 k\ge1,\qquad 10000k\le r\le10010k,\qquad
 c=\left\lfloor\frac{27(r-10000k)-13}{25}\right\rfloor .
$$
Se tiene $-1\le c\le11k$. Sirve $k=\lfloor r/10000\rfloor$ si $r\ge10\,000\,000$.

Empezamos en $X_0=(131609k+12c,6782k+c)$. Se cumple $4\le d-2A-B\le28$ y $H(X_0)\le0$. En particular $O(X_0)\le0$. En las filas siguientes multiplicamos las repeticiones por $k$ y añadimos $c$ solo en la primera fila. Las coordenadas de llegada se multiplican por $k$ sin otro ajuste. La fila 6, indicada con un asterisco, es **una cuerda artificial**, no una serie de ventanas válidas.

| Fila | $p,q,w$ | Repeticiones base | $A$ final | $B$ final |
|---|---|---|---|---|
| 1 | 14, 13, 1 | 3302 | 91985 | 3480 |
| 2 | 11, 15, 1 | 260 | 88345 | 4520 |
| 3 | 14, 13, 1 | 235 | 85525 | 4285 |
| 4 | 12, 14, 1 | 1003 | 72486 | 6291 |
| 5 | 10, 15, 1 | 170 | 70106 | 7141 |
| 6* | 17, 11, 1 | 1190 | 58206 | 1 |
| 7 | 10, 15, 1 | 618 | 49554 | 3091 |
| 8 | 9, 15, 1 | 46 | 48910 | 3367 |
| 9 | 11, 14, 1 | 287 | 45179 | 4228 |
| 10 | 9, 15, 1 | 162 | 42911 | 5200 |
| 11 | 7, 16, 1 | 98 | 41441 | 6082 |
| 12 | 6, 17, 1 | 32 | 40929 | 6434 |
| 13 | 8, 15, 2 | 412 | 35573 | 9318 |
| 14 | 6, 16, 2 | 241 | 32199 | 11728 |
| 15 | 5, 17, 2 | 134 | 30189 | 13336 |
| 16 | 7, 15, 3 | 76 | 29277 | 13944 |
| 17 | 6, 15, 3 | 71 | 28425 | 14583 |
| 18 | 5, 16, 3 | 249 | 25188 | 17322 |
| 19 | 4, 17, 3 | 77 | 24110 | 18323 |
| 20 | 5, 15, 4 | 95 | 23065 | 19273 |
| 21 | 4, 16, 4 | 158 | 21169 | 21169 |

La fila 6 va de $E=(70106k,7141k)$ a $F=(58206k,k)$. La primera parte de la trayectoria cuesta $3367k+c$ y la última cuesta $-5762k$. Puesto que el corte final está en la diagonal, $O$ vale cero allí. Así
$$
 O(E)\le2K(3367k+c),\qquad O(F)\ge2K\cdot5762k,
 \qquad \boxed{O(F)-O(E)\ge2K(2395k-c)>2K\cdot2380k.}
$$
Ahora $F-E=1190k(-10,-6)$ y $(U,V)=1190k(16,4)$ en esta cuerda. La restricción $8|a|+2b\le K$ implica $P(F)-P(E)\le2380kK$ y, en la cuerda reflejada, $P(E^*)-P(F^*)\le2380kK$. Contradicción. No se ha supuesto antisimetría del precio.

### Verificación de las veinte filas físicas

Para una fila de $n$ copias que parte de $(A,B)$ escribimos
$$
 x=A-i(q-w),\quad L=B+i(q-p),\quad y=d+p-x-L,\quad R=x+w-q,\quad z=L+q-p
 \qquad (0\le i<n).
$$
Sea $v=1$ hasta la fila 13, $v=2$ en 14 a 16, $v=3$ en 17 a 20 y $v=4$ en 21. Se verifica la positividad, ambas marcas y
$$
 v(x+p-1)+p(L+v-1)\le2rvp,\quad q(x+p-1)+p(y+q-1)\le2rqp,
 \quad q(z+w-1)+w(y+q-1)\le2rqw .
$$
Al sustituir en cada fila se trata de desigualdades afines en $i$. Bastan los extremos $0,n-1$. Los lemas `row1` a `row21`, omitiendo `row6`, comprueban todo el intervalo por aritmética entera y la llegada al corte anunciado. Las desigualdades implican que cada pareja de techos suma a lo sumo $2r$, por $\lceil x/p\rceil\le(x+p-1)/p$. En los empalmes interiores el exceso lateral previo es al menos $v$, y $w\ge v$ dentro de cada fila.

Se cierra **por separado** cada tramo escribiendo la segunda coordenada inicial, después las ternas $x,y,z$, la primera coordenada final y dos letras $d$. Las dos letras de extremo y las dos de relleno tienen recuento uno. Los contactos con ellas quedan cubiertos por las mismas cotas. Las ecuaciones de exceso son las del paso. Esta realización como dos palabras se argumenta en papel. Para $r=10000$ los controles independientes verifican los 14 911 y 8272 lugares de las dos palabras y también sus inversiones. La exigencia normalizada es $2396$ frente a $2380$.

## 4. Tres umbrales exactos

Sea $s=x+z$. Para $m\ge2$ se tienen las cotas anidadas
$$
 \frac{|U|}m\le
 \begin{cases}
 13/2 & 3s<16r+64,\\
 7 & 5s<51r+51,\\
 15/2 & 7s<90r+36,\\
 8 & \text{siempre}.
 \end{cases}
$$
En la fórmula se toma la primera condición aplicable.

En efecto si $m\ge3$ se tiene incluso $3|U|\le17m$. Por simetría basta $p\ge w$. Usamos $|U|\le p+w-2=m+25-q$. Para $q\ge11$ concluimos con $m\ge3$. Para $7\le q\le10$ se usan respectivamente $p+w\ge99,38,26,21$, de `Mid.below` en XXVII, que también da $q\ge7$.

Si $m=2$ queda $q\ge11$, $|U|\le27-q$. Sumando las dos desigualdades de pareja con $p+w=29-q$ resulta
$$
 (29-2q)s\ge(29-q)((27-2q)r+q-9).
$$
Para $q=11,12,13$ esta es exactamente la condición de entrada de los tres umbrales. Para $q\ge14$ se tiene $|U|\le13$.

**Optimalidad.** En la siguiente familia $w=1$, $x=ph$, $z=h$, $L=h+p-q$, $R=ph+1-q$, $y=d+q-x-z$.

| $p,q$ | $r$ | $h$ | Condición |
|---|---|---|---|
| $17,11$ | $7j+1$ | $5j+1$ | $j\ge3$ |
| $16,12$ | $5j-1$ | $3j$ | $j\ge4$ |
| $15,13$ | $3j-4$ | $j$ | $j\ge7$ |
| $14,14$ | $j$ | $1$ | $j\ge16$ |

Los tres primeros ejemplos alcanzan sus umbrales con igualdad y fuerzan la cota inmediatamente superior. La última fila fuerza la cota interior. La palabra $[L,x,y,z,R,d,d]$ satisface todos los contactos. Las tres primeras filas tienen recuentos $h,2r-h,h$ en el interior. La última cumple las mismas cotas superiores. Las demás letras tienen recuento uno. `CoastWords` y `CoastTouch` verifican las siete condiciones enteras y las dos marcas para cada parámetro.

La traslación de la sección 3 queda así localizada. Una ventana $(17,11,1)$ exige $7(x+z)\ge90r+36$. Cada intento de aplicar esa ventana a un punto intermedio $x=70106k-10j,\ L=7141k-6j,\ 0\le j<1190k$, da $z=L-6$ y viola la condición.

## 5. Criterio con la posición de una sola terna

Para la terna $(17,11,1)$ se tiene exactamente la región siguiente en el modelo de parejas
$$
 x\ge11,\quad z\ge1,\quad X=(x,z+6),\quad Y=(x-10,z)\quad\text{marcados},
$$
$$
 7(x+z)\ge90r+36,\qquad 11z\le x+z-5r-2,\qquad 11x\le17(x+z-5r-2).
$$
La equivalencia se obtiene con $y=27r+2-x-z$. Esta es una condición necesaria para las palabras físicas. Se exige $P(Y)-P(X)\le2K$ y $P(X^*)-P(Y^*)\le2K$ solo en esta región.

Para las demás ternas de coste al menos dos, excluyendo también el reflejo, la envolvente de $(U/m,V/m)$ tiene exactamente los siguientes vértices y sus reflejos en la primera coordenada
$$
 (0,26),\quad(15,7)/2,\quad(14,4)/2,\quad(19,-1)/4,\quad
 (25,-9)/9,\quad(35,-23)/20,\quad(32,-22)/19.
$$
Las caras se describen poniendo $u=|U|$ en
$$
\begin{gathered}
 3u+V\le26m,\quad 3u-V\le19m,\quad u-V\le5m,\quad 27u-71V\le146m,\\
 27u-185V\le260m,\quad 3u-25V\le34m,\quad -19V\le22m .
\end{gathered}
$$
Las caras segunda y tercera sustituyen la antigua $9u-13V\le46m$. Para comprobarlas, tomamos $p\ge w$. Si $q\ge12$ basta $m\ge2$ y $w\ge1$. Para $q=11$ se usa $w\ge2$ cuando $m=2$ y $w\ge1$ si $m\ge3$. Para $7\le q\le10$ se utilizan los cuatro límites de la sección 4. Las otras caras provienen de XXVII. Los dos nuevos vértices se alcanzan en rango 10 000 con las cinco primeras letras siguientes, seguidas cada vez por dos copias de $d$.

| $(p,q,w)$ | $L,x,y,z,R$ |
|---|---|
| $(16,12,1)$ | $6254,100000,163753,6250,99989$ |
| $(16,11,2)$ | $14405,115200,140402,14400,115191$ |

Las realizaciones restantes se conservan de XXVII. Las aristas sucesivas son las caras indicadas y el origen está dentro del polígono. El lema `sharp` da la equivalencia exacta de cotas lineales por descomposición entre dos vértices consecutivos y comprobación de los ejemplos. Así se obtienen las siete condiciones
$$
 \begin{gathered}
 26b\le K,\quad 15|a|+7b\le2K,\quad14|a|+4b\le2K,\quad 19|a|-b\le4K,\\
 25|a|-9b\le9K,\qquad35|a|-23b\le20K,\qquad32|a|-22b\le19K.
 \end{gathered}
$$
Para la dirección artificial $(16,4)$, el máximo de $16a+4b$ pasa de $2K$ a $12K/5$. En efecto, se suman las restricciones de los vértices $(14,4)/2$ y $(19,-1)/4$ con coeficientes $46/45$ y $4/45$ sobre las desigualdades sin dividir. Se alcanza con $(a,b)=(K/5,-K/5)$. Desaparece la contradicción numérica de la sección 3 para esa cuerda. Esto no asegura la existencia de una función global.

**Ensamblaje.** Se conserva la reserva y el pago de las sumas hasta 28. Además del pago directo en la región de $(17,11,1)$ y su reflejo, se pide que el incremento de $P$ en cada cuerda de marcas admita una mayoración $aU+bV$ con las siete restricciones nuevas. Entonces cada paso entre marcas paga su coste, con lo que la suma en una cadena es al menos $-H(X_0)-H(X_f^*)$. La extracción cíclica `Spine.fromChecks` y `Sweep.negative` de XXI y anteriores lo contradice si la palabra tiene déficit. `Coast.gatedBound` prueba esta implicación desde las hipótesis escalares. Las funciones en Lean tienen valores enteros a escala $K$, y se admite denominador común positivo para las dos pendientes de cada cuerda.

## 6. Reproducción y estado

En una extracción limpia del archivo, con Python 3 y Lean 4.37.1 en la ruta, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce36.sh
```

El paquete reúne 107 dependencias y doce módulos nuevos. Las 63 consultas de axiomas en `Audit36.lean` dan dos sin axiomas y 61 con `propext`, `Classical.choice` y `Quot.sound`. `CoastData` a `CoastBreak` prueban las veinte series y la contradicción. `CoastSpan` a `CoastTouch` prueban los umbrales, el polígono y los ejemplos. `CoastTest` y `CoastLoop` contienen la región exacta en el modelo de parejas y el nuevo criterio. `controls36.py` comprueba por separado los ejemplos físicos y las series en tres rangos, sin unir los dos tramos.

La obstrucción afecta incluso a precios arbitrarios, pero solo si se exige la cota particular de XXVII fuera de las posiciones que la justifican. No impide pagar cada paso donde realmente existe. Falta construir un precio para el criterio modificado, debilitarlo más o probar el balance global de otra forma. El caso nueve y la clasificación analítica completa siguen pendientes.
