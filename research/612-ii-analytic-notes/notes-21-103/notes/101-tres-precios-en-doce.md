# Erdős 612(ii) · Tres precios de frontera para el rango doce

**Ivaj · Nota CI.** Asistencia de IA en investigación, construcción de ejemplos, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 101`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 101 --export nota-101` y entre en `nota-101`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultado y alcance

En $(r,t)=(12,10)$ se obtiene una equivalencia con tres desigualdades alternativas sobre tramos abiertos entre capas de anchura cinco. Cada desigualdad admite cualquier mezcla interior. Basta demostrar una de ellas con el mismo precio para todos los tramos irreducibles. La implicación recíproca también vale. Se trata de los teoremas **`Slate.twelve` y `Slate.obstruction`**. Falta demostrar que una de las tres desigualdades es universal.

En los seis rangos $10,11,13,14,15,16$ se construyen palabras con déficit de anchura exactamente uno para $t=10$. Se obtiene una palabra admisible con igualdad y un tramo de contribución positiva en $r=12$. El criterio y las siete construcciones se verifican en Lean. Las excepciones negativas de $10,11,13,14,15$ ya se trataban en XXXII. Se usan aquí arcos con una misma regla de enlace, que también da las conexiones de la prueba de necesidad. La nota continúa la cirugía de `Boxes` y `Seat` y las construcciones de LXV y XCV. No presupone monotonía entre multiplicadores ni usa los certificados de la clasificación computacional.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Para $d=t(3r-1)$, una palabra admisible de periodo $N>0$ consta de enteros $1\le a_i\le 2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$ y $j_i=\lceil a_i/u_i\rceil\le2r$ que cumplen
$$
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit de anchura es $\Delta=rtN-\sum a_i$. `Large.Counter` significa que existe una palabra admisible con $\Delta>0$.

## 1. Un impuesto con residuo exacto

Se elige un entero $m\ge1$, se pone $B=3m-1$ y se define
$$
 D_i=a_{i+1}-a_i,\qquad h_i=a_{i+1}-m u_{i+1}-(r-m)t .
$$
Por sustitución,
$$
 h_i=B(rt-a_{i+1})+m(D_i-D_{i+1}).
$$
En una vuelta $\sum h_i=B\Delta$. En tres capas de excesos $p,q,w$ la suma es $q-t+m(3t-p-q-w)$. En toda cadena de un corte $i$ a un corte $j$ la suma $\delta$ satisface
$$
 \delta\equiv\theta(D_i)-\theta(D_j)\pmod B,
 \qquad \theta(D)=(mD+c)\bmod B\in[0,B-1].
$$
Así, $\delta\le\theta(D_i)$ implica $\delta\le\theta(D_i)-\theta(D_j)$, pues la diferencia entre ambos miembros es múltiplo de $B$ y menor que $B$. Esta desigualdad se suma alrededor del ciclo. El mismo $c$ debe servir en todos los cortes. Los resultados `one`, `triple`, `scaled`, `barrier` y `safe` de `E612.Slate` lo demuestran para cualquier partición. Solo necesitan la ley de ternas y la periodicidad de las anchuras para el cierre.

### Aplicación con $m=5$ y $t=10$

Sea $H$ una capa de anchura cinco y exceso uno. Un arco empieza en $(x,L)=(5+D,5)$ y lee sucesivamente las tres anchuras $x,y,z$ calculadas mediante
$$
 z=L+q-p,\quad y=30r-10+q-x-z,\quad R=x+w-q,\quad
 (x,L)\longleftarrow(R,z).
$$
Se termina en $(5,5+E)$. Se escribe una capa $H$ y se repite $k$ veces el enlace que escribe $(30r-14-b,b+14,5)$ y sustituye $b$ por $b+14$, empezando en $b=5+E$. La capa $H$ enlaza con el arco siguiente si
$$
 E+D_{\rm sig}+14k=30r-24,\qquad k\in\mathbb Z_{\ge0}.
$$
Cada enlace tiene excesos $15,15,1$ y aporta cero al impuesto. La primera $H$ aporta $50-10r$. Con $G=\sum(30-p-q-w)$ en el arco se obtiene
$$
 3\delta=D+E+14G+150-30r=D-D_{\rm sig}+14(G+9-k),
 \qquad \sum_{\rm arcos}\delta=14\Delta.
$$
La identidad se deduce también de $D+E=\sum(2q-p-w)$. Las ecuaciones de cierre no garantizan los contactos. Estos se verifican en cada construcción.

| $r$ | Periodo | $D,E$ sucesivos | $\delta$ sucesivos | $\Delta$ |
|---|---:|---|---|---:|
| 10 | 101 | $(58,58),(64,64)$ | $12,2$ | 1 |
| 11 | 110 | $(57,57),(81,81)$ | $6,8$ | 1 |
| 12 | 122 | $(97,97),(57,57)$ | $4,-4$ | 0 |
| 13 | 192 | $(98,101),(97,97),(101,100)$ | $5,8,1$ | 1 |
| 14 | 143 | $(98,98),(88,88)$ | $8,6$ | 1 |
| 15 | 149 | $(98,108),(122,118)$ | $6,8$ | 1 |
| 16 | 79 | $(116,116)$ | $14$ | 1 |

La construcción en doce muestra por qué se debe conservar el residuo. El arco con $D=E=97$ gana cuatro. Repetirlo solo requeriría $14k=336-194=142$, imposible. El de $D=E=57$ paga los cuatro sobrantes, y ahora los dos enlaces tienen longitud $k=13$. `Slate.neighbors`, `Slate.tie` y los ejemplos de `SlateAt` y `SlateTie` verifican los signos, las longitudes y los contactos. Las listas de ternas se dan allí y en el control independiente. La interpretación por impuestos se calcula a partir de las identidades anteriores.

## 2. Tramos entre dos capas de anchura cinco

Se fija $r=12,t=10,d=350$. Un tramo contiene una lista de capas con anchuras, excesos y recuentos, limitada por dos copias exteriores de $H=(5,1,5)$. En toda la lista se exige la condición completa de palabra con esas capas exteriores. Los extremos de la lista deben tener recuento a lo sumo 19. Con ello queda pagado el contacto de una $H$ siempre que sus dos vecinos sumen 346. Escribimos
$$
 I=\{160,\ldots,173\},\qquad b=\sum_{\rm lista}(a_i-120)-115.
$$
El coste incluye una sola $H$. Distinguimos dos orientaciones.

* `road` de $x$ a $y$, con $x,y\in I$, empieza en $x$ y termina en $346-y$.
* `hand` de extremos $x,z\in I$ empieza en $x$ y termina en $z$.

Las rutas `road` se concatenan sumando costes siempre que coincidan las etiquetas de salida y entrada. La anchura y el exceso de la $H$ interpuesta son exactos, y sus vecinos tienen recuento a lo sumo 19. Una vuelta de coste negativo da una palabra con déficit. Escribimos `way` cuando no fijamos la longitud de `road`.

### Cómo se incluyen las palabras sin tales cortes

Toda palabra con déficit proporciona una ruta de 173 a 173 de coste negativo. Se leen 2500 vueltas completas con coste a lo sumo $-2500$, y se denominan $A,B$ las dos capas que las flanqueaban. Se dejan en su sitio sus anchuras y se rodea la lista por
$$
 H,\ 173,\ 700,\ A,\quad \text{vueltas},\quad B,\ 700,\ 173,\ H.
$$
Si la primera anchura interior es $X$, el nuevo exceso en $A$ es $350+A+X$. Como la anchura sustituida por 700 era a lo sumo 700, el exceso crece o queda igual. El contacto visto desde $X$ solo mejora. El recuento en $A$ pasa a uno y queda holgura $350+X$, suficiente para la demanda de $X$. La capa 700 tiene exceso $350+173+A$ y recuento uno o dos. La 173 tiene exceso 528 y recuento uno. Los contactos de estas capas quedan pagados. Lo mismo vale en el otro extremo. El aumento de coste es
$$
 A+B+2(173+700)-6\cdot120-115=A+B+911\le2311.
$$
Esto prueba `Slate.cover`. El número 2500 solo se usa para dominar esa constante. No se impone una cota sobre el periodo.

## 3. Por qué solo hay seis potenciales enteros normalizados

Supongamos que no hay palabra deficitaria. Sea $F(x)$ el menor coste de una ruta desde $x$ hasta 164. Entre $x$ e $y$ siempre sirve la lista $(x,700,700,346-y)$ con las $H$ exteriores. Volver de 164 a $x$ por una de esas listas da una cota inferior para los costes de ida, pues los ciclos tienen coste no negativo. El mínimo existe por integridad y
$$
 F(x)-F(y)\le b\quad\text{en cada ruta de }x\text{ a }y. \tag{1}
$$
Esto es `Slate.dual`.

Pongamos
$$
 P(x)=\left\lfloor\frac{5(x-5)+3}{14}\right\rfloor-57.
$$
Agrupamos los extremos en el orden indicado.
$$
 C_0=(164,170),\quad C_1=(173,167,165),\quad C_2=(162,168),
 \quad C_3=(171),\quad C_4=(160,163,166,169,172),\quad C_5=(161).
$$
Las doce rutas dentro de los cuatro grupos no unitarios que recorren sus elementos circularmente en ese orden tienen coste $P(x)-P(y)$. Son construcciones explícitas, no mínimos obtenidos por búsqueda. Sumando (1) se fuerza igualdad en las doce y $F-P$ es constante en cada grupo. Denotemos estas constantes por $V_j$.

Las seis rutas $164\to173$, $173\to168$, $168\to171$, $171\to160$, $172\to161$, $161\to164$ tienen costes $-3,1,-1,4,4,0$. Así,
$$
 V_0\le V_1\le V_2\le V_3\le V_4\le V_5\le V_0+1.
$$
Los $V_j$ son enteros. Al restar $F(164)$ solo quedan seis alternativas
$$
 F_k(x)=P(x)+{\bf1}_{j>k}\qquad(x\in C_j,\ 0\le k\le5).
$$
El coste de cada ruta se comprueba directamente mediante `SlateCheck` y `SlateTests0` a `SlateTests2`. Las 18 rutas se describen por una lista central de ternas y enlaces en los dos extremos. No se necesita exhaustividad de ningún conjunto de rutas. `Slate.form` y `Slate.six` prueban la deducción.

## 4. La inversión deja tres precios simétricos

Sea $\rho(173)=173$ y $\rho(x)=332-x$ para $160\le x\le172$. Definimos $J(173)=0$, $J(x)=5$ en los demás casos. De un tramo `hand` de extremos $x,z$ y coste $b$ se obtiene una ruta de $x$ a $\rho(z)$ de coste $b+J(z)$. Si $z=173$ ya está hecha. En otro caso se añaden $H,346-z,z+14$ y se termina ante una nueva $H$. La pareja tiene excesos 15, suma 360 y recuentos 12 o 13. La holgura de cada miembro paga el solapamiento con el otro. El incremento de coste es $5+360-360=5$.

También se puede invertir el tramo. Sumando (1) para ambas orientaciones,
$$
 2b\ge U(x)+U(z),\qquad U(x)=F_k(x)-F_k(\rho(x))-J(x).
$$
Para $s=5(x-173)$ escribimos
$$
 T_c(x)=\left\lfloor\frac{s+c}{14}\right\rfloor+
        \left\lfloor\frac{s+13-c}{14}\right\rfloor.
$$
Sustituyendo en las catorce entradas quedan exactamente las tres expresiones
$$
 \begin{aligned}
 U_2(x)&=T_3(x)+{\bf1}_{x\in\{162,168\}}-{\bf1}_{x\in\{164,170\}},\\
 U_3(x)&=T_3(x),\qquad U_4(x)=T_4(x).
 \end{aligned}
$$
La primera corresponde a $k=0,1$, la segunda a $k=2,5$ y la tercera a $k=3,4$. Para toda opción se verifica
$$
 U_i(x)+U_i(\rho(x))+2J(x)=0. \tag{2}
$$
Es la cancelación exacta de la frontera. Véanse `Slate.asWay`, `revHand`, `formula`, `balance` y `symmetric`.

## 5. Qué queda por demostrar

Un tramo `hand` de extremos $x,z$, longitud $n$ y coste $b$ se puede descartar en cualquiera de los dos casos siguientes.

* Hay otro tramo con los mismos extremos, longitud menor y coste a lo sumo $b$.
* Hay tramos de extremos $x,y$ y $\rho(y),z$ de longitudes ambas menores que $n$ y costes $c,d$ con $c+d+J(y)\le b$.

Se llama irreducible al que queda, en el sentido de `Slate.bare`. Se permiten sustituciones. Los dos tramos más cortos no tienen que estar contenidos en el original. Si ambos satisfacen la misma cota, al sumarlas y aplicar (2) se obtiene la del tramo descartado. Por inducción fuerte se concluye la equivalencia
$$
 \boxed{\neg\,\mathrm{Counter}(12,10)\iff
   \exists i\in\{2,3,4\}\ \ \forall\,\text{tramos irreducibles},\
          2b\ge U_i(x)+U_i(z).}
$$
En efecto, la necesidad se demostró en las secciones 3 y 4. La suficiencia resulta al aplicar la inducción al tramo de 173 a 173 de la sección 2, ya que $U_i(173)=0$. En particular una refutación exigiría un fallo para cada uno de los tres precios. Estos fallos podrían ocurrir en tramos diferentes.

No se ha demostrado una cota sobre la longitud de los tramos irreducibles ni que uno de los tres precios sirva en todos ellos. No basta elegir $i$ por separado en función de cada tramo. Las construcciones de rutas fuerzan las opciones de precio y no limitan el interior de los tramos a la familia constructiva de la sección 1. En particular sigue pendiente controlar los contactos interiores en el criterio. El presente resultado no demuestra por sí solo el signo positivo en doce ni la clasificación completa.

## 6. Reproducción

Con Lean 4.37.1 y Python 3 con las aserciones activas, desde la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce108.sh
```

El paquete incluye ocho dependencias y 25 módulos nuevos. Se recompilaron los 33 desde una carpeta limpia. Se revisaron 84 consultas de axiomas, 61 con `propext`, `Classical.choice` y `Quot.sound`, 22 solo con `propext` y una sin axiomas. El guion compara la salida con `audit108.txt` y `examples108.txt`. Las fórmulas y los ejemplos se prueban en el núcleo de Lean, incluyendo aritmética finita explícita para las construcciones y para la simplificación de los precios. El control de Python reconstruye las palabras y las rutas, verifica cada contacto y calcula los impuestos y holguras sin consumir resultados de Lean. La búsqueda exploratoria de rutas no forma parte de la prueba. Se adjuntan las notas LXV y XCV como contexto.
