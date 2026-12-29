# Erdős 612(ii) · Una reserva que distingue los dos lados del corte

**Ivaj · Nota LVIII.** Investigación, redacción y formalización con asistencia de IA. Se demuestra una desigualdad de frontera y su uso simultáneo en todos los extremos. Queda por establecer el precio interior en los casos abiertos.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 58`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 58 --export nota-58` y entre en `nota-58`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Usamos los datos escalares de LVII, con $r\ge16$, $t\in\{7,8,9\}$ y $d=t(3r-1)$. Los enteros positivos periódicos $a_i,u_i$ de periodo común $n$ satisfacen
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad a_i/u_i+a_{i+1}/u_{i+1}\le2r .
$$
En cinco anchuras consecutivas $L,x,y,z,R$, denotemos por $p,q,w$ los excesos de $x,y,z$, y por $m=p+q+w-3t$, $c=rm+t-q$ los dos costes. Un corte $(A,B)=(a_{i+1},a_i)$ está marcado si $2(A+B)<d$. Escribamos $[u]_+=\max(0,u)$, $C_7=10,C_8=12,C_9=27/2$, $\lambda=2t-4$. Definimos
$$
 \begin{aligned}
 \mathcal B(A,B)&=\frac{r-1}{10}[d/2+2-C_t-A-B+[B/r-2]_+]_+,\\
 \mathcal D(A,B)&=\frac{r-1}{\lambda}[d/2-A-B-\lambda B/r]_+,\\
 \mathcal T(A,B)&=\max\{\mathcal B(A,B),\mathcal D(A,B)\}.
 \end{aligned}
$$
**Teorema.** Para deducir $\sum_i a_i\ge rtn$ basta exhibir un precio $P$ que satisfaga
$$
 \boxed{
 -\mathcal T(B,A)\le P(A,B)\le\mathcal T(A,B),\qquad
 P(R,z)-P(x,L)\le c .}
$$
La primera condición se exige en todo corte positivo marcado, la segunda en las ventanas de la palabra con ambos cortes marcados. Está permitido elegir $P$ en función de la palabra. La nueva reserva $\mathcal D$ es útil cuando $B$ es pequeño y queda poco de la reserva anterior $\mathcal B$. Se toma el máximo, de modo que no se gasta dos veces la contribución disponible.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 2. Una entrada

Sean $(x,L)$ sin marca y $(R,z)$ marcado. Escribamos $e=1/r$, $(X,Y,Z)=e(x,y,z)$, $h=Y/q-1$, $g=1-X/p$, $b=1-Z/w$, $j=y-d/2$, $v=ej$. De las ecuaciones de las ternas,
$$
 x+L=d+p-y,\quad R+z=d+w-y,\quad x+y+z=d+q.
$$
Por tanto $w<j\le p$, $Y=3t/2+(j-t/2)e$. Las condiciones de pareja dan $-1\le h\le\min(g,b)\le1$, $0\le Z\le w(1-h)$. El lema `Harbor.enough` de LVII da $q\ge6,\ p+q+w\ge3t+1$.

La contribución de entrada en LVII es
$$
 J=pg^2/2+(X+v)(g-h)+(3q/2+2w)h^2-2(v-we)h+
 2w(1+e+h)(b-h).
$$
Se sabe que $J\ge0$, que $2(1+e)e\mathcal B(R,z)\le J$ y que
$$
 2J\ge p+q-3t-(q-t)e+(3t-2q-(q+t)e)h+
        4w(1+e)-(3+3h+4e)Z .
$$
Demostraremos con $a=4/\lambda$ que
$$
 2J+4Z\ge a(j-1). \tag{1}
$$
Esto basta porque $d/2-R-z=j-w\le j-1$ y $(1+e)e(r-1)\le1$.

## 3. Eliminación de los parámetros laterales

Pongamos $P_0=p+w-1\ge\max(j,3t-q)$. Al añadir $4Z$ en la estimación de $2J$ aparece el grupo
$$
 (w-1)(3+4e)+(1-4e-3h)Z .
$$
Si el coeficiente de $Z$ es no negativo, el grupo se acota por abajo por cero. En caso contrario se sustituye $Z$ por $w(1-h)$. El coeficiente resultante de $w-1$ es no negativo porque $1-4e\ge0$ y $3h(1-h)\le3/4$. Lo que queda es al menos
$$
 (1-4e-3h)(1-h)\ge2/3-4e-(2-4e)h ,
$$
por $3(h-1/3)^2\ge0$. Usaremos, respectivamente, $(L_0,M)=(0,0)$ y $(2/3-4e,2-4e)$. En ambos casos
$$
 2J+4Z\ge P_0+3q-(2+e)Y+B(1+h)+D,
\qquad B=3t-te-M,\quad D=-6t+4+(2t+4)e+L_0+M.
$$
Tras restar $a(j-1)$ y multiplicar por $q$, el coeficiente de $P_0$ es $q$ y el de $j$ es $-b_0$, con
$$
 0\le b_0=aq+(2+e)qe-Be\le q .
$$
En efecto $0\le B\le27$, $2/7\le a\le2/5$, $q\ge6$, $e\le1/16$. Se puede sustituir $P_0=j=3t-q$, ya que el resto es
$(q-b_0)(P_0+q-3t)+b_0(P_0-j)\ge0$.

## 4. Una cuadrática y el cierre cíclico

En ese valor sea
$$
 U=3t/2+5te/2,\qquad A=2+2e+e^2+a,\qquad
 F=3t-(2+e)U-Be+D-a(3t-1).
$$
Con $Y=U-qe$ queda $Aq^2+Fq+BU\ge0$. Basta ver que $4ABU-F^2\ge0$. Es un polinomio en $e$ de grado cuatro. En las dos elecciones de $(L_0,M)$ y los tres valores de $t$, los coeficientes de grados dos, tres y cuatro son negativos y los valores en $0,1/16$ son positivos. La concavidad termina el argumento. Estos signos se pueden comprobar por expansión directa. El módulo `InletQuad` verifica la desigualdad en todo el intervalo mediante los productos $e^i(1-16e)\ge0$ para $i=1,2,3$. El control independiente imprime los cinco coeficientes por orden ascendente y el valor en $1/16$.

Se ha probado (1), y por tanto $2(1+e)e\mathcal T(R,z)\le J$. Para la salida se usa la ventana reflejada. El reparto entre ventanas es el de LVII, incluido en el archivo. En dos marcas a distancia tres se cargan los tres términos interiores y se usa la condición sobre $c$. En una sola marca se aplica la desigualdad de entrada o de salida, y sin marcas se carga cero. El reparto usa una vez cada coste de arista marcada y cada arista vecina de marca. De las restantes toma a lo sumo dos mitades de un coste no negativo. Al rotar tres posiciones se cancelan todos los precios, aun con periodo coprimo con tres. Se obtiene
$$
 0\le2(1+e)(3-e)\left(\sum_i a_i-rtn\right).
$$
`Inlet.route`, `allPaid` y `fromNew` realizan la suma con el convenio $f=-P$. Los lemas incluyen los dos extremos y los empalmes alrededor del ciclo.

## 5. Comparación y alcance

En las dos palabras de la tercera nota de transporte orientado, los tramos elegidos tienen extremos reflejados. Comparamos solo los valores de frontera, en la escala entera $c=rm+t-q$.

| $r$ | $(A,B)$ | $\sum c$ | $2\mathcal B+\sum c$ | $2\mathcal D+\sum c$ |
|---|---|---|---|---|
| 17 | $(210,4)$ | $-4$ | $-4$ | $1620/119$ |
| 20 | $(247,3)$ | $-25$ | $-49/5$ | $398/35$ |

El cálculo se refiere a los extremos y al saldo comunicado en esa nota. La marca interior de aquella construcción es distinta. No se presupone que los tramos enteros sean excursiones con la marca actual, ni se obtiene de estas comparaciones el precio para toda palabra.

La verificación de los cinco módulos nuevos y sus ocho dependencias se realizó desde las fuentes con Lean 4.37.1. En las 16 consultas de axiomas aparecen solo `propext`, `Classical.choice` y `Quot.sound`. Para reproducirla con Lean y Python 3 en la ruta se ejecuta en la carpeta extraída

```sh
sha256sum -c SHA256SUMS
sh reproduce65.sh
```

En particular, el teorema no afirma la existencia de un precio interior para los multiplicadores ocho y nueve en todos los rangos. Tampoco sustituye las pruebas geométricas auxiliares de las notas previas.
