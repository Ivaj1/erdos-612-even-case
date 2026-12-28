# Erdős 612(ii) · Una interacción necesaria en el multiplicador nueve

**Ivaj · Decimocuarta nota analítica · Borrador para revisión.** Investigación, redacción y verificación asistidas por IA. Se parte de los precios por corte de las notas tercera, octava y novena de Ivaj y se estudia el alcance de las simplificaciones que funcionan en los multiplicadores tres y cuatro.

## Resultado y alcance

Para $t=9$ y todo $r\ge105$ se construyen tres cadenas de pasos marcados que se realizan dentro de palabras cíclicas con **todos los contactos enteros**. Las cadenas obligan a cualquier precio válido en la reserva de abajo a respetar una desigualdad conjunta de cuatro términos. Tiene dos consecuencias.

1. Se excluyen los precios $F(A,B)=f(A)+g(B)+H(A,B)$ con $H$ simétrica, aunque las tres funciones dependan del rango y se permitan irregularidades arbitrarias.
2. Se excluye también el recorte por la reserva de **cualquier** función creciente por inclusión del intervalo $[B,A]$ en el sector $A\ge B$, aplicado a la parte antisimétrica del precio. Esto incluye la diferencia de dos valores de una misma función creciente, recortada en la zona exterior.

En ambas clases se obtiene una distancia uniforme de orden al menos $r^2$ en la escala de esta nota. La construcción explica por qué un precio separable puede controlar un tramo marcado entero y aun así fracasar al empalmarlo. Se limita a los métodos con la reserva indicada y transferencia local. No excluye otros potenciales, otros repartos entre ventanas ni la demostración de la desigualdad de diámetro.

## 1. Hipótesis y unidades

Fijamos $d=27r-9$. Los cortes son pares de enteros positivos $(A,B)$, con la anchura siguiente en primera posición. Un corte está marcado cuando
$$
 A+B+9<14r,\qquad A+B+\max(A,B)<d.
$$
En una ventana $(L,x,y,z,R)$, con excesos $p,q,w$ en $x,y,z$, se tiene
$$
 x+y+z=d+q,\quad R=x+w-q,\quad L=z+p-q .
$$
Suponemos que el precio $F$ satisface en los cortes marcados
$$
 -V(B,A)\le F(A,B)\le V(A,B),
$$
donde
$$
 V(A,B)=\max\big\{r[\min(28r-18-2A-2B,27r-9-A-B-\max(A,B))-30]_+,\ 11r-12B\big\}.
$$
En un paso con los dos cortes marcados exigimos
$$
 F(R,z)-F(x,L)\le12\big(r(p+q+w-27)+9-q\big).\tag{1}
$$
Basta suponer (1) cuando las cinco anchuras son positivas, los excesos son positivos y, asignando provisionalmente $w,p,q,w,p$ a esas cinco capas, para cada pareja vecina de anchuras $a,b$ y excesos $u,v$ se cumple
$$
 av+bu\le (2r-1)uv.\tag{2}
$$
Esto refuerza las parejas habituales. Implica $\lceil a/u\rceil+\lceil b/v\rceil\le2r$, luego los contactos enteros de las capas interiores. También se pueden usar directamente los pasos concretos de la sección 2 y sus reflejos si solo se exige (1) en palabras admisibles.

La escala es la de `Seams.cost` multiplicado por 12, con la reserva `Mixed.reserve`. Un cambio de signo convierte la orientación del precio de `Charges.limit` a la usada aquí. La parte antisimétrica $P(A,B)=(F(A,B)-F(B,A))/2$ satisface las mismas hipótesis, por reflexión e inversión del paso. El argumento es válido sobre los reales. Lean verifica la versión racional, incluida la existencia de las palabras y la comprobación de sus contactos.

## 2. Tres caminos

Definimos
$$
 N=\left\lfloor\frac{5r-40}{484}\right\rfloor,\qquad Z=\lceil 2r/3\rceil,\quad
 X=13r-10,\quad X'=X-44N,\quad U=r+44N,\quad Z'=Z+12N .
$$
Se tiene $N\ge1$. Partimos de los siguientes cortes y repetimos en cada fila un patrón único.

| Camino | Excesos $(p,q,w)$ | Número de pasos | Corte inicial | Desplazamiento por paso | Corte final |
|---|---|---:|---|---|---|
| Exterior | $(15,12,1)$ | $4N$ | $(X,Z')$ | $(-11,-3)$ | $(X',Z)$ |
| Interior | $(4,15,4)$ | $4N$ | $(U,r)$ | $(-11,11)$ | $(r,U)$ |
| Central | $(3,15,3)$ | $N$ | $(Z',Z)$ | $(-12,12)$ | $(Z,Z')$ |

En una fila de longitud $m$ sean $(A_i,B_i)$ sus cortes para $0\le i\le m$ y $y_i=d+q-A_i-B_{i+1}$. La ventana en el paso $i$ es $(B_i,A_i,y_i,B_{i+1},A_{i+1})$. Todas las cotas de positividad, marca y (2) son lineales después de sustituir el patrón. Se usan $r\ge105$, $484N\le5r-40$ y $2r\le3Z\le2r+2$.

Por ejemplo, en la fila exterior las dos desigualdades centrales de (2) se reducen a $A_i+5B_{i+1}\ge15r+75$ y $A_i-11B_{i+1}\ge3r+15$. La primera es mínima al final y la segunda al inicio. En la fila interior la cota $11A_i-4B_{i+1}\le12r-84$ en el primer paso da precisamente $484N\le5r-40$. Su reflejo da la misma condición en el último. En la central se usa $12Z'-3(Z+12)\le9r-63$. `CounterTile` verifica todas las desigualdades, incluidas las dos parejas laterales.

**Realización cíclica.** La palabra es
$$
 B_0,A_0,y_0,B_1,A_1,y_1,\ldots,B_{m-1},A_{m-1},y_{m-1},B_m,A_m,d,d.
$$
Tiene $3m+4$ capas. Las capas interiores de los pasos tienen los excesos indicados por las identidades de las ternas. En $B_0,A_m$ los excesos son $A_0+B_0,A_m+B_m$ respectivamente. En los dos separadores son $d+A_m,d+B_0$. Las cuatro capas exteriores tienen clase uno. Cada capa vecina tiene clase a lo sumo $2r-1$ por (2) o por ser también de clase uno. Así se cumplen, incluso a través del cierre, las condiciones
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\quad k_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Se ha formalizado esta realización para todos los rangos indicados y todos los índices periódicos en `CounterWord.lean` y `CounterCycle.lean` con el teorema `examples`, dentro del espacio de nombres `E612.Interaction`. Las tres filas se realizan por separado. No se presupone que se puedan concatenar sin separadores.

## 3. Desigualdad conjunta

Sumando (1) en los tres caminos y usando la antisimetría de $P$ se llega a
$$
\begin{aligned}
 P(X',Z)-P(X,Z')&\le48N(r-3),\\
 P(U,r)&\ge24N(4r+6),\\
 P(Z',Z)&\ge6N(6r+6).
\end{aligned}
$$
Por tanto
$$
 \boxed{P(X,Z')-P(X',Z)+P(U,r)+P(Z',Z)\ge N(84r+324).}\tag{3}
$$
En los cortes $(X,r)$ y $(X',U)$ la suma es $14r-10$, las dos marcas son válidas y ambas reservas se anulan. De ahí $P(X,r)=P(X',U)=0$.

Supongamos que $|P(A,B)-(\phi(A)-\phi(B))|\le E$ en toda marca. Al sustituir las diferencias de $\phi$ en el miembro izquierdo de (3) se obtiene
$$
 \phi(X)-\phi(r)-\phi(X')+\phi(U)\le2E.
$$
Los errores de las otras cuatro aproximaciones suman a lo sumo $4E$. En consecuencia
$$
 \boxed{E\ge N(14r+54).}\tag{4}
$$
Si $F$ se aproxima por $f(A)+g(B)+H(A,B)$ con $H$ simétrica, al tomar la parte antisimétrica se obtiene la hipótesis anterior con $\phi=(f-g)/2$ y el mismo error. Esto prueba la primera obstrucción, incluso con una corrección simétrica sin ninguna restricción de tamaño. Se usan `CounterSum` y `CounterView`.

## 4. La reserva por sí sola no corrige el problema

En la fila exterior hay una diferencia exacta de reservas
$$
 V(X,Z')=r(r-19-Z-12N)\le36Nr,\qquad V(X',Z)=V(X,Z')+100Nr.
$$
La desigualdad usa $5r-40<484(N+1)$ y $2r\le3Z$. La expresión activa en ambas reservas es la misma, determinada por $27r-39-2A-B$. Las cotas de transporte implican
$$
 \boxed{P(X',Z)+12Nr\le P(U,r),\qquad P(X',Z)+52Nr\le V(X',Z).}\tag{5}
$$
Así, aunque $[r,U]\subset[Z,X']$, el intervalo grande debe tener precio estrictamente inferior al del pequeño y quedar estrictamente por debajo de la reserva. Este hecho obliga a introducir otra dependencia del estado antes de que se agote la reserva.

En el sector $1\le B\le A$, sea $G$ cualquier función no decreciente por inclusión de $[B,A]$. Supongamos
$$
 \left|P(A,B)-\min(G(A,B),V(A,B))\right|\le E
$$
en las marcas del sector. Si en $(X',Z)$ se realiza el mínimo en $V$, (5) exige $E\ge52Nr$. Si se realiza en $G$, entonces
$$
 P(X',Z)+E\ge G(X',Z)\ge G(U,r)\ge P(U,r)-E,
$$
y en consecuencia $E\ge6Nr$. Ambas alternativas excluyen un recorte exacto. El teorema `clipLower` de `CounterClip` formaliza esta cota.

Para un ejemplo de la escala, con $r=700$ se obtiene $N=7$. Las palabras tienen 88, 88 y 25 capas. Los errores mínimos garantizados por (4) y por la segunda obstrucción son respectivamente 68 978 y 29 400 en unidades de (1). Las tres palabras tienen superávit global positivo en este ejemplo.

## 5. Reproducción y límite

Desde la carpeta descomprimida, con Lean 4.37.1, Python 3 y una terminal POSIX, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce15.sh
```

El archivo contiene nueve módulos, seis nuevos y tres de las notas anteriores. El informe `Audit15.lean` consulta 31 teoremas. Treinta usan únicamente `propext`, `Classical.choice` y `Quot.sound`, y uno solamente `propext`. Los controles de `controls15.py` generan las tres palabras en varios rangos y verifican contactos, empalmes y constantes mediante aritmética entera. La prueba general no depende de estos ejemplos.

Los resultados se refieren a una condición suficiente del método de precios por corte. No se ha deducido una contradicción al probar la existencia de un precio general. En particular, (3) y (5) son condiciones necesarias que deberá respetar un precio nuevo para esta reserva. Los términos oblicuos activos antes del recorte, como los de la nota del cuarto multiplicador, quedan fuera de la segunda exclusión cuando destruyen la monotonía por inclusión. La posibilidad de usar otras reservas o más información local permanece abierta. Continúa pendiente la demostración analítica de toda la clasificación de Erdős 612(ii).
