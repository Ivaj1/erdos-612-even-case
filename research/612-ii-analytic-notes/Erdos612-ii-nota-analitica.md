# Erdős 612(ii) · Un precio bilineal, un patrón de nueve triples y una obstrucción

**Nota de investigación para Ivaj. Resultados parciales contrastados con la etiqueta erdos-612-v29.**

Los tres teoremas locales tienen pruebas autónomas en Lean 4.37.1 con `Std`. Queda abierta en esta nota la deducción analítica de la clasificación completa. Los archivos no importan la biblioteca histórica ni certifican su compilación combinada.

## Qué se obtiene

1. Un precio bilineal controla de una vez cualquier longitud de triples con centro grande, para todos los enteros $r\ge16$ y $5\le t\le10$. Con una condición explícita de extremos, quitar la primera anchura deja superávit estricto. La prueba reduce el paso interior a tres cuadráticas en el exceso central.
2. En $t=10$, dos periodos publicados para $r=11,13$ comparten una secuencia de nueve excesos centrales. El coste local vale $-8$ en ambos ejemplos. En $r=12$ su mínimo es **exactamente $+2$**, con libertad en todas las anchuras y excesos laterales del patrón. Las meras desigualdades de pares permiten $-3$. Se aísla así una razón aritmética para el hueco de la tabla. Faltan los demás patrones y sus empalmes.
3. En $t=9$, $r\ge74$, ningún precio $(A-B)\alpha(A+B)$ satisface la reserva v18 y las dos familias de transferencias indicadas aquí, incluso al exigir las tres condiciones exactas de contacto que permiten completar la ventana en seis capas.

## 1. Marco

Sea $d=(3r-1)t$. Por la [reducción exacta de cinco capas](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/ScalarWord.lean), un contraejemplo equivale a una palabra cíclica de anchuras positivas $a_i$, de media menor que $rt$. Sus excesos son $u_i=a_{i-1}+a_i+a_{i+1}-d>0$. Con $m_i=\lceil a_i/u_i\rceil$ debe cumplirse $m_i\le 2r$ y

$$
a_i+[a_{i-1}-(2r-m_i)u_{i-1}]_+
+[a_{i+1}-(2r-m_i)u_{i+1}]_+\le m_i u_i .
$$

Es el [criterio de contacto](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/Contacts.lean). Para una ventana de anchuras $(L,x,y,z,R)$ con excesos interiores $(p,q,w)$ se deduce

$$
x+y+z=d+q,\qquad L+q=z+p,\qquad R+q=x+w,
$$
$$
qx+py\le 2rpq,\qquad qz+wy\le 2rqw. \tag{1}
$$

El paso recorre los cortes $(x,L)\to(R,z)$. Las etiquetas de los excesos se conservan al agrupar triples consecutivos disjuntos. El exceso de masa de un triple respecto de $3rt$ es $q-t$.

## 2. Un precio bilineal sin tablas de rangos

### Teorema

Sean $r\ge16$, $5\le t\le10$ enteros, $m=rt$. Supongamos (1), anchuras y excesos positivos y

$$
2y\ge(3t-1)r,\qquad 4q\ge3t+1,\qquad
2x,2z\le3rt. \tag{2}
$$

Entonces, con $P(a,b)=7a/20-ab/(5rt)$,

$$
\boxed{P(x,L)-P(R,z)\le q-t.} \tag{3}
$$

En particular, (2) vale en las ventanas con ambos cortes seleccionados de Strip para $t=9$. En efecto, $y>13r+p$ por el corte entrante, $y<2rq$ por (1), y $2x,2z<d$ por los cortes. Para $t=8$, con ambos cortes ligeros, $y>12r-4+\max(p,w)$ y $y<2rq$. Si $q\le6$, entonces $q=6$, $p,w\le2$ y $K=12r-y\le2$. Sería $6(x+z)\le(p+w)K\le8$, imposible para $x,z$ positivos. Así $q\ge7$ y (2) también se cumple.

### Demostración

La identidad decisiva es $xL-Rz=(p-q)x+(q-w)z$. Por ello basta obtener $E\ge0$, donde

$$
E=m(13q-20t)+7mw-4((q-p)x-(q-w)z).
$$

Definimos

$$
h=2q-3t,\quad a=rh+t-q,\quad K=2rq-y=x+z+a,\quad U=4q-3t+1.
$$

Entonces $0<2K\le rU$, $K\le 2rq$, $qx\le Kp$ y $qz\le Kw$. Al multiplicar por $K$ y usar $Kp\ge qx$ se obtiene

$$
KE\ge K[m(13q-20t)-4qa]+4qa^2+
q(7m+8a)z+(7m-4z)(wK-qz). \tag{4}
$$

Cada sustitución de $K$ por su cota superior se hace después de aislar un numerador no negativo. En concreto, si $KE\ge KC+N$ con $N\ge0$, basta $rUC+2N\ge0$.

**Caso $q\le t$.** Se tiene $a\le-m$. El último producto de (4) es no negativo. En el término precedente se usa $2z\le3m$. Así $2N=q[8a^2+3m(7m+8a)]\ge0$ porque el corchete vale $2(2a+3m)^2+3m^2$. Basta

$$
rU[m(13q-20t)-4qa]+q[8a^2+3m(7m+8a)]\ge0.
$$

Sustituir $a$ por $A=rh$ disminuye o deja igual el lado izquierdo. La diferencia es $4q(a-A)[2(a+A)+6m-rU]\ge0$ por $a\ge A$ y $4q\ge3t+1$.

**Caso $t<q\le2t$.** Ahora $7m+8a\ge0$, ya que $16q-17t\ge6(q-t)$ para $q\ge t+1$ y $t\le10$. Sea $\lambda=\min(7m+8a,7m-8r)$. Los dos últimos sumandos de (4) aportan al menos $\lambda K$. Si $qz\ge K$, basta el primero de ellos. Si $qz<K$, se tiene $z<2r$ y ambos coeficientes son al menos $\lambda$, con $w\ge1$. Queda por probar

$$
rU[m(13q-20t)-4qa+\lambda]+8qa^2\ge0.
$$

De nuevo basta evaluar en $A$. Al pasar de $A$ a $a\le A$ la posible pérdida en $\lambda$ es a lo sumo $8(A-a)$. La diferencia completa es al menos

$$
4(A-a)\{q[rU-2(a+A)]-2rU\}\ge0,
$$

pues $q(9t-4q+1)\ge2U$ cuando $5\le t$ y $q\le2t$.

**Las tres cuadráticas.** Al dividir las expresiones en $A$ por $r^2$, se necesitan los tres polinomios positivos

$$
\begin{aligned}
N_1&=U[t(13q-20t)-4qh]+q[8h^2+3t(7t+8h)],\\
N_2&=U[t(13q-20t)-4qh+7t+8h]+8qh^2,\\
N_3&=U[t(13q-20t)-4qh+7t-8]+8qh^2.
\end{aligned}
$$

Los coeficientes principales en $q$ son $76t-8,28t+56,28t-8$. Sus discriminantes respectivos son

$$
\begin{aligned}
&-t^2(284t^2-1300t+15),\\
&169t^4-1806t^3+585t^2+896t+256,\\
&169t^4-2286t^3+3337t^2-1504t+768 .
\end{aligned}
$$

Son negativos en todo el intervalo real $[5,10]$. Para los dos últimos se usan $t(1806-169t)\ge1160$ y $t(2286-169t)\ge5960$, por concavidad. El segundo cambia de signo entre 10 y 11. Esto señala el límite de esta cota concreta.

**Cola.** Si $2t\le q\le3t$, se usa $\lambda\ge0$ y se completa el cuadrado en $a$. El criterio anterior se sigue de $2t(13q-20t)-qU\ge0$, cuadrática cóncava no negativa en los extremos. Cuando $q\ge3t$, de $2x,2z\le3m$ resulta directamente $E\ge m(7q-20t)\ge0$. Esto termina (3).

### Consecuencia para tramos

Una sucesión de $n$ triples con cortes inicial $(x,L)$ y final $(u,v)$ tiene superávit total $C=\sum(q_i-t)$. Por telescopaje $C\ge P(x,L)-P(u,v)$. Si

$$
2x+L\le3m+e,\quad 13e+14u<m+L,\quad 2x\le3m,
$$

entonces $C-x+m>0$. En efecto, al multiplicar por $40m$ la cota inferior es al menos $m(m+L-13e-14u)+8uv>0$. La masa de las $3n-1$ anchuras después de omitir la primera supera por tanto $(3n-1)rt$.

Un caso práctico toma $e=5$ y $u=v$. Si el último exceso lateral es 1, con exceso central final $q\le2t-3$, se tiene $y+2u=d+1$, $y+qu\le2rq$. De ahí $u\le2r$ y $(2t-5)u\le(t-6)r+t-1$. Basta observar

$$
(2t-5)(rt-65)-14[(t-6)r+t-1]
=(r-16)(2t^2-19t+84)+32(t-7)^2+115>0 .
$$

En este dominio desaparecen las restricciones interiores $p\le q+1$, $q>t$ y la exclusión de $(p,14,1)$ con $p\le4$ del [lema de paso de v16](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V16.md). A cambio se imponen las hipótesis geométricas (2). El nuevo enunciado cubre tramos adicionales, sin afirmar que contenga cada caso de v16.

### Qué queda del problema de Strip

Sea $D(a,b)=a-b$ y defínase $J(a,b)=P(a,b)+P(b,a)$. Para una cadena de ventanas de (2), su reflejo también cumple (2). Si $i,f$ son los cortes extremos, al tomar el máximo de ambas cotas se obtiene

$$
C\ge \frac7{40}(D_i-D_f)+\tfrac12|J_i-J_f|. \tag{5}
$$

El coste normalizado de la [transferencia de v18](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V18.md) tiene la identidad exacta

$$
p+q+w-3t+(t-q)/r=\Delta D+(3-1/r)(q-t).
$$

En particular (3) da una transformación a costes no negativos, restando el incremento de $\Phi=D-(3-1/r)P$. El coste restante es $(3-1/r)(q-t-P_i+P_f)\ge0$ en cada paso. Esto elimina cualquier ciclo negativo **interior**. La dificultad está en las dos reservas de los caminos abiertos.

Para $t=9$, sea $\rho$ la reserva normalizada de la sección 4. En el grafo finito de cortes, las desigualdades de diferencia admiten precios dentro de $[-\rho,\rho]$ si y solo si no existe un camino cuyo coste total sea menor que $-\rho_i-\rho_f$. Basta añadir un vértice auxiliar unido en ambos sentidos a cada corte $i$ por coste $\rho_i$ y usar distancias mínimas. Por (5), cualquier camino que falle debe verificar

$$
\rho_i+\rho_f+\frac{3-1/r}{2}|J_i-J_f|
<\left(1-\frac7{40}(3-1/r)\right)(D_i-D_f).
$$

Por tanto $D_i>D_f$. La condición descarta familias de pares extremos de forma analítica. No controla todavía todos los extremos relevantes.

## 3. Un mecanismo aritmético en $t=10$

### Los conectores de anchura 5

Fijemos $t=10$ y $d=30r-10$. En una serie de triples $(x,y,5)$ con excesos $(15,15,1)$, precedidos por otra anchura 5 de exceso 1, se tiene $x+y=30r$ y $R=x-14$. Las dos anchuras grandes necesitan ser al menos 75, pues al lado de cada 5 su cociente por 15 no supera $2r-5$. En la arista $(x,y)$ se agota exactamente la capacidad de pares. Estos pasos pueden enlazar tramos distintos.

Llamaremos arco a $n$ triples entre dos anchuras 5 de exceso 1. Sean $x,f$ sus anchuras primera y última, y $C=\sum(q_i-10)$. Tras el 5 de separación comienzan $k$ triples del tipo anterior y luego un nuevo arco con primera anchura $x'$. La ecuación del separador da

$$
f+x'+14(k+1)=30r .
$$

En particular $f+x'\equiv 30r\pmod {14}$. El superávit del bloque es $C+5k+5-10r$. Multiplicado por 14 resulta $14C+10r-5(f+x')$. Al cerrar la cadena se puede reemplazar la suma de las $x'$ por la de las $x$. Por ello el coste aditivo de un arco es

$$
\boxed{J_{\rm arco}=14C+10r-5(x+f).} \tag{6}
$$

Un periodo construido así tiene déficit exactamente cuando la suma de estos costes es negativa, siempre que los contactos sean válidos. La congruencia del empalme impide deducirlo de un solo coste negativo.

El comprobador adjunto `check_612_arcs.py` extrae los siguientes datos de las anchuras publicadas. Verifica los excesos, los contactos cíclicos, las congruencias y las masas. En los dos últimos periodos se toma una sola de las dos copias idénticas.

| Rango | Longitud | Costes de los arcos | Superávit total |
|---|---:|---|---:|
| 10 | 101 | $-12,-2$ | $-1$ |
| 11 | 217 | $-2,-8,3,-7$ | $-1$ |
| 13 | 189 | $-8,-5,-1$ | $-1$ |
| 16 | 79 | $-14$ | $-1$ |

### Un patrón compartido y el hueco de rango 12

En los dos arcos de coste $-8$ aparece precisamente

$$
(q_1,\ldots,q_9)=(16,17,17,18,17,18,17,17,16).
$$

Aquí $C=63$. En rango 12, (6) es $1002-5(x+f)$. **Toda elección admisible de las 27 anchuras del arco satisface $x+f\le200$.** Basta emplear las dos condiciones laterales de contacto de cada triple, incluso omitiendo la demanda de la capa exterior.

Para entender la poda, consideremos el lado $x$ del paso $(x,L)\to(R,z)$, con $p=q+L-z>0$ y $m_x=\lceil x/p\rceil$. Una condición necesaria es $x+y\le m_x p+(24-m_x)q$. Sustituyendo $x+y=350+q-z$ obtenemos

$$
z<L+q,\quad x\le24(L+q-z),\quad
[z-L]_+\left\lfloor\frac{x-1}{L+q-z}\right\rfloor\le23q-350+L. \tag{7}
$$

Para $z<L$, el último lado derecho es positivo porque $q\ge16$. Escribamos $S_q(x,L,z)$ por (7). La otra prueba es $S_q(z,R,x)$. En $S_q$ se puede disminuir el primer y el tercer argumento y aumentar el segundo. Esta monotonía tiene en cuenta las divisiones enteras.

Una cota $(a,b)$ cubre todos los estados $(X,Y)$ con $X\ge a$ e $Y\le b$. Para propagar una lista de cotas, basta excluir las esquinas de los huecos. Por ejemplo, si la salida se cubre por $(a_1,b_1),\ldots,(a_k,b_k)$ con ambas coordenadas crecientes, se prueban las salidas prohibidas $(a_j-1,b_{j-1}+1)$, con $b_0=0$ y $a_j>1$. Basta que falle una de las dos pruebas en cada esquina. Para $z>b_k$ basta que falle la primera en $b_k+1$. Esta es la inducción `push_one`.

Si $x+f\ge201$, por reflexión podemos tomar $x\ge f$. El par de extremos domina uno de los seis pares de mínimos de la tabla. Desde cada extremo se aplican cuatro pasos con $q=16,17,17,18$, comenzando en $(x,5)$ o $(f,5)$. La tabla recoge las cotas resultantes antes del triple central.

| $x\ge$ | $f\ge$ | Desde la izquierda | Desde la derecha |
|---:|---:|---|---|
| 101 | 98 | $(37,25),(43,30),(44,31)$ | $(34,25),(40,31),(41,32)$ |
| 104 | 93 | $(40,24),(45,25),(46,31)$ | $(29,26),(35,32),(38,34)$ |
| 109 | 85 | $(45,17),(48,30)$ | $(21,30),(29,35)$ |
| 117 | 71 | $(53,27)$ | $(7,37),(19,39)$ |
| 131 | 42 | $(67,26)$ | $(1,50)$ |
| 160 | 1 | $(96,23)$ | $(1,69)$ |

Con $(a,b)$ de la izquierda y $(c,d')$ de la derecha, el triple central requeriría simultáneamente $S_{17}(a,b,c)$ y $S_{17}(c,d',a)$. Ninguna combinación de su fila lo permite. Las listas intermedias y todas las comprobaciones exactas constan en `NineArc.lean`. Es una prueba corta con seis certificados de cotas, sin recorrer una malla de rangos.

| Rango | $x,f$ | Coste | Prueba comprobada en el interior |
|---|---|---:|---|
| 11 | $100,100$ | $-8$ | Contactos exactos |
| 12 | $100,100$ | $+2$ | Contactos exactos |
| 12 | $102,99$ | $-3$ | Pares válidos, contactos fallidos |
| 13 | $102,102$ | $-8$ | Contactos exactos |

La fila positiva de rango 12 alcanza la cota. Se entiende el mínimo local con los dos vecinos exteriores de anchura 5 y exceso 1, comprobando los 27 centros interiores. En el ejemplo de coste $-3$ las posiciones interiores 10, 16, 19 y 21, numeradas desde 1, exceden su capacidad en 3, 6, 1 y 1. Así queda localizado un efecto de redondeo que la relajación por pares pierde.

### Por qué el salto de 10 a 11 cambia estos pasos

Para cualquier $t\ge2$ y $r\ge2$, dos capas adyacentes de exceso común $q$, flanqueadas por la misma anchura $s$ de exceso 1, cumplen

$$
x+y+s=d+q,\qquad x+y\le2rq,\qquad
x,y\le (2r-s)q.
$$

Si $s\le r$ se obtiene $d+q\le(2q+1)r$ por la primera cota. Si $s>r$ se obtiene lo mismo por la segunda. La integridad fuerza $2q\ge3t$. El cociente entre el coste $q-t$ y el desplazamiento $q-1$ crece con $q$. Sus cotas inferiores para $t=8,9,10,11,12$ son respectivamente $4/11,5/13,5/14,6/16,6/17$. El valor de $t=10$ es menor que el de ambos vecinos.

Además, en las filas de rangos 11 y 13 de la tabla anterior el primer triple lleva $q=16$ y $p+w\le16$. En $t=11$ esta misma apertura es imposible en cualquier rango. Las dos desigualdades de pares darían $x+z\le32r-y$, mientras $x+y+z=33r+5$. Quedan excluidos dos ingredientes concretos de los periodos de $t=10$. Estos argumentos por sí solos no prueban la afirmación positiva en $t=11$ ni agotan las razones de la tabla.

## 4. Obstrucción radial discreta con contactos exactos

Para $t=9$ y $r\ge74$ sea $d=27r-9$. La normalización de v18 es $G=F/[2r(r+1)]$. Con

$$
\ell(A,B)=\min\left(14r-9-A-B,\frac{d-2A-B}2,\frac{d-A-2B}2\right),
\qquad \rho(A,B)=\frac{[\ell(A,B)-17]_+}{8},
$$

se piden $|G|\le\rho$ y

$$
G(R,z)-G(x,L)\le p+q+w-27+(9-q)/r. \tag{8}
$$

La ventana debe satisfacer (1), anchuras positivas y $\ell(L,x),\ell(z,R)>0$. Imponemos además `Port.Frame`, que comprueba los tres contactos para el cierre con anchura $2d$.

**Teorema.** No existe $G(A,B)=(A-B)\alpha(A+B)$ que cumpla estas pruebas, aun permitiendo un coeficiente arbitrario propio de cada rango. La demostración escrita vale para valores reales. La formalización autónoma usa racionales, como las interfaces de Strip.

Sea $h=r-5\ge69$ y $f=16\alpha$. Escribimos $16G(A,B)=(A-B)f(A+B)$. Solamente se necesita la cota superior

$$
16G(A,B)\le d-2A-B-34\quad\text{si }2A+B+34\le d.
$$

**Inicio.** Tomar $a=6\lfloor h/2\rfloor$, $x=z=a$, $p=w=6$, $q=14$, $L=R=a-8$ y $y=d+14-2a$. Se cumple $x/6+\lceil y/14\rceil\le2r$. Las marcas son estrictas. Poner $s_0=2a-8$. La transferencia da $-16f(s_0)\le-16$, omitiendo la tasa negativa adicional, de modo que $f(s_0)\ge1$.

**Paso.** Para $s=s_0+11j$ con $j\ge0$ y $s+11\le13h-17$ tomar

$$
T=s+13,\quad k=\left\lfloor(T+h)/14\right\rfloor,\quad
z=\min(k,\max(3,T-12k)),\quad x=T-z,
$$
$$
p=12,\quad q=14,\quad w=1,\quad
L=z-2,\quad R=x-13,\quad y=27h+140-T.
$$

Se tiene $6h-1\le T\le13h-15$, $3\le k\le h-2$, $z\le k$, $x\le12k+11$. Ambas sumas de corte son a lo sumo $13h$, con todas las marcas estrictas. El centro ocupa $2r-k$ clases y su holgura es $\delta=T+h-14k$. Si $x\le12k$, ambas parejas caben sin solapamiento. Si $x>12k$, entonces $z=k$, $x=12k+\eta$ con $\eta=\delta-(h-k)\le\delta-2$. El centro absorbe la demanda $\eta$ y la capa de anchura $x$ absorbe $14-\delta\le12-\eta$. Los vecinos exteriores del cierre tienen exceso suficiente. El redondeo de $k$ garantiza los contactos simultáneos también en esta segunda situación. `RealRun` verifica por separado las dos desigualdades de pares, los cortes, los límites y `Frame`.

Sea $D=x-L$. El corte inicial tiene suma $s+11$ y diferencia $D$, el de salida suma $s$ y diferencia $D-15$. Por (8),

$$
D f(s+11)\ge(D-15)f(s).
$$

Definiendo $A(s)=5s+12h-132$, se comprueba $7D\ge A(s+11)\ge605$. En efecto $x\ge12k$ salvo que $z=3$ y en ambos casos $7D\ge5T+12h-142$. Para $b=A(s+11)$,

$$
1-\frac{15}{D}\ge1-\frac{105}b\ge\left(1-\frac{55}b\right)^2.
$$

Por inducción $f(s)\ge0$ y $A(s)^2f(s)\ge A(s_0)^2$.

**Contradicción.** El último $s$ de esta progresión que no supera $13h-17$ verifica $13h-27\le s\le13h-17$. De $A(s)\le2A(s_0)$ resulta $f(s)\ge1/4$. Sin embargo, aplicando la cota superior a $(s-1,1)$,

$$
(s-2)f(s)\le d-2s-33\le h+147
< (13h-29)/4\le(s-2)/4.
$$

La desigualdad estricta usa $h\ge69$. Se excluye toda la familia indicada bajo la reserva v18, sin hipótesis de suavidad ni interpolación entre rangos. La reserva se usa en un corte específico, aunque no se exija que ese corte figure en la cadena de ventanas. Una reserva dependiente del contexto o un potencial con dos variables independientes quedan fuera del argumento.

## 5. Alcance y continuación

El [informe v29](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V29.md) registra las dos comprobaciones por separado. Esta investigación es independiente de la reconstrucción global. No se ha ejecutado la compilación combinada, ni se ha vuelto a generar la tabla.

Una vía para avanzar es combinar (5) con (7). La primera desigualdad determina qué cortes inicial y final aún podrían consumir las dos reservas. La segunda propaga cotas monótonas al fijar $q$ y $r$. Para otras etiquetas se reemplaza $23q-350$ por $(2r-1)q-d$, conservando el signo cuando la cantidad sea negativa. La poda de la sección 3 está demostrada únicamente donde el término del lado derecho es no negativo. Haría falta controlar simultáneamente secuencias variables de excesos centrales y las transiciones entre distintos tipos de corte. Tampoco se sabe deducir que todo periodo deficitario se descomponga en los tramos cubiertos por la sección 2.

### Reproducción local

Con Lean 4.37.1 y Python 3, poner los cuatro archivos en la misma carpeta y ejecutar

```sh
lean Bilinear.lean
lean Radial.lean
lean NineArc.lean
python3 check_612_arcs.py
```

Los tres archivos Lean solo importan `Std`. Las declaraciones consultadas por `#print axioms` usan subconjuntos de `propext`, `Classical.choice` y `Quot.sound`. No se utilizó `native_decide`. El enlace con los teoremas de grafos de v29 está expuesto matemáticamente. No se ha importado ni compilado ese proyecto desde estos archivos.

La parte formal de `NineArc.lean` demuestra la condición lateral a partir de la desigualdad necesaria del contacto y la cota para los dos semiarcos unidos por el centro. La identificación de una palabra de 27 capas con esos dos semiarcos se hace por (1) y reflexión en la nota. La prueba formal `smallArcs` verifica las muestras interiores. El programa Python comprueba además los cuatro periodos publicados y el emplazamiento exacto de las muestras de rangos 11 y 13.

### Fuentes primarias

Todos los enlaces de esta nota se refieren a [la publicación v29](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v29) de Ivaj1. Además de los informes y archivos enlazados arriba, se consultaron los siguientes.

- [Definición de ventana y coste](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/CrossLocal.lean), [transferencia de Strip](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripLocal.lean), [reserva y marcas](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/StripEnd.lean) y [cierre en seis capas](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/PortFrame.lean).
- [Anchuras a partir del bloque de rango 10](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/K21Gap.lean), [bloque de rango 11](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/Odd/K23Gap.lean) y [periodos codificados de rangos 13 y 16](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/lean/tools/odd/ribbons.txt).
- [Contabilidad v17](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V17.md), [obstrucción afín v27](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V27.md) y [caminos abiertos de v28](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v29/PART-II-V28.md). La obstrucción radial aquí demostrada tiene hipótesis distintas.

