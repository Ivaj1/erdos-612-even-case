# Erdős 612(ii) · Dos mitades y un empalme de seis capas

**Ivaj · Nota CXIII.** Asistencia de IA en investigación, exploración, programación, formalización y redacción. Se reutilizan los lemas de lectura de palabras de LXXXI y anteriores. No se usa el inventario de v30.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [LXXXI](../../notes-21-103/notes/081-multiplicadores-58.md) · [XCV](../../notes-21-103/notes/095-centros-y-enlaces.md) · [CXI](../../notes-110-111/notes/111-cuatro-desde-32.md)

## Resultado

En la construcción de las secciones 1 a 3 suponemos $r\ge5$ y $t\ge1$ enteros. Para cualquiera de las regiones
$$
 (r=5,\ t\ge22),\quad (r=6,\ t\ge30),\quad (r=7,\ t\ge36),
 \quad (r=8,\ t\ge46),\quad (r=9,\ t\ge54)
$$
hay una palabra admisible de longitud $n=6r-5$ con
$$
 \boxed{\sum_{i=0}^{n-1} a_i=rtn-1.}
$$
La construcción es explícita. La longitud es fija para cada $r$, incluso si $t$ es arbitrariamente grande. En cinco y siete se escogen pequeñas alturas por residuos. En seis, ocho y nueve bastan alturas fijas. Los límites son suficientes. No se afirma que sean los primeros multiplicadores que fallan.

Hay además un principio de propagación válido para **todo $r\ge5$**. Si se dispone del esquema de las secciones 1 y 2 en $t$, se dispone de él con el mismo déficit en todo $t+(4r-2)n'$ con $n'\ge0$. No hay hipótesis de monotonía para la propiedad del grafo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Se escribe $d=t(3r-1)$, $u_i=a_{i-1}+a_i+a_{i+1}-d$ y $k_i=\lceil a_i/u_i\rceil$. Las condiciones son $1\le a_i\le2d$, $u_i\ge1$, $k_i\le2r$ y
$$
  a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$

## 1. Un par que admite contacto

Sea $m=r-2$, $M=2r-1$, $D=3r-1$ y $H_0,\ldots,H_m$ una sucesión de enteros positivos. Escribimos $h=H_0$. Para $0\le i<m$ definimos
$$
 \delta_i=H_{i+1}-H_i,\quad c_i=2r-2-i,\quad b_i=3+i,\qquad
 P_i=\left\lceil\frac{d-H_i-(2+i)\delta_i-\min(0,\delta_i)}{M}\right\rceil,\quad
 Q_i=P_i+\delta_i .
$$
Fijamos dos anchuras iniciales $A,B$. Para $C=A$ o $C=B$ ponemos $X_0(C)=C$ y
$$
 X_{i+1}(C)=X_i(C)+P_i-1,\qquad G_i(C)=d+1-H_i-X_i(C).
$$
La mitad $L(C)$ concatena las ternas $(H_i,G_i(C),X_{i+1}(C))$ en orden creciente. El centro común se forma como
$$
 A,\quad L(A),\quad H_m,\quad \operatorname{rev} L(B),\quad B .
$$
La condición que cierra el centro es
$$
 X_m(A)+X_m(B)+H_m=d+1 . \tag{1}
$$
Las alturas tienen exceso uno. En cada pareja $G_i,X_{i+1}$ los excesos son $P_i,Q_i$, respectivamente. Las cotas de conteo propuestas son $c_i,b_i$. Su suma vale $2r+1$. Esta unidad de más evita la pérdida de usar parejas sin contacto.

Precisamente, se exige que las anchuras estén en $[1,2d]$, los excesos sean positivos y
$$
 G_i(C)\le c_iP_i,\quad X_{i+1}(C)\le b_iQ_i,\quad
 H_i+c_i\le2r,\quad H_{i+1}+b_i\le2r .                         \tag{2}
$$
Los contactos con las alturas son nulos. Si los conteos reales de la pareja suman a lo sumo $2r$, su contacto también es nulo. En caso contrario los dos conteos alcanzan las cotas. Basta entonces que
$$
 G_i(C)+X_{i+1}(C)
 \le\min\{c_iP_i+(b_i-1)Q_i,\ (c_i-1)P_i+b_iQ_i\}.
$$
A la izquierda está $d-H_i+P_i$ y a la derecha $2rP_i+(2+i)\delta_i+\min(0,\delta_i)$. La fórmula de $P_i$ elige precisamente el menor entero para esta comparación. Para la propagación basta cualquier $P_i$ que la cumpla.

## 2. Empalme y conservación exacta

Con los $P_i$ fijados, (1) equivale a $A+B=T$, donde
$$
 T=d+1+2m-H_m-2\sum_{i=0}^{m-1}P_i.
$$
La fórmula usa $A=\lfloor T/2\rfloor$, $B=T-A$, $u=\lceil A/3\rceil$, $w=\lceil B/3\rceil$ y
$$
 U=T-t-2r+2,\quad Y=d+u-h-A,\quad W=d+w-h-B,\qquad
 v_0=\left\lceil\frac{Y}{2r-3}\right\rceil,\quad
 f_0=\left\lceil\frac{W}{2r-3}\right\rceil .
$$
Para los dos extremos pequeños definimos
$$
 b=3(A+w-h)+h-u,\qquad g=3(B+u-h)+h-w.
$$
La única elección que queda es dividir el presupuesto $U$. Hacemos
$$
 v=\max(v_0,g-2U),\quad f=U-v,\qquad z=h+v-u,\quad \ell=h+f-w .
$$
La palabra completa es
$$
 \boxed{z,\ Y,\ A,\ L(A),\ H_m,\ \operatorname{rev}L(B),\ B,\ W,\ \ell .}
$$
En $z,Y,A,B,W,\ell$ los excesos son $v+\ell-A,v,u,w,f,f+z-B$. Se toman cotas de conteo $3,2r-3,3,3,2r-3,3$. Para estas seis posiciones basta controlar anchuras y excesos positivos, el tope $2d$ de las anchuras, $h+3\le2r$ y
$$
 v_0+f_0\le U,\quad b+v_0\le3U,\quad g+f_0\le3U,\quad b+g\le5U.        \tag{3}
$$
En efecto, (3) dice exactamente que $\max(v_0,g-2U)\le\min(U-f_0,3U-b)$. Las dos cotas que involucran $b,g$ proceden de $z\le3(v+\ell-A)$ y $\ell\le3(f+z-B)$. Las otras provienen de $Y\le(2r-3)v$ y $W\le(2r-3)f$. La pareja de cierre $\ell,z$ tiene suma de conteos a lo sumo $6\le2r$. Las dos partes positivas de contacto son cero en cada uno de los seis centros.

La longitud es $6m+7$. En el interior de $6m+1$ capas la suma de los excesos menos $t$ por capa es
$$
 2(d+1-A-B-h)+(6m+1)(1-t).
$$
Esto se deduce de (1) y de $\sum_i(Q_i-P_i)=H_m-h$. Las seis capas exteriores aportan $3U+2h-T-6t$. Sustituyendo $m=r-2$ y $U=T-t-2r+2$, el total es $-3$. La identidad $\sum(u_i-t)=3(\sum a_i-rtn)$ da déficit uno.

En Lean, `Step` exige (2), los límites de tamaños y las dos comparaciones de contacto. `Spine` añade los pasos por ambas mitades a partir de (1). `Join` registra directamente los seis límites de conteo, la conservación $v+f=U$ y los límites de tamaños. `Seed` pide `Spine` y `Join`, sin imponer que el redondeo se haya hecho de forma óptima. `Track` conserva tanto la longitud como la suma al invertir y concatenar. `UnitWord` registra la longitud y el déficit en la lista cíclica verificada por `Large.Scan`.

## 3. Propagación para todo $r\ge5$

Dada una construcción `Seed`, aumentamos $t$ en $4r-2=2M$. El grado aumenta en $2MD$. Conservamos las alturas y cambiamos las demás variables mediante
$$
 \Delta A=\Delta B=3D,\quad \Delta u=\Delta w=D,\quad
 \Delta v=\Delta f=7r-2=3D-M,\quad \Delta P_i=\Delta Q_i=2D.
$$
No hay que volver a maximizar $v$. El nuevo reparto cumple la misma ecuación de presupuesto. Como $\Delta X_i=(3+2i)D$, en el centro ambas $X_m$ ganan $MD$ y se conserva (1). A lo largo de una mitad, $\Delta G_i=(2c_i-1)D$ y $\Delta X_{i+1}=(2b_i-1)D$. El margen en cada una de las dos primeras cotas de (2) aumenta en $D$. La desigualdad de contacto tiene el mismo incremento en los dos miembros.

En el empalme, $Y,W$ ganan $(4r-4)D$. El margen de cada una de estas dos posiciones aumenta en
$$
 (2r-3)(7r-2)-(4r-4)D=2r^2-9r+2>0 .
$$
Las anchuras pequeñas $z,\ell$ ganan $4r-1$ y sus excesos ganan $2r$. Las anchuras de entrada mantienen sus márgenes. Todos los incrementos de anchura están entre cero y dos veces el incremento de grado. El exceso sigue siendo positivo. Así se conserva el esquema y la suma sigue siendo $rt_{\rm nuevo}(6r-5)-1$. La iteración es `Elm.repeatSeed`.

## 4. Elección de alturas y comprobación de los redondeos

Se usa $s=d\bmod M$, en $0,\ldots,M-1$. En $r=5$ tomamos $(2,3,3,3)$ si $s=3$, $(1,3,2,1)$ si $4\le s\le6$, $(2,1,3,2)$ si $s=7$ y todas las alturas iguales a dos en los demás casos. En $r=7$ tomamos $(2,1,3,1,2,1)$ si $3\le s\le7$ y todas iguales a dos en los demás casos. Para $r=6,8,9$ se toman, respectivamente,
$$
 (2,1,1,2,1),\qquad (2,2,4,2,2,2,1),\qquad
 (2,2,2,1,3,3,4,4).
$$

Damos el detalle de la aritmética de la prueba. Sea $\alpha_i=H_i+(2+i)\delta_i+\min(0,\delta_i)$. Si $d=Mq+s$, entonces
$$
 P_i=q+\left\lfloor\frac{s+M-1-\alpha_i}{M}\right\rfloor,\qquad
 C=MT-3d=M(1+2m-H_m)+2ms-2M\sum_i\left\lfloor\frac{s+M-1-\alpha_i}{M}\right\rfloor .
$$
La expresión de $C$ es afín entre los saltos de los pisos. En los cinco rangos las cotas usadas, en orden, son
$$
 36\le C\le57,\quad 38\le C\le65,\quad 67\le C\le137,\quad
 60\le C\le144,\quad 87\le C\le181.
$$
Por ejemplo, para seis resulta $C=44+8s-22(\mathbf1_{s\ge2}+\mathbf1_{s\ge6}+\mathbf1_{s\ge8})$. La cota superior 65 es holgada. En efecto, el máximo de la expresión para seis es 62. Las cotas de las mitades se comprueban sustituyendo $X_i$ en (2). Para $G_i$ basta la entrada menor $A$ y para $X_{i+1}$ basta la mayor $B$. En la prueba formal se comprueban ambas.

Para el empalme sólo intervienen $r,t,h,T$. Se sustituyen $A,B,u,w$ en la definición de $v$ y se dividen los dos casos del máximo. Se usan las cotas de $C$ anteriores. Cerca del inicio se conserva más precisión en $T$. Con seis, $T=5t-6$ para $30\le t\le32$ y $T=5t-8$ para $33\le t\le36$. Con siete, ocho y nueve, se usan respectivamente los valores sucesivos de $T$ a partir del umbral
$$
 (174,179,184,189,190,199),\quad(220,225,228,235),\quad(257,263,265,269,273).
$$
Con cinco, para $22\le t\le34$, los valores de $T-5t$ son
$$
 (-1,-2,-2,-4,-4,-4,-4,-4,-6,-4,-5,-5,-7).
$$
Desde $35$ la cota de $C$ basta en cinco, teniendo en cuenta los residuos módulo seis de $T$ al calcular los techos de las entradas. Todo lo anterior se reduce a desigualdades lineales enteras. El paquete contiene la prueba con `omega` para $t$ libre y una división finita de casos aritméticos en los extremos. Se especifican estas divisiones para delimitar el carácter de la prueba. No se utilizan listas de palabras, potenciales ni certificados calculados por parámetro.

Otra forma de verificar la **existencia** a mano es aplicar la propagación de la sección 3 después de un solo intervalo de $2M$ multiplicadores consecutivos. Para controlar las cuentas iniciales se pueden usar los ocho márgenes
$$
 \min_i(c_iP_i-G_i(A)),\quad \min_i(b_iQ_i-X_{i+1}(B)),\quad
 U-v_0-f_0,\quad 3U-b-v_0,\quad 3U-g-f_0,\quad 5U-b-g,\quad v_0-u,\quad f_0-w .
$$
Los mínimos en los cinco intervalos que empiezan en los umbrales, en orden creciente de $r$, son
$$
 (14,13,0,1,0,2,21,20),\ (22,19,0,0,0,0,28,28),\ (26,19,3,2,2,0,31,31),
$$
$$
 (33,26,4,2,2,0,39,39),\ (36,35,8,4,3,0,45,45).
$$
Son controles aritméticos auxiliares. La prueba formal con $t$ variable no los toma como premisas.

## 5. Verificación y límites

`Elm.starts` prueba la existencia de `Seed` en las cinco regiones. `Elm.family` produce `UnitWord` y `Elm.negative` da el contraejemplo periódico de `Large.Counter`. Se incluye la conversión a sucesiones periódicas `Large.Failure.counter`. La reducción anterior de grafos a palabras se cita por separado.

El paquete de CXIII contiene 24 módulos de Lean 4.37.1, 20 de ellos nuevos, y 45 consultas de axiomas. En la recompilación limpia 44 usan sólo `propext`, `Classical.choice` y `Quot.sound`, y `Elm.plant` no usa axiomas. Con Python 3 y un intérprete POSIX, desde la carpeta `notes-112-114` ejecutar

~~~sh
set -e
python3 verify.py --export 113 nota-113
cd nota-113
sha256sum --quiet -c SHA256SUMS
sh reproduce120.sh
python3 -B margins120.py
~~~

`controls120.py` reconstruye las anchuras y comprueba de nuevo los techos y los dos contactos reales de cada posición en ejemplos de todos los residuos y con multiplicadores grandes. `margins120.py` reproduce los ocho márgenes mínimos de la sección 4. Ninguno interviene en Lean.

Frente al umbral general $58$ de LXXXI, las cinco familias alcanzan en total $36+28+22+12+4=102$ pares por debajo de ese umbral. Esta comparación sólo mide la ampliación respecto de aquella cota. Las palabras de XCV para $(5,15)$ y $(6,15)$ ya cubren $t=30,45$ en ambos rangos por [escala](../../notes-21-103/src/C/Covered.lean). No cuenta resultados inéditos frente a la clasificación computacional. Quedan por explicar los huecos inferiores de estos rangos y los otros signos pendientes. La construcción no decide la positividad para el multiplicador nueve ni $(12,10)$.
