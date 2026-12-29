# Erdős 612(ii) · Criterio alternante y variación necesaria del precio

**Ivaj · Nota CIII.** Asistencia de IA en investigación, diseño de pruebas, formalización, programación y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 103`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 103 --export nota-103` y entre en `nota-103`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultados y alcance

Para **todo $r\ge2$ y $t\ge1$** se dan dos criterios equivalentes a la ausencia de palabras deficitarias. Uno consiste en una desigualdad explícita de cuatro anchuras para tramos abiertos de cualquier longitud. El otro pide un precio entero de las dos anchuras del corte, acotado entre dos funciones explícitas. Basta comprobar el precio en tramos que alternan conteos $\le r$ y $>r$, comenzando y terminando con conteos $\le r$. Los tramos de una capa están incluidos. La composición es exacta.

La prueba no necesita que la palabra inicial tenga un corte de ese tipo. Si hay una palabra deficitaria, se construyen tramos con ambos cortes iguales a $(1,1)$ y coste arbitrariamente negativo. En sentido contrario, se demuestra una condición necesaria cerrando un tramo con **tres capas**. Además se da una fórmula variacional para el mayor precio permitido por una de las cotas.

Para **$t=9,r\ge288$**, cualquier precio entero válido $P$ en el criterio alternante debe cumplir, en algún par $L,D$ con $1<L\le1+5r/72$, $D\ge14$, $D+2L\le8r+2$,
$$
 \boxed{H(L,D)-H(1,D)>r/3000},\qquad H(L,D)=P(L,L+D)-P(L+D,L).
$$
También se da una versión para precios reales. La diferencia de anchuras por sí sola ya resultaba insuficiente en CII. Ahora se exige un aumento cuantitativo de la parte antisimétrica al incrementar simultáneamente ambas anchuras.

Los resultados son `Quoin.universal`, `Quoin.criterion`, `Quoin.sharp`, `Quoin.envelope`, `Cant.necessary` y `Cant.nine`. La construcción variacional aún requiere una cota sobre todos los tramos. **Queda abierta la demostración analítica completa de los rangos de la clasificación.** Los lemas no usan certificados de v30 ni monotonía en $t$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Diccionario de palabras y tramos

Ponemos $d=t(3r-1)$. En una palabra periódica de periodo $N>0$, cada capa tiene anchura $1\le a_i\le2d$, exceso $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$ y conteo $m_i=\lceil a_i/u_i\rceil\le2r$. El contacto es
$$
 a_i+[a_{i-1}-(2r-m_i)u_{i-1}]_++[a_{i+1}-(2r-m_i)u_{i+1}]_+\le m_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit es $\sum a_i<rtN$. Usamos `Large.Counter` y la notación de `LargeScan`.

Un **tramo** es una lista interior no vacía, con anchuras inicial y final $x,z$, y dos anchuras exteriores $L,R$. Todas pertenecen a $[1,2d]$. Se imponen las ternas y contactos en cada posición interior y se exige que los dos conteos interiores extremos sean a lo sumo $r$. Los datos exteriores solo suministran las anchuras a las ternas. No se impone el contacto centrado en una capa exterior. En el contacto centrado en la primera o última capa podemos poner a cero la contribución procedente del exterior.

En Lean, `Quoin.arc r t L x z R b` permite datos auxiliares exteriores y exige la existencia de una lectura `Large.Scan`. Esta definición coincide con la descrita. Todo término de contacto que se quite es no negativo. Recíprocamente, para anularlo se eligen fuera conteos uno y excesos suficientes. La primera y última capa interior pueden coincidir.

El tramo va del corte $(L,x)$ al corte $(z,R)$ y su coste es
$$
 b=\sum_{\rm interior}(a_i-rt).
$$
Dos tramos cuyas parejas ordenadas de corte coinciden se yuxtaponen y los costes se suman. En el empalme, si los dos conteos son $\le r$ cada vecino aporta cero al contacto del otro. Las anchuras de las ternas se conservan. Se comprueba también el caso de una sola capa en `Quoin.reLeft`, `reRight` y `append`. La misma razón permite cortar un tramo entre dos conteos $\le r$.

## 2. Cierre por tres capas

Sea $T=\lceil d/(4r-4)\rceil$. Definimos
$$
 B(L,x,z,R)=\max\{2T,L+R-\min(d-1,x,z)\}.
$$

**Teorema 1.** La ausencia de una palabra con déficit es equivalente a
$$
 \boxed{b\ge t-B(L,x,z,R)}\qquad\text{en todo tramo.} \tag{1}
$$

Primero damos una familia de cierres. Se regresa del corte $(z,R)$ al corte $(L,x)$ mediante las capas interiores $R,d+f,L$. Sus excesos son $z+R+f$, $R+L+f$, $L+x+f$. Bastan las condiciones
$$
 1\le d+f\le2d,\qquad f\ge-\min(x,z),\qquad R+L+f\ge1,\qquad
 d+f\le(2r-1)(R+L+f).
$$
En efecto, los conteos de las dos extremas valen uno, el del centro a lo sumo $2r-1$. El cierre satisface todos los contactos. Si no hay déficit, $b+R+L+f-t\ge0$. Para (1) se elige $f=B-L-R$. Se tiene $2T<d$ y
$$
 (2r-2)(R+L+f)\ge(4r-4)T\ge d.
$$
Esto prueba la última condición y las demás son inmediatas.

Una segunda elección separa ambos cortes. Fijemos $0\le 2j<d$ con $j$ entero, y pongamos
$$
 U_j(L,x)=\max(T,L-j,L+j-x).
$$
Para $f=U_j(L,x)+U_j(R,z)-L-R$ se tiene $f\ge-x$ y $f\ge-z$ usando términos distintos de cada máximo. También $f\le d$, pues cada diferencia $U_j(L,x)-L$ está acotada por $\max(T,j)$. La cota del centro sigue de $U_j(L,x)+U_j(R,z)\ge2T$. Resulta
$$
 b\ge t-U_j(L,x)-U_j(R,z). \tag{2}
$$

### Inclusión de palabras sin cortes entre dos conteos pequeños

Si hay una palabra con déficit, para cada entero $M\ge0$ existe un tramo de $(1,1)$ a $(1,1)$ con coste $\le-M$. Tomamos $M+8d+2$ vueltas enteras. Cada vuelta pierde al menos una unidad. Sean $A,X$ las anchuras inmediatamente anterior e inicial y $Y,C$ la final e inmediatamente posterior al tramo leído. Se añaden las tres capas $1,2d,A$ a la izquierda y $C,2d,1$ a la derecha, con ambas anchuras exteriores iguales a uno.

En el lado izquierdo, los excesos nuevos son $d+2$, $d+1+A$ y $d+A+X$. Los conteos son uno, a lo sumo dos y uno. El nuevo exceso en $A$ es al menos el anterior porque la antigua anchura a su izquierda era a lo sumo $2d$. Así no empeora el contacto en $X$. En $A$ basta observar que la contribución de $X$ es a lo sumo $X$, y el exceso de $A$ es $d+A+X$. La reflexión trata el otro lado. Las seis capas añadidas suman como máximo $8d+2$. Esto da `Quoin.deep` y funciona para cualquier periodo de partida, incluso si al recorrerlo nunca se encuentra un corte donde los dos conteos sean $\le r$.

Aplicando (1) a este tramo con $M=2T$ se obtiene $-2T\ge t-2T$, imposible. Con ello queda demostrada la equivalencia del teorema 1. La condición de (1) sigue cuantificando sobre longitudes arbitrarias.

## 3. Precio de dos anchuras con rango explícito

**Teorema 2.** Fijado cualquiera de los $j$ anteriores, la ausencia de déficit equivale a que exista una función entera $P$ que cumpla
$$
 t-U_j(L,x)\le P(L,x)\le U_j(x,L),\qquad
 P(L,x)-P(z,R)\le b. \tag{3}
$$
La segunda desigualdad se exige solo para listas interiores con secuencia de conteos
$$
 \le r,\ >r,\ \le r,\ >r,\ \ldots,\ >r,\ \le r,
$$
incluida la lista de una capa. La equivalencia se mantiene si se suprime la primera desigualdad de (3).

**Necesidad.** En ausencia de déficit se puede tomar
$$
 P(L,x)=\min\left(\{U_j(x,L)\}\cup
 \{b+U_j(R,z):\ (L,x)\longrightarrow(z,R)\text{ mediante un tramo de coste } b\}\right). \tag{4}
$$
Es un conjunto no vacío de enteros. Todos sus miembros son al menos $t-U_j(L,x)$ por (2) y $2T\ge t$. Existe un mínimo incluso sin cota de longitud. Ante un tramo de coste $b$ se alcanza la opción de parada en $(z,R)$ con ese coste, y si el mínimo final usa otro tramo se yuxtaponen los dos. En ambos casos $P(L,x)\le b+P(z,R)$. Recíprocamente, cualquier función que satisfaga (3) para todos los tramos es a lo sumo (4), término a término.

**Reducción y suficiencia.** Dos conteos interiores adyacentes no pueden exceder $r$ a la vez. Si $m_i,m_{i+1}\ge r+1$, el aporte del segundo en el contacto del primero es estrictamente mayor que $u_{i+1}$, porque $a_{i+1}>(m_{i+1}-1)u_{i+1}$ y $m_i+m_{i+1}\ge2r+2$. La holgura $m_i u_i-a_i$ es menor que $u_i$. Esto obliga a $u_{i+1}<u_i$, y el argumento reflejado exige lo contrario.

Por tanto, si un tramo no es alternante se puede cortar entre dos conteos $\le r$. Ambos tramos nuevos son más cortos y sus costes se suman. Por inducción, la segunda desigualdad de (3) pasa a todo tramo. Al sumar se cancela el precio del corte interior, sin duplicar la reserva de ninguna capa. Aplicado al tramo de `Quoin.deep` con $M=1$ esto prohíbe el déficit. La deducción se formaliza en `Quoin.separate`, `clear`, `test`, `criterion` y `sharp`.

Para una lista alternante de $2k+1$ capas con $k\ge1$ escribimos las anchuras en las posiciones de conteo $\le r$ como $X_0,\dots,X_k$ y las intercaladas como $Y_1,\dots,Y_k$, con excesos $q_i$ en estas últimas. Como $X_{i-1}+Y_i+X_i=d+q_i$, queda la expresión
$$
 b=k(d-2rt)-rt+\sum_{i=1}^k q_i-\sum_{i=1}^{k-1}X_i .
$$
En particular, $b=q_1-t$ para tres capas. Para una sola capa $b=x-rt$. Esta reescritura se da en papel. El criterio en Lean usa directamente la suma de las anchuras.

## 4. Cuánto debe aumentar la parte antisimétrica para nueve

Sea $t=9,r\ge288$. Consideramos cualquier $P$ que cumpla la segunda desigualdad de (3) sobre las listas alternantes. En esta sección no se requiere la cota doble de (3). Escribimos
$$
 H(L,D)=P(L,L+D)-P(L+D,L).
$$

**Teorema 3.** Si $P$ es entera, existen $1<L\le1+5r/72$, $14\le D$ y $D+2L\le8r+2$ tales que
$$
 H(L,D)-H(1,D)>r/3000. \tag{5}
$$
La misma desigualdad se deduce en papel para precios reales mediante el argumento directo que sigue. El teorema formal verifica la versión entera y la versión en millonésimas. Para las millonésimas se permite además la regla alternativa de CII que exige el pago de todos los intervalos entre cortes pequeños consecutivos en palabras admisibles.

### Movimiento del corte en una progresión

Usamos la construcción de CII, sección 6, conservando la anchura izquierda real a lo largo de varios pasos. El primer tramo corto y su reflejo se leen entre los cortes $(L,L+D)$ y $(z,R)$, con
$$
 x=L+D,\quad y=27r-9+p-D-2L,\quad z=L+q-p,\quad R=x+1-q.
$$
Los excesos $p,q,1$ dan coste $q-9$. El desplazamiento es $h=2q-p-1$, de modo que $R=z+D-h$. Las condiciones suficientes de `Cant.Fit` incluyen
$$
 q(x+p-1)+py\le2rpq,\quad y\le(2r-z)q,\quad x\le rp,\quad z\le r.
$$
Las dos primeras garantizan los contactos y las dos últimas dan conteos interiores extremos $\le r$. Para la versión de CII se añade una anchura $2d$ a cada lado y se cierra, con las sumas de corte acotadas por $8r+2$. Al sumar las dos orientaciones queda
$$
 H(L,D)\le H(L+q-p,D-h)+2(q-9). \tag{6}
$$
La ventana $(q,p,L,D)=(15,1,1,14)$ da $H(1,14)\le6$ porque los cortes se intercambian.

Usamos las seis progresiones de CII. Desde $D_0=14$ incrementamos en pasos $h$ hasta el mayor valor $D_i$ permitido por el tope
$$
 M_i=\frac{p((2q-27)r+11-p-q)}{q-p},
 \qquad
 (q,p)=(14,5),(15,5),(15,7),(16,7),(16,8),(16,9)
$$
en ese orden. Escribimos $b_0=D_6$ y usamos las dos progresiones finales de `Oblique.fill`, con $(15,11)$ y $(16,10)$. Desde $b_0$ se añaden $18x_0+21y_0$, con $0\le x_0\le6$, $y_0\ge0$, hasta un valor $D_*$ que cumple
$$
 8r-38\le D_*\le8r,\qquad 13k+2D_*+11=27r.
$$
Los enteros se dan explícitamente en CII. El enlace largo de esa nota tiene conteos interiores extremos uno y exige
$$
 H(1,D_*)\ge9r-1-5k. \tag{7}
$$

Dentro de una misma progresión, leemos los pasos en orden decreciente desde un valor permitido $a$. En el paso de índice $i$ se usa $D=a-hi$, $L=1+(q-p)i$. Agrupamos hasta $m=\lfloor r/144\rfloor$ pasos a la vez. Comprobemos la validez de (6). Al inicio $x=a+1\le rp$ por el tope de la progresión. En las dos últimas vale por $a\le8r$. Al avanzar, $x$ disminuye en $q-1$, $y$ aumenta en $p-1$ y la suma $x+L$ disminuye en $p-1$. Por tanto la primera desigualdad de contacto se mantiene, pues el cambio de su miembro izquierdo es $-q(q-1)+p(p-1)<0$. El segundo vecino satisface $z\le1+10m$, y basta $y\le27r-12$, $q\ge14$ y $14(1+10m)\le r+12$. Las condiciones de positividad se siguen de $D-h\ge14$. Los ocho argumentos para sus respectivos topes se verifican por aritmética lineal en `CantSteps` y `CantRise`.

### Suma sin perder el estado en cada paso

Supongamos que falla (5). En un grupo de $\ell$ pasos de la misma progresión, la salida de un paso es exactamente la entrada del siguiente. Al sumar (6) solo se reemplaza la anchura izquierda final por uno. Se obtiene
$$
 H(1,a)\le H(1,a-h\ell)+2(q-9)\ell+r/3000. \tag{8}
$$
Los valores de $L,D$ usados al hacer el reemplazo cumplen los límites del teorema. Para $L=1$ la comparación es inmediata.

En un grupo completo $m\ge r/216$ y $h\ge18$. Por tanto $hm/250\ge r/3000$. Con
$$
 J(D)=H(1,D)-D/250
$$
el coste adicional de (8) se absorbe en cada grupo completo. Solo queda como máximo $r/3000$ por progresión para el último grupo incompleto. El número de grupos puede depender de $r$. El número de progresiones es ocho.

Aplicamos a $J$ la suma de las pendientes de CII, ecuación (10), con $J(14)\le6$ y las ocho correcciones. Se sigue que
$$
 H(1,D_*)\le
 \frac{1020096D_*-955793r+9770481}{1530144}+\frac{D_*}{250}+\frac{8r}{3000}.
$$
Por (7), al restar esta cota superior de la inferior se obtiene al menos
$$
 \frac{955793r-9770481}{1530144}-\frac{18r-42}{13}
 +\frac{4(8r-38)}{39}-\frac{8r}{250}-\frac{8r}{3000}>0.
$$
La última expresión afín es creciente y positiva ya en $r=288$. Contradicción. Esta prueba utiliza el mismo $H$ a lo largo de cada grupo y no supone simetría previa de $P$.

`Cant.batch`, `batchCost`, `series` y `band` prueban la suma para cualquier longitud. En Lean se usan unidades de una millonésima y se triplica el saldo, por lo que la corrección $D/250$ se escribe como $12000D$. `Cant.dualFull` enlaza los dos usos de (6) con sus hipótesis respectivas. `Cant.necessary` aplica el resultado al criterio alternante y `Cant.nine` reúne el teorema 2 y la restricción (5).

## 5. Contraste en diez y límites del resultado

Aplicamos el corte en conteos consecutivos $\le r$ a las siete palabras de CI con $t=10$. Los controles de ejemplo dan las siguientes multiplicidades. Todas las contribuciones de la segunda columna son de la forma $x-10r$, y las de la tercera de la forma $q-10$.

| $r$ | Una capa | Tres capas | Coste total |
|---|---|---|---|
| 10 | 2 | 33 | $-1$ |
| 11 | 2 | 36 | $-1$ |
| 12 | 2 | 40 | $0$ |
| 13 | 3 | 63 | $-1$ |
| 14 | 2 | 47 | $-1$ |
| 15 | 5 | 48 | $-1$ |
| 16 | 1 | 26 | $-1$ |

En los casos de coste $-1$ no puede existir el precio, incluso si se exigiera únicamente el pago de listas de una y tres capas. En el caso de coste cero, todo precio válido debe dar igualdad en **cada uno de los 42 tramos**, por cancelación cíclica de las diferencias. Los controles comprueban las siete palabras y los cierres de tres capas de todos estos tramos. La admisibilidad y los costes de las palabras de partida se verificaron en Lean en CI. El recuento por longitudes de esta sección se da como contraste reproducible en Python.

Estos ejemplos no autorizan a suprimir las listas alternantes de cinco o más capas del teorema 2. Tampoco demuestran por sí solos la cota en $r=12,t=10$. Persiste la cuestión de construir un precio explícito y justificarlo simultáneamente frente a todas las longitudes y todos los empalmes. Una vía es usar las identidades de la sección 3 y la reserva de las cadenas alternantes de VII para demostrar el pago de los tramos largos partiendo de desigualdades estrictamente locales. (5) excluye que se pueda ignorar la segunda anchura con un error sublineal uniforme en la parte antisimétrica.

## 6. Reproducción

En una carpeta independiente con Lean 4.37.1 y Python 3, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls110.py
sh reproduce110.sh
~~~

El paquete contiene 58 módulos, 17 de ellos nuevos, con 59 consultas de axiomas. Se ha recompilado en una carpeta limpia. Las consultas usan `propext`, `Classical.choice` y `Quot.sound`. Respecto a las fuentes existentes, `Quoin` generaliza los empalmes de CI y usa `LargeScan`, `LargePort` y `LargeCounter`. `Cant` usa las progresiones de CII y los segmentos de aquella nota. La prueba general de `Quoin.criterion` es independiente de las progresiones y de todas las palabras de ejemplo.

Los controles adicionales para $t=9$ reconstruyen las ventanas con la anchura izquierda variable en $r=288,500,2000$ y comprueban el margen frente al número de grupos. Ninguna de las verificaciones de ejemplo es hipótesis de los teoremas. No se repite la compilación global de la clasificación.
