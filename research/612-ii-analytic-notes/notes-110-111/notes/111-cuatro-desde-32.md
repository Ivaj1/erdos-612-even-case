# Erdős 612(ii) · Una palabra de 41 capas para el rango cuatro

**Ivaj · Nota CXI.** Con asistencia de IA en investigación, optimización exploratoria, programación, formalización y exposición. Se usan la orientación de contactos de XCV, los enlaces de LXXXI y la idea de variar sus alturas de XCIV. El diseño se orientó mediante modelos de programación lineal y entera sobre posibles cotas de los conteos. La demostración que sigue no emplea esos programas ni el inventario de la clasificación.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [LXXXI](../../notes-21-103/notes/081-multiplicadores-58.md) · [XCIV](../../notes-21-103/notes/094-tres-desde-26.md) · [XCV](../../notes-21-103/notes/095-centros-y-enlaces.md)

## Teorema

Para $r=4$ y **todo entero $t\ge32$** hay una palabra de periodo 41 con contactos enteros completos y suma de anchuras menor que $164t$. En Lean 4.37.1, `Yew.negative` prueba `Large.Counter 4 t` con la única hipótesis $32\le t$. La longitud corresponde a la construcción concreta de `Yew.chain`. La [comprobación adicional `E612.NoteCX.fortyOne`](../checks/AuditCycle.lean) incluye en su conclusión una lista cerrada de longitud 41, con suma estrictamente menor que $164t$. No se afirma que el periodo sea mínimo.

La fórmula reduce de $58$ a $32$ el umbral suficiente de LXXXI en este rango. En $t=38$ se obtiene déficit uno, igual que en $t=32$. La palabra individual de $t=17$ ya figura en XCV. Por [escala](../../notes-21-103/src/C/Covered.lean) cubre también $34$ y $51$. Los 26 valores de $32$ a $57$ amplían el intervalo uniforme. El [desglose de solapamientos](../AUDIT.md) distingue los corolarios anteriores y las evaluaciones adicionales de fórmulas previas. La presente prueba no incluye $18\le t\le31$ ni prueba el lado positivo de $r=4$. Tampoco resuelve el caso principal de nueve ni la clasificación analítica integral.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Dos centros y un enlace

Sean $d=11t$, $\ell=\lfloor(t-32)/12\rfloor$ y $s=11t\bmod7$. Definimos las alturas
$$
 (H_0,H_1,H_2,H_3,H_4)=
 \begin{cases}
 (2,2,2,2,2)&s\le2,\\
 (2,3,3,3,2)&s=3,\\
 (1,1,2,1,1)&s=4,\\
 (2,1,1,1,1)&s\ge5 .
 \end{cases}
$$
Escribimos $h=H_0,\ j=H_4$. Para $0\le i<4$ tomamos $\delta_i=H_{i+1}-H_i$ y
$$
 P_i=\left\lceil\frac{d-H_i-(2+i)\delta_i-\min(0,\delta_i)}7\right\rceil,\qquad Q_i=P_i+\delta_i .
$$
Las dos anchuras de enlace y los parámetros internos son
$$
\begin{aligned}
 B&=2t-\ell,\qquad A=d+5-j-B-\sum_{i=0}^3P_i,\\
 a&=\left\lfloor\frac{6A+7\lfloor A/2\rfloor+7h-d}{24}\right\rfloor,\qquad
 b=\left\lceil\frac{d+10a-6A}{7}\right\rceil,\\
 u&=\lceil B/2\rceil,\qquad
 v=\max\left(\left\lceil\frac{d+u-B-j}{6}\right\rceil,\left\lceil\frac{2B+u-j}{3}\right\rceil\right),
 \qquad z=j+v-u .
\end{aligned}
$$

Los centros son
$$
 C=(A,d-b-2a,2b,2a,d-2b-a,2a,2b,d-b-2a,A),
 \qquad D=(B,d+u-j-B,z).
$$
Con $X_0=A$ ponemos
$$
 G_i=d+1-H_i-X_i,\qquad X_{i+1}=X_i+P_i-1 .
$$
Resulta $X_4=d+1-j-B$. El enlace es
$$
 L=(H_0,G_0,X_1,H_1,G_1,X_2,H_2,G_2,X_3,H_3,G_3,X_4,H_4).
$$
Nuestra palabra, leída cíclicamente, es
$$
 \boxed{C,\ L,\ D,\ D^{\rm rev},\ L^{\rm rev}} .
$$
La longitud es $9+26+6=41$. Las dos copias de $D$ se encuentran en $z,z$. En la otra simetría el eje pasa por la capa $d-2b-a$ del centro largo.

## 2. Cotas y signo

Se usará el exceso $p$ de cada capa de anchura $x$, igual a la suma de las anchuras de su terna menos $d$. Su conteo es $\lceil x/p\rceil$. Las alturas del enlace tienen exceso uno. Los dos miembros de la pareja $G_i,X_{i+1}$ tienen excesos $P_i,Q_i$.

Pongamos $\epsilon_i=7P_i-d$. Si $s\le2$ son todos $-s$. Para $s=3$ son $(-3,-3,-3,4)$. Para $s=4$ son $(3,-4,3,3)$. Si $s\ge5$ son todos $7-s$. Por tanto $|7P_i-d|,|7Q_i-d|\le6$ y
$$
 7A=19t+7\ell+K,\quad K=35-7j-\sum_i\epsilon_i
 =\begin{cases}
 21+4s&s\le2,\\
 26&s=3,\\
 23&s=4,\\
 4s&s\ge5 .
 \end{cases}                                                       \tag{1}
$$
En particular $20\le K\le29$ y $19t/7<A\le20t/7$.

El tamaño de $a$ está elegido para garantizar
$$
 b+2a\le\lfloor A/2\rfloor+h,\qquad d+10a\le6A+7b .
$$
En efecto la primera es la condición de que el techo de la definición de $b$ quepa por debajo de ese entero. Para la siguiente comparación central hace falta $d+10b\le19a$. Para demostrarla basta
$$
 33a+60A-187t\ge54,                                                  \tag{2}
$$
pues $7(d+10b-19a)\le60-(33a+60A-187t)$ y el miembro izquierdo es múltiplo de siete.

Las pérdidas de redondeo dan
$$
 48a\ge19A+14h-22t-53,\qquad
 336a\ge207t+133\ell+19K+98h-371.                                 \tag{3}
$$
Así, $3t/5<a<3t/4$ por (3) y por el tope de $A$ en la fórmula de $a$. De hecho $a\ge207t/336$, luego $11t+10a>6A$ y $1\le b<t/2$. Para (2), al multiplicar su miembro izquierdo por $336$ obtenemos el minorante
$$
 -1281t+24549\ell+3507K+3234h-12243 .
$$
Para $\ell\ge1$ es al menos $9282+9177\ell>336\cdot54$ usando $t\le43+12\ell$ y el mínimo de $3507K+3234h$ de (1). Para $\ell=0$ basta el mismo minorante con $t\le43$ cuando $K\ge24$. Con $K=20,21,23$ y $t\le43$, la congruencia de (1) deja por debajo de la cota suficiente del minorante solo $t=38,42,43$. Sustituyendo en la expresión entera de (2) se obtiene respectivamente $79,57,83$.

Al sumar las anchuras encontramos
$$
 \sum C=3d+2A-a,\quad \sum D=d+v,\quad \sum L=5d+5-A-B,
 \qquad
 \Delta=164t-\sum_{\rm ciclo}x=2B-2v+a-t-10 .                       \tag{4}
$$
La primera identidad usa la cancelación de $b$ entre las tres capas interiores grandes y las dos de anchura $2b$. Esta cancelación permite ajustar los contactos de $C$ sin pagar por ese ajuste en (4).

En ambas ramas del máximo para $v$ vale $6v\le10t+(\ell+11)/2-j$. Para la segunda se usa $2u\le B+1$. Con (3) concluimos
$$
 336\Delta\ge95t-595\ell+19K+98h+112j-4347 .                       \tag{5}
$$
El último grupo $19K+98h+112j-4347$ es al menos $-3700$. Para $\ell\ge2$ se concluye usando $t\ge32+12\ell$. Si $\ell=1$ basta $t\ge46$ y para $44,45$ el miembro derecho de (5) vale $133,21$. Cuando $\ell=0$ basta $t\ge39$. Para $t=32+e$ con $0\le e<7$ se tiene $B=2t$, $v=\lceil(10t-j)/6\rceil$ y al sustituir el único resto $s=(2+4e)\bmod7$ en (1) y (4) se obtiene $\Delta=1+[e=3]$, donde el corchete es un indicador. En todas las ramas $\Delta>0$. Estas cuentas cortas controlan los errores enteros de una misma fórmula y no requieren buscar palabras individuales.

**Margen cuantitativo.** Para todo $t\ge32$ la misma palabra satisface
$$
 \Delta\ge \max\left(1,\left\lceil\frac{545t-25360}{4032}\right\rceil\right),
 \qquad \lim_{t\to\infty}\frac{\Delta}{t}=\frac{545}{4032}.
$$
La desigualdad se deduce de (5), del mínimo $-3700$ y de $12\ell\le t-32$. Para el límite se dividen las fórmulas por $t$. Entonces $B/t\to23/12$, $A/t\to235/84$, $a/t\to2617/4032$ y $v/t\to241/144$ por la primera rama del máximo. Esta rama alcanza el máximo para todo $t\ge32$, pues al llevar ambos argumentos al denominador seis la diferencia de numeradores es $d-5B-u+j\ge j>0$. Los dos techos pueden empatar. Se aplica (4). Este corolario cuantitativo se deduce en papel. La [verificación por clases afines](../checks/affine41.py) obtiene además $\Delta(t+4032)=\Delta(t)+545$ para todo $t\ge32$. El enunciado final en Lean es la existencia del contraejemplo.

## 3. Comprobación completa de contactos

Con conteo $m=\lceil x/p\rceil$ se exige $x+[x_- - (8-m)p_-]_+ + [x_+ - (8-m)p_+]_+\le mp$ en cada centro. Si dos conteos adyacentes suman a lo sumo ocho, los cobros mutuos se anulan.

En $C$, desde la izquierda hasta la capa central, los excesos son
$$
 A+h-b-2a,\quad A+b-2a,\quad b,\quad a,\quad 3a-2b .
$$
Las cotas de conteo respectivas son $2,6,2,2,6$. La primera se sigue de $b+2a\le\lfloor A/2\rfloor+h$. La segunda equivale a $d+10a\le6A+7b$. La última equivale a $d+10b\le19a$. Las otras dos son igualdades. Todas las anchuras son positivas y menores que $2d$ por las cotas de $A,a,b$ y todos los excesos son positivos por estas comparaciones. El otro lado es el reflejo.

En $D$ los excesos son $u,v,v+z-B$ y las cotas de conteo son $2,6,2$. La primera viene del techo que define $u$, la segunda del primer término de $v$ y la tercera equivale a $3v\ge2B+u-j$. Se tiene $1.9t<B\le2t$, $u\le t$, $v<2t$ y $z>0$ porque $6z\ge d-B-5u+5j$. Por tanto todas las anchuras están en el intervalo requerido. También en la unión $z,z$ son libres los contactos.

Para la pareja $G_i,X_{i+1}$ ponemos $k=6-i$ y usamos las cotas de conteo $k,9-k$. Las cotas $|7P_i-d|,|7Q_i-d|\le6$ y $19t<7A\le20t$ implican
$$
 19t+i(11t-13)\le7X_i\le20t+i(11t-1).
$$
Así $G_i>0$, $X_{i+1}>0$ y ambas anchuras son menores que $2d$. Al multiplicar por siete, los márgenes de $G_i\le kP_i$ y $X_{i+1}\le(9-k)Q_i$ son al menos $8t-36-7i$ y $2t-17-5i$, respectivamente. Los excesos son positivos. Las alturas del enlace tienen conteos acotados por $2,3,3,3,2$. Con estos topes, sus contactos con las parejas y con los centros son libres.

Dentro de una pareja, si la suma de los conteos excede ocho ambos alcanzan sus topes. Para que se paguen los dos contactos basta
$$
 G_i+X_{i+1}\le
 \min\big(kP_i+(8-k)Q_i,\ (k-1)P_i+(9-k)Q_i\big) .
$$
El miembro izquierdo vale $d-H_i+P_i$. Al sustituir $Q_i=P_i+\delta_i$, la comparación es exactamente la cota que define $P_i$. Cada miembro solo puede tener cobro desde esta pareja. Se pagan por ello las sumas completas y no queda condición en los empalmes. Esto prueba el teorema.

## 4. Verificación y alcance

`YewPair` adapta los lemas de parejas de XCIV al rango cuatro. `YewLong` construye el ciclo, prueba todos los empalmes y deriva la desigualdad del coste. `YewFormula` fija los redondeos y `YewBase` controla la primera capa del centro largo. `YewGuard` prueba las dos condiciones críticas con aritmética lineal entera, separando $t\ge100$ del intervalo inferior. La demostración en papel de la sección 2 da las estimaciones explícitas para reemplazar esa separación automática. `YewFlat`, `YewThree`, `YewFour` y `YewFive` sustituyen las cuatro elecciones de alturas, cada una con $t$ variable. `YewAll` demuestra el enunciado para todo $t\ge32$. Se reutilizan `LargeScan`, `LargePort`, `HalfCore` y `LargeCounter`, incluida la conversión de un ciclo de capas a `Large.Counter`.

El paquete contiene 14 módulos Lean, diez de ellos nuevos. Se recompilaron en limpio con Lean 4.37.1. En las 16 consultas de axiomas, quince usan solo `propext`, `Classical.choice` y `Quot.sound`, y una no requiere axiomas. El enlace previo con grafos se cita y no se recompila. El control auxiliar de Python calcula los excesos a partir de las anchuras sin usar las cotas de conteos. Comprueba el contacto conjunto y el déficit directamente en ejemplos pequeños y grandes. La prueba de signo en Lean no depende de ese control.

Para reproducir, desde `notes-110-111` de la rama analítica y con Lean 4.37.1 y Python 3.10 o posterior, ejecutar

~~~sh
set -e
python3 verify.py --export 111 nota-111
cd nota-111
sha256sum -c SHA256SUMS
sh reproduce118.sh
~~~

Las notas LXXXI, XCIV y XCV están enlazadas al principio. La [reproducción conjunta](../README.md) verifica también la longitud, los ensayos de cobertura anterior y las clases afines. Esta construcción es independiente de los precios estudiados en CX y de la certificación computacional global.
