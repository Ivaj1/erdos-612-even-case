# Erdős 612(ii) · La clasificación desde 360 con una reserva reforzada

**Ivaj · Nota CXXXI.** Con asistencia de IA en investigación, formalización, cálculo racional y exposición. Es una adenda a CXXVIII. El signo opuesto procede de CXXX.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultado y alcance

Sea $r\ge360$ entero. En la parametrización entera $t\ge1$, $d_0=t(3r-1)$, se tiene
$$
 \boxed{\text{La cota eventual de diámetro vale si y sólo si }t\le9.}
$$
En particular, en el caso $t=9$ se demuestra que $\sum_i a_i\ge9rN$ para **todo** periodo positivo $N$ y todas las palabras con los contactos enteros de CXXVIII, sección 1. El cambio respecto de esa nota afecta al coste de entrada. Se mejora el término constante perdido en una frontera y se desplaza una de las rectas que miden el coste de los pasos previos a la primera pérdida. Los dos cambios se necesitan en distintas partes del borde.

El enunciado conjunto usa aritmética finita común a los rangos y argumentos en papel. No es la demostración puramente analítica de la clasificación completa. Se reduce de 500 a 360 el inicio de la región donde se tienen ambos signos por esta vía. No se atribuye a Lean el enunciado conjunto. No se consultan certificados por rango.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

La razón $(3r-1)/(rd_0)$ es $1/(rt)$. Para descartar un fallo con $t=9$ se aplica `eventual_iff`, `Scalar.width_iff` y `Word.contacts`. El paso de restas truncadas a partes positivas y de divisiones naturales a techos es el de CXXVIII. Para el otro signo se aplica `Word.refute`. Las referencias a `Port`, `Spire`, `Beam` y `Crag` son a las fuentes de C.

## 2. Pago adicional en la frontera

Conservamos la marca $A+B\le14r-9,\ 2A+B\le27r-9,\ A+2B\le27r-9$. Ponemos $h=14r-A-B$. En la reserva de CXXVIII, para $A\ge B$ y $5(A+B)\ge67r+5$ sustituimos el antiguo $T_*$ por
$$
 T=\min\bigg(F(h),\,27r-36-2A-B,\,\left\lfloor(27r-82-A-2B)/2\right\rfloor\bigg),
 \qquad
 F(h)=
 \begin{cases}
   h-26 & h<24,\\
   \max(3,h-26)&h\ge24.
 \end{cases}
$$
Usamos por tanto $\max(B_0,(r-1)T/2)$ en esa región. En el resto se mantiene la reserva de CXXVIII. La mejora sólo interviene si $24\le h\le28$ y $T\le3$, por `Dove.mode`. En cualquier marca `Dove.shape` acota $T$ y, por $T_*\le T$, también el antiguo $T_*$. Esto permite prescindir de la hipótesis $r\ge390$ de `Glade.cap` en ambos sentidos, incluso si $A<B$. El límite de los huecos de cuatro posiciones sigue cumpliéndose porque $T\le[27r-32-2A-B]_+$.

En una llegada escribimos $(A,B)=(R,z)$, $x=A+q-w$, $L=B+p-q$ y $(x,L)$ está sin marcar. Se usan $e=1/r$, $X=x/r$, $Z=B/r$, $g=X/p$, $c=2(x+L)/r-27+9e$, $m=p+q+w-27$. La cantidad disponible es
$$
 J=2(1+e)(m+(9-q)e)-p(1-g)^2-c(1-g).
$$
Para $T>T_*$, al negar la marca se obtiene por `Dove.casesOfOuter` una de las condiciones
$$
 T\le p+q-2w-28,\qquad T\le p+2q+2w-57,\qquad
 3\le p-w-18,\qquad
 (16\le p-w\le20\ \text{ y }\ 2q+3w\le43).
$$
Las tres primeras se pagan con `Glade.fee` y `Glade.gain`, que no exigen $r\ge390$. Falta la cuarta. En ella $q\ge7$ da $w\le9$, $q\le20$ y $17\le p\le29$. Por `Dove.localSize`,
$$
  X+Z\ge13.9,\quad 6\le X\le14,\quad w=1\Longrightarrow q\ge12 .
$$
Para ver la última implicación, se tiene $B\ge r-47$ por la marca y la suma. Si $w=1$ la pareja derecha daría $13r+1\le q(2r-B)\le11(r+47)$ con $q\le11$, imposible.

Ponemos $\tau=13/q$. Las parejas y $y\ge13r+w$ dan $\tau\le2-g$ y $Z\tau\le w$. Afirmamos
$$
                         X(2-g)+2q+3w\ge42.                              \tag{1}
$$
Para $w\ge2$ basta $2q+13.9\tau\ge38$ por un cuadrado. Para $w=1$ y $q\ge14$ se tiene $2q+13.9\tau\ge40$, multiplicando por $q$ y usando $(q-14)(2q-12)\ge0$. Si $q=12,13$ se tiene $Z\le1$, $X\ge12.9$ y $g\le14/17$, luego $X(2-g)\ge12.9\cdot20/17>15$. Esto prueba (1) y es `Dove.payment`.

Por otra parte, $g\ge1/5$, $0\le c\le1+31e$ y $p+w\ge18$. Desarrollando,
$$
 J=p+2q+2w-54+X(2-g)-c(1-g)+2e(p+w-18)+2(9-q)e^2 .
$$
Los cuatro primeros términos junto con $X(2-g)$ dan al menos $16-54+42=4$. Se pierde a lo sumo $(4/5)(1+31/360)+22/360^2<1$. En particular $J\ge3(1-e^2)\ge T(1-e^2)$ como certifica `Dove.pay`. Se puede aplicar la garantía en ambos extremos con su propia orientación, conservando el reparto disjunto de CXXVIII, sección 2.

Sea $B_1$ la reserva resultante. La etiqueta se sigue definiendo como $j=\lfloor n\rfloor+\lceil n\rceil$ con $n=(A-B-3B_1)/(3r-1)$. Para $A\ge B$ cerca del borde, además de $j\le7$ y de (1) de CXXVIII se dispone de
$$
                 j+T\le10,\qquad B\ge3\Longrightarrow j+\min(4,T)\le9 .
$$
En efecto $2(A-B)+2T\le10(3r-1)$, y cuando $B\ge3$ se tiene $2(A-B)+2\min(4,T)\le9(3r-1)$ por `Dove.shape`. Para cada uno de los dos valores $T'$ empleados se usa $3B_1\ge3(r-1)T'/2$ y se redondea como en `Port.limit`.

## 3. Desplazamiento de la recta de entrada

Definimos
$$
 \begin{aligned}
 J_*(x,L)&=\min(14r,\max(x+14L,2x+L-13r+24)),\\
 K_*(x,L)&=67(2x+L+[L-r]_+)+24(J_*(x,L)-14r).
 \end{aligned}
$$
El sumando nuevo en la segunda recta es 24. Las condiciones de la etiqueta, junto a las tres alternativas de `Port.distance`, dan para el extremo superior $(A,B)$
$$
                K_*(A,B)\ge1809r-3082-804(7-j).                         \tag{2}
$$
La comparación lineal, con todas las ramas de los mínimos, es `Dove.rail`. Por ejemplo, si $j=7$, $B\ge3$ y se está cerca del borde, debe ser $T\le2$. Si se activa $F$ se tiene $h\le23$ y la pérdida en el primer sumando está acotada por $134\cdot23=3082$. Si se activa la segunda cara, la recta desplazada limita la pérdida adicional del segundo sumando.

El incremento $+24$ es compatible con toda transición de saldo positivo. Para $m=1$ se tiene $12\le q\le26$ y
$$
                       x+24\le13r+13L.                                  \tag{3}
$$
De fallar (3), $x>13r-24$. La primera pareja, $p\le27-q$ y la ecuación de la terna dan
$$
       (2q-27)x\le(27-q)((2q-27)r+q-18+L).
$$
Aquí el reemplazo de $p$ utiliza $x+(2q-27)r+9-(27-q)-p+L\ge0$. La última desigualdad en $x$ contradice el fallo de (3) junto con $2x+L\le27r-9$, para los quince enteros $12\le q\le26$. `Dove.one` da las sustituciones exactas.

Sea $\sigma=2R+z+25m-2x-L=24(m-1)+3(w-1)$. Por `Port.paidStep`,
$$
 24\min(14r+44,x+14L)\le24\min(14r+44,R+14z)+67\sigma .
$$
Aplicando (3) si $m=1$, o $\sigma\ge24$ si $m\ge2$, se deduce
$$
                         24(J_*(x,L)-J_*(R,z))\le67\sigma .
$$
Es `Dove.tollPaid`. Si $L>r$ y $67\sigma<336(p-q)$, se usa `Spire.late`, que da $14r\le R+14z$ y $L-z\le\sigma$. Así, en todos los casos,
$$
                         K_*(x,L)\le K_*(R,z)+1675m .                    \tag{4}
$$
Se comprueba en `Dove.gain`. En el origen del primer paso de saldo no positivo, $x\le12r$ y el nuevo $K_*$ coincide con el anterior por `Dove.matchLow`. Por ello siguen aplicándose las dos comparaciones con $Z_{37},Z_{51}$.

## 4. Recorrido dentro de la banda

Con $I$ la suma de los pasos anteriores, $\lambda=(I-j/2)/r$, $d=(x-L)/r$ y $H=\Phi/r$ de CXXVIII, (2) y (4) sustituyen las cotas de entrada por
$$
 \begin{aligned}
 37\lambda&\ge2,\quad Z_\theta/r+\theta\lambda\ge c_\theta,\qquad
 0.4H+37\lambda\ge h_*(d),\\
 c_{37}&=35.659-198/360,\qquad c_{51}=40.28-273/360,\qquad
 h_*(d)=39.96-198/360-2.16d .
 \end{aligned}
$$
Son `Dove.early` y `credit`. `Dove.reset` y `neutralOnly` tratan el último retorno desde fuera y el prefijo estrictamente positivo seguido de cruce no negativo. Se usa la misma banda $U=8.5$ y la misma división proporcional del último paso negativo. El coste de retorno utiliza ahora $[U-d-18/360]_+$. Las dos cotas iniciales de la iteración son `Dove.toll` y `terminal`.

Para precisar las dependencias, las comparaciones locales `Crag` empleadas en las secciones 4 y 5 de CXXVIII se vuelven a aplicar en papel. La [especialización local](../checks/local360.py) comprueba en Lean las doce declaraciones de `CragBase`, `CragSecond`, `CragInitial` y `CragFront` con el umbral reducido. En la comparación de las máscaras, $6.6r+1-34>5.5r$ y $x+L\le14r-9$ siguen bastando. La región $x+L<9.4r$ con corrección positiva queda a distancia mayor que 30 de la activación de $P_0$, incluso con el rango 360. `Spire.price` y `vanish` sólo requieren 80. La comparación `Crag.backwards` y la parte de grandes pasos `widePay` son independientes del cambio de rango. En los restantes pasos `Dove.faces` acota el error en cada extremo con denominador 360 y `Dove.shadow` usa $54/360$ en el caso de corrección positiva. No se modifica la regla de monotonía de las dos cantidades de (9) de CXXVIII ni el criterio final $H+5d\le62.5$ en una pérdida.

La recurrencia de CXXVIII, con las constantes anteriores, da 111 perfiles. Se elige 37 en los 86 primeros y 51 en los 25 restantes. El programa `sweep138.py` genera los perfiles sin datos de entrada. El cálculo de control `controls138.py` verifica las desigualdades en los intervalos reales mediante fracciones exactas. Da un máximo de 27 tramos de perfil, 2232 tramos acumulados de pares de pendientes tras fusionar adyacentes iguales y 82695 direcciones acumuladas antes de la última restricción. Resulta
$$
             \min_{0\le d\le8.5}(K_{111}(d)+5d)
                 =\frac{126666903557}{2000000000}>62.5.
$$
Por (9) y (10) de CXXVIII, si el prefijo no pagara su cruce, este perfil estaría por debajo de la altura en todo el camino. La pérdida necesaria lo contradice. Las sumas en los tramos y en los huecos se cierran como en las secciones 2 y 3 de CXXVIII, con la etiqueta reforzada y la [partición corregida al llegar a la diagonal](128-perfiles-nueve-390.md). La llegada con $D_T=0$ usa el paso negativo completo o se detiene antes del paso no negativo. Así queda demostrado el resultado para nueve con aritmética externa.

## 5. Los demás multiplicadores

Para $r\ge360$ se aplican los siguientes resultados en sus propios dominios.

| Multiplicadores | Signo | Justificación en palabras |
|---|---|---|
| $1\le t\le6$ | Sí | LV, `Piers.throughSix` |
| $t=7$ | Sí | LXXXVI, `Mesa.seven` |
| $t=8$ | Sí | CXXVII, `Aspen.eight` |
| $t=9$ | Sí | Esta nota y CXXVIII, argumento en papel con cálculo racional común |
| $t=10$ | No | CVI, `Fir.ten` |
| $t=11$ | No | CXXX, `Marsh.eleven` |
| $12\le t\le57$ | No | CXXX, cálculo común en ocho familias y ensamblaje en papel con lemas Lean |
| $t\ge58$ | No | LXXXI, `Delta.global58` |

Los solapamientos con los resultados anteriores no exigen ninguna hipótesis de monotonía. Para ocho basta aquí el teorema de Lean desde 200. CXXIX proporciona la mejora independiente a 115 por cálculo externo.

## 6. Reproducción y frontera pendiente

Desde `notes-128-132`, con Lean 4.37.1, Python 3.10 o posterior sin optimización y una consola POSIX, ejecutar con un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 131 nota-131
cd nota-131
sha256sum --quiet -c SHA256SUMS
sh reproduce138.sh
python3 controls138.py
~~~

Hay once módulos, seis de CXXVIII y cinco nuevos en `E612.Dove`. Los 19 controles nuevos de axiomas sólo registran `propext`, `Classical.choice` y `Quot.sound`. El argumento que enlaza las hipótesis de los lemas con la palabra, las especializaciones de C, los perfiles numéricos, la combinación de los resultados y el paso a grafos no forman un teorema conjunto verificado por Lean. Véanse [C](../../notes-21-103/notes/100-nueve-desde-2000.md), [CXXVIII](128-perfiles-nueve-390.md) y [CXXX](130-negativos-360.md).

La reducción del umbral a 360 deja abierta la prueba uniforme de nueve desde 16. El coste constante perdido en la llegada y la proyección de contactos con errores de tamaño inverso al rango siguen limitando este argumento. Tampoco se da una demostración puramente analítica para los rangos bajos, en particular para $(12,10)$. Las igualdades y los contraejemplos de las notas anteriores se mantienen.
