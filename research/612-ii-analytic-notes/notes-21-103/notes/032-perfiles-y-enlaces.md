# Erdős 612(ii) · Cuatro desigualdades lineales, déficit unitario y cirugía por residuos

**Ivaj · Nota XXXII.** Trabajo asistido por IA. Se usa la reducción de Ivaj a las condiciones escalares. La equivalencia con grafos se cita. Los resultados de las secciones 1 a 5 y 7 son uniformes. En la sección 6 se dan cinco construcciones finitas con todos sus contactos. Estos casos ya están en la clasificación computacional previa. El objetivo aquí es explicar qué cambia al variar los parámetros. Sigue pendiente una demostración analítica completa.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 32`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 32 --export nota-32` y entre en `nota-32`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Una formulación lineal exacta de los contactos

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $d=t(3r-1)$, $r\ge2$, $t\ge1$. Para un periodo $n>0$ consideramos enteros $1\le a_i\le2d$ y $u_i=a_{i-1}+a_i+a_{i+1}-d>0$. Se cuentan las dos posiciones vecinas incluso cuando coincidan en el ciclo. Si $k_i=\lceil a_i/u_i\rceil$, los contactos son
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Usamos $x,y,z$ para las tres anchuras en torno a una posición y $p,q,w$ para sus excesos.

**Teorema.** La validez de todos los contactos equivale a poder elegir en cada posición, independientemente, algún entero $1\le m\le2r$ tal que
$$
\boxed{\begin{aligned}
 y&\le mq,\\
 y+x&\le mq+(2r-m)p,\\
 y+z&\le mq+(2r-m)w,\\
 y+x+z&\le mq+(2r-m)(p+w).
\end{aligned}}\tag{1}
$$
Se ha suprimido la desigualdad estricta $(m-1)q<y$. Para un $m$ fijo las cuatro pruebas son lineales en las anchuras y el grado.

**Demostración.** Los contactos dan (1) con $m=k_i$. Para la vuelta usamos primero las condiciones en las posiciones vecinas. Si $p\le q$ usamos el testigo $l$ en $x$. Por $x\le lp$ y $x+y\le lp+(2r-l)q$,
$$
 xq+yp=p(x+y)+(q-p)x\le2rpq.
$$
Si $q<p$ se intercambian las posiciones. También $zq+yw\le2rwq$. Por suma, para cualquiera de $(X,P)=(x,p),(z,w),(x+z,p+w)$ vale $Xq+yP\le2rPq$.

Ahora sea $k=\lceil y/q\rceil\le m$. Si $q\le P$, el lado derecho $mq+(2r-m)P$ aumenta o permanece fijo al sustituir $m$ por $k$. Si $q>P$, usamos la desigualdad anterior y $y\le kq$ para obtener
$$
 q(X+y)\le 2rPq+(q-P)y\le q\big(kq+(2r-k)P\big).
$$
Las cuatro pruebas valen por tanto con $k$. Tomando el máximo de las combinaciones de los dos cargos recuperamos exactamente el contacto. Se necesita la aplicación simultánea de (1) en el ciclo para deducir las desigualdades de las parejas. Los lemas son `Boxes.project`, `tighten` y `exactRelax`.

## 2. Se puede exigir un déficit de una sola unidad

Fijemos un índice $m$ que cumpla (1). Aumentemos las anchuras por cantidades no negativas $\delta_i$ y disminuyamos, si se desea, el grado. El incremento del exceso central es al menos $\delta_{i-1}+\delta_i+\delta_{i+1}$. Por tanto el aumento de $mq$ paga cualquier aumento del lado izquierdo en (1), y los términos con $2r-m$ tampoco decrecen. Con los mismos testigos las cuatro pruebas siguen siendo válidas. Por el teorema anterior se satisfacen los contactos para los techos efectivos nuevos. La cota superior de anchura, cuando se exige, se comprueba aparte.

A grado fijo, una palabra con suma $T_0$ admite por ello **todas** las sumas enteras entre $T_0$ y $2dn$, conservando el periodo. Se elige en el primer sitio el máximo entre la anchura anterior y lo que quedaría por poner si todos los demás estuviesen al máximo. Se repite en el resto del periodo. Como $2d\ge rt$, la existencia de un contraejemplo equivale a la de uno con
$$
 \boxed{\sum_i a_i=rtn-1.}\tag{2}
$$
Esto es `Boxes.exactUnit`. No se cambia el multiplicador al normalizar. En particular la suma de los excesos es $tn-3$.

## 3. Perfil común a distintos parámetros

Ponemos $f_i=a_i-rt$, $g_i=f_{i-1}+f_i+f_{i+1}$, $B_i=f_i-rg_i$. Entonces $u_i=t+g_i$ y (2) da $\sum f_i=-1$. Salvo en los subíndices, escribimos $-,0,+$ para las tres posiciones. Con $m=r+j$, (1) queda
$$
\begin{aligned}
 1-r&\le j\le r,\\
 B_0&\le j(t+g_0),\\
 B_0+B_-&\le j(g_0-g_-),\qquad B_0+B_+\le j(g_0-g_+),\\
 B_0+B_-+B_+&\le j(g_0-g_--g_+-t).
\end{aligned}\tag{3}
$$

**Criterio exacto.** Hay contraejemplo si y solo si existen un perfil entero periódico de suma $-1$ y testigos enteros de (3) en todas las posiciones, con $1\le rt+f_i\le2d$ y $1\le t+g_i$. Este es `Boxes.criterion`. El perfil sigue teniendo longitud arbitraria.

Las dos inecuaciones intermedias de (3) son independientes de $t$. Para $j=0$ las cuatro se reducen a $B_0+[B_-]_++[B_+]_+\le0$. Si el perfil y los $j$ se mantienen, la validez en dos multiplicadores implica validez en todos los intermedios. En efecto, al pasar de $t$ a $l$, si $\sigma_0,\sigma_2$ son las holguras de la primera y última fila de cargas, basta y es necesario que
$$
 -\sigma_0\le j(l-t)\le\sigma_2
$$
en cada posición, además de las cotas de dominio. Para $l\ge t$ estas últimas se conservan. De ahí una condición necesaria precisa para que un perfil válido se pierda al subir una unidad. Hay una posición donde ningún entero funciona con $t+1$, se tiene $B_0+[B_-]_++[B_+]_+>0$, y cada testigo anterior satisface
$$ j>0,\ \sigma_2<j\qquad\text{o bien}\qquad j<0,\ \sigma_0<-j .$$
Si en $t+1$ no existe ningún contraejemplo, esta condición afecta a cada perfil deficitario normalizado en $t$. No hay inferencia de monotonía general.

## 4. Una prueba exacta de pérdida en el rango intermedio

Sean $R\le S$ dos rangos con $R+S=2r$, a multiplicador fijo. Supongamos que el mismo perfil es admisible en ambos. En una posición sean $j_-,j_+$ los dos testigos de los extremos y $l=j_-+j_+$. Las cuatro filas de (3) se escriben $b\le j c$, con $b$ afín en el rango y
$$
 c\in\{t+g_0,\ g_0-g_-,\ g_0-g_+,\ g_0-g_--g_+-t\}.
$$
La holgura sumada de los extremos para cada fila es $D=lc-2b(r)\ge0$. Por tanto $l/2$ es admisible sobre los reales en el rango intermedio. La condición necesaria y suficiente para que **no exista ningún entero** allí es la conjunción siguiente.

1. $l$ es impar.
2. Hay una fila con $0\le D<c$.
3. Hay otra fila con $0\le D<-c$.

En efecto, las dos últimas condiciones excluyen respectivamente el suelo y el techo de $l/2$. Las cotas $1-r\le j\le r$ admiten ambos. Los demás enteros quedan excluidos por convexidad del intervalo. Las cotas de dominio del perfil siguen siendo válidas. `Boxes.middle` y `split` demuestran el criterio en una posición y en el periodo completo. Si todas las sumas de testigos son pares, en particular, un mismo perfil de déficit uno produce también un contraejemplo intermedio.

Como $D$ tiene la paridad de $c$ si $l$ es impar, las dos filas que impiden redondear tienen $|c|\ge2$. Se sigue que en la posición de fallo los excesos efectivos cumplen $q\ge2$ y $p+w\ge q+2$. Esta es una restricción sobre la pérdida de un perfil común. No se presupone que existan testigos extremos con el mismo perfil.

## 5. Una pérdida exactamente en el rango doce

Para $t=10$ y $r\ge10$ se suma $10r$ a cada entrada de
$$
 (-68,-86,157,-63,-97,230,230).
$$
La palabra de siete capas tiene excesos $(86,13,18,7,80,373,402)$. Todos los contactos son válidos **si y solo si $r\ne12$**. El saldo físico es $+303$. Este ejemplo demuestra un mecanismo local de salto y no decide el signo global en ningún rango.

Todas las parejas distintas de la de excesos $18,7$ tienen suma de techos a lo sumo $2r$, usando $\lceil x/p\rceil\le(x+p-1)/p$. En la pareja restante, de anchuras $y=10r+157$ y $z=10r-63$, la restricción en $z$ da
$$
 m=\left\lceil\frac{10r-63}7\right\rceil,\qquad 11m\le16r-94 .
$$
Basta esa condición. Si los recuentos suman a lo sumo $2r$ no hay cargo. Si suman más, la cota sobre $y+z$ desde $z$ es la más fuerte porque $18>7$. Escribiendo $7m=10r-63+e$, $e=(-3r)\bmod7$, se obtiene
$$
 11e\le2r+35.
$$
Desde $r=16$ es automática. Entre 10 y 15 solo puede fallar para $e=6$, equivalente a $r\equiv5\pmod7$. Únicamente falla en 12. Allí $7m\ge57$ y $11m\le98$ son incompatibles, y el contacto de $z$ excede la holgura en una unidad. Lean verifica las siete condiciones y el saldo en `BoxSeven`.

## 6. Cinco construcciones negativas para diez

Los ejemplos siguientes se obtuvieron buscando arcos cortos y combinando sus extremos por residuos. Damos las construcciones completas como controles de la reducción de la sección 7. Son cinco comprobaciones finitas directas. No se usan para extrapolar otros rangos.

Fijamos $d=30r-10$. Un arco empieza después de una letra 5 de exceso uno, en el estado $(x,L)=(X,5)$. Para cada terna $(p,q,w)$ se escriben $x,y,z$ y se actualiza el estado según
$$
 y=d+p-x-L,\quad z=L+q-p,\qquad (x,L)\gets(x+w-q,z).
$$
Al acabar el arco el estado es $(5,F)$. Se añaden $k$ pasos $(1,15,15)$ y a continuación se empieza el siguiente arco con su separador 5. Se comprueba $F+X'+14k=30r-14$ incluyendo el último enlace con el primero.

Para reconstruir cada palabra se leen en orden los arcos del rango correspondiente, escribiendo el separador antes de cada arco. Se muestran las ternas por filas y los parámetros $X,F,k$ delante.

**Rango 10**

* $(69,69,11)$ con $(11,17,2)$, $(9,17,4)$, $(7,17,5)$, $(6,16,8)$, $(3,18,8)$, $(2,17,11)$.
* $(63,63,11)$ con $(9,18,2)$, $(8,17,4)$, $(6,17,6)$, $(4,17,8)$, $(2,18,9)$.

**Rango 11**

* $(86,86,12)$ con $(11,17,2)$, $(9,18,3)$, $(7,18,4)$, $(6,17,6)$, $(4,18,7)$, $(3,18,9)$, $(2,17,11)$.
* $(62,62,12)$ con $(10,17,2)$, $(8,17,4)$, $(5,18,5)$, $(4,17,8)$, $(2,17,10)$.

**Rango 13**

* $(69,64,15)$ con $(10,17,2)$, $(8,17,3)$, $(5,18,5)$, $(4,18,6)$, $(2,18,8)$.
* $(102,102,15)$ con $(13,16,1)$, $(11,17,2)$, $(9,17,3)$, $(7,18,4)$, $(6,17,6)$, $(4,18,7)$, $(3,17,9)$, $(2,17,11)$, $(1,16,13)$.
* $(64,69,17)$ con $(8,18,2)$, $(6,18,4)$, $(5,17,6)$, $(3,18,7)$, $(2,17,10)$.

**Rango 14**

* $(98,82,16)$ con $(13,16,1)$, $(10,17,2)$, $(9,17,3)$, $(6,18,4)$, $(4,19,5)$, $(3,19,7)$, $(2,18,9)$.
* $(100,98,15)$ con $(13,16,1)$, $(10,17,2)$, $(10,16,3)$, $(8,17,4)$, $(5,18,5)$, $(4,17,7)$, $(4,16,10)$, $(2,17,10)$, $(1,16,13)$.

**Rango 15**

* $(127,123,15)$ con $(13,16,1)$, $(13,16,2)$, $(10,17,2)$, $(8,18,3)$, $(7,18,4)$, $(6,17,6)$, $(5,17,7)$, $(3,19,7)$, $(2,18,9)$, $(2,16,12)$, $(1,16,13)$.
* $(103,113,14)$ con $(11,17,2)$, $(11,16,2)$, $(7,19,3)$, $(6,18,4)$, $(4,19,5)$, $(3,18,7)$, $(3,16,11)$, $(2,16,12)$, $(1,17,12)$.

Los cinco periodos tienen longitudes $101,110,201,143,149$, en ese orden. Su saldo es $-1$ en cada caso. `Boxes.five` comprueba el cierre y el déficit estricto mediante `Large.Failure.counter`. Las definiciones de `BoxCases` solo usan las ternas mostradas y las repeticiones estacionarias. Los programas de control recalculan a partir de las anchuras cada exceso y cada techo.

### Qué impide trasladar estas palabras

En los cinco ejemplos aparece un enlace con cuatro posiciones $(5,x,y,5)$ de excesos $(1,15,15,1)$ y $x+y=30r$. Al subir de $t=10$ a 11 manteniendo el perfil, se añade $r$ a cada anchura y uno a cada exceso. La pareja interior sigue saturada, pues $x+y+2r=32r$. Su cargo interno ya consume toda la holgura de cada miembro. El nuevo ancho exterior $r+5$ de exceso dos exige por tanto
$$
 \min(x,y)\ \ge\ 16\left\lceil\frac{r+5}{2}\right\rceil-r .
$$
El primer par exterior, con anchura $F+14$ después del primer arco, lo incumple en los cinco casos. Esto descarta la traslación directa. La no existencia de **otras** palabras deficitarias en 11 no se sigue de aquí.

En cambio, al pasar de $r$ a $r+l$ manteniendo $t=10$ y el perfil, las anchuras aumentan en $10l$ y los excesos no cambian. Como la letra exterior tiene exceso uno, su recuento es $5+10l$ y su holgura cero. Luego los dos anchos interiores trasladados están acotados por $15(2r+2l-5-10l)$. Sumando y usando positividad se obtiene
$$
 0\le l,\qquad26l\le3r-15 .
$$
En particular para $r\le13$ este enlace impide todo cambio entero de rango. Esas dos afirmaciones se comprueban en `Seat.both` y `Seat.pin`. Los ejemplos de 11 y 13 no permiten interpolar un perfil común para obtener un contraejemplo en 12.

## 7. Cirugía de ciclos con enlaces estacionarios

Sean $P\ge2$, $1\le H\le r$, $W=P-1$, $J=d+1-H$, $c_0=2P+1-3t$. Suponemos $J+P-1\le2rP$, $J\le2d$ y $H\le2d$. Los dos casos de interés son
$$
 \begin{array}{c|c|c|c|c}
 (r,t)&P&H&W&J\\ \hline
 (r\ge16,9)&14&1&13&27r-9\\
 (r\ge10,10)&15&5&14&30r-14 .
 \end{array}
$$
Cada arco es un segmento ya admisible con un separador de ancho $H$ y exceso uno a cada lado. Los separadores no forman parte de su coste $u=\sum_{\rm arco}(u_i-t)$. En sus dos letras extremas exigimos recuento a lo sumo $2r-H$ y, para cada una de sus anchuras $V$,
$$
 J-V\le (2r-H)P,\qquad 2V\le J. \tag{4}
$$
En diez equivale para la anchura a $61\le V\le15r-7$. En nueve basta $2V\le27r-9$.

**Empalme físico.** Un final $F$ y el próximo inicio $X'$ se empalman si $X'\equiv J-F\pmod W$. Por (4) existe entonces $k\ge0$ con $F+X'+Wk=J$. El enlace coloca un separador y $k$ repeticiones de una pareja seguida de otro separador. Con $B=F$ al inicio, la pareja tiene anchos $J-B,\ B+W$, ambos de exceso $P$. Se sustituye $B$ por $B+W$.

Las dos anchuras de cada pareja son positivas, no superan $J$ y, por (4) en los extremos de la progresión, no superan $(2r-H)P$. No hay gasto hacia los separadores. En la pareja la suma vale $J+W\le2rP$, por lo que el contacto interno no excede la holgura de cada miembro. La ecuación del último separador es $B+H+X'=d+1$. La conexión tiene saldo $1-t+c_0k$. Esto incluye $k=0$ y se demuestra por inducción en `Seat.bridge` y `link`.

**Reducción.** A un arco de extremos $X,F$ se le asigna una arista
$$
 X\bmod W\longrightarrow (J-F)\bmod W,\qquad
 C=W(u+1-t)+c_0(J-X-F).
$$
Al sumar en una vuelta, el cambio entre el primer extremo de cada arco y el del siguiente se cancela. Se obtiene
$$
 \sum C=W\sum_{\rm ciclo}(u_i-t)=3W\left(\sum_i a_i-rtn\right).
$$
La condición de enlace solo depende de los dos residuos. Si un ciclo deficitario repite un residuo inicial se divide en dos vueltas por ese residuo. Las dos se pueden volver a ensamblar físicamente, y al menos una tiene coste negativo. La iteración deja un ciclo deficitario sin repetición de residuos, con a lo sumo $W$ arcos. `Boxes.short` implementa la separación y el descenso. `Seat.assemble`, `close` y `reduce` construyen los enlaces y la palabra desde las aristas. Se puede imponer cualquier familia de arcos representada por una condición sobre extremos y coste que preserve los segmentos utilizados.

**No se ha acotado la longitud interior de un arco.** La reducción se aplica a ciclos con los separadores y los extremos indicados. No se presupone que cualquier palabra tenga ya esa descomposición en arcos cortos. Tampoco se deduce que baste analizar uno solo.

### Una prueba de compensación que bastaría en esa clase

Si el arco se compone de ternas y $g=\sum(q-t)$ en sus centros, se tiene $u=3g-X-F+2H$ por la suma de las ecuaciones. En los dos casos anteriores $P-t=5$, por lo que
$$
 C/3=W(g+H-rt)+5(J-X-F).
$$
Tomemos un mismo entero $a$ y asociemos a cada residuo $i$ el precio $3((5i+a)\bmod W)$. La diferencia entre el precio final y el inicial es a lo sumo $C$ exactamente cuando
$$
 \left\lfloor\frac{5X+a}{W}\right\rfloor-
 \left\lfloor\frac{5(J-F)+a}{W}\right\rfloor
 \le g+H-rt .\tag{5}
$$
Si todos los arcos de la clase lo cumplen, la vuelta se paga por telescopado. Esto permite $C<0$ en arcos individuales. En particular para $(r,t)=(12,10)$ y $a=-58$ la condición es
$$
 \boxed{\left\lfloor\frac{5X-58}{14}\right\rfloor+
        \left\lceil\frac{5F-62}{14}\right\rceil\le g.}\tag{6}
$$
Los lemas `Seat.test9`, `test10`, `twelve`, `nineCycle` y `twelveCycle` prueban las equivalencias de pago y la suficiencia cíclica. El valor de $a$ en (6) se propuso a partir de exploración de arcos. **Falta demostrar (6) para una clase que baste o hallar otro reparto.** La reducción deja visible el problema de los extremos sin tratar (6) como hipótesis automática.

## 8. Reproducción y límites

Usar Lean 4.37.1 y Python 3 en una extracción limpia, con ambos en la ruta.

```sh
sha256sum -c SHA256SUMS
sh reproduce37.sh
```

Se incluyen tres dependencias previas, quince módulos nuevos y el guion de auditoría. De 85 consultas, una no usa axiomas y las otras declaran únicamente `propext`, `Classical.choice`, `Quot.sound` o subconjuntos. `BoxForms` a `BoxShape` contienen la normalización y el criterio de perfiles. `BoxMid`, `BoxRank` y `BoxSeven` tratan los redondeos. `BoxArcs` y `BoxCases` son las cinco verificaciones finitas. `BoxSurgery`, `BoxPorts`, `BoxWalk`, `BoxFees` y `BoxParity` prueban las operaciones con ciclos, la construcción de los enlaces y los obstáculos de traslación. `controls37.py` es independiente de Lean. Recalcula las palabras y los ejemplos y no forma parte de las pruebas generales.

Los métodos de exploración para escoger ejemplos y sugerir un precio se separan de la prueba, que no necesita ejecutar búsquedas. Las cinco palabras dan existencia en los cinco rangos señalados. El salto de siete capas no excluye otras construcciones. La equivalencia con perfiles no elimina la cuantificación sobre periodos. Queda abierta en este trabajo la prueba analítica general, en particular las mezclas de nueve, la positividad en $(12,10)$ y los pares que aún no tienen un argumento uniforme en XXX.
