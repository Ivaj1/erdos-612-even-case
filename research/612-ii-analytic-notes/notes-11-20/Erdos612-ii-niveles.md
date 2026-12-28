# Erdős 612(ii) · Transporte por niveles y subdivisión de los enlaces

**Ivaj · Vigésima nota analítica · Borrador para revisión.** Investigación y verificación asistidas por IA. Se citan los trabajos anteriores de Ivaj, en particular las notas XI y XVIII. El argumento aprovecha la distinción entre pasos de suma 27 y pasos de suma estrictamente mayor.

## Alcance

Sea $t=9$ y $r\ge16$. Se retienen todos los pasos rojos de un ciclo y se llama $L$ a la suma de sus pérdidas. Sea $b$ el número de enlaces entre rojos consecutivos que contienen al menos un hueco y sea $Z$ la cantidad de pasos marcados de suma exactamente 27 que están dentro de esos $b$ enlaces. En toda palabra deficitaria se tendría
$$
 \boxed{\qquad b\ge1,\qquad L+\frac{24}{25}Z\ \ge\
          \frac{34r-427}{42}\, b+3 .\qquad}\tag{1}
$$
Para $Z=0$ el coeficiente de $b$ crece como $17r/21$. La nota XI daba un coeficiente asintótico $r/7$ independiente de $Z$, que se conserva. Se demuestra algo más preciso. En cada dirección se pueden descontar solo los niveles de una reserva que atraviesan los pasos de suma 27, sin contar dos veces los solapamientos. El pago obtenido es óptimo entre las contracciones monótonas de esa reserva bajo las condiciones de la sección 3.

Por último, **cualquier subintervalo sin pasos rojos, con extremos marcados, pierde a lo sumo ocho**, aunque atraviese muchos huecos. Si un extremo está en la banda de los rojos pierde a lo sumo cuatro, y si ambos lo están tiene saldo no negativo. Es posible conservar exactamente una selección arbitraria de pasos y repartir el resto por subintervalos. Se demuestra en Lean el ensamblaje hasta la vuelta completa, con las hipótesis de contacto. Queda abierto demostrar que en toda palabra existe una elección suficiente.

## 1. Notación

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $d=27r-9,\ N=r-1,\ K=3r-1$. Se consideran enteros positivos $a_i$ de periodo $n>0$, con $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $k_i=\lceil a_i/u_i\rceil$. Las condiciones de contacto son
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Los vecinos se cuentan por separado. Para un intervalo de cortes $i\to j$ se pone $J(i,j)=\sum_{i<s\le j}(u_s-9)$, desenrollando el ciclo. En una vuelta $J=3E$, con $E=\sum_{i=0}^{n-1}a_i-9rn$.

Se marca $X_i=(a_{i+1},a_i)=(A,B)$ si $A+B+9<14r$ y $A+B+\max(A,B)<d$. Dos marcas distan al menos tres. En un paso entre marcas a distancia tres se escribe
$$
 (a_i,\ldots,a_{i+4})=(B,x,y,z,R),\quad
 (u_{i+1},u_{i+2},u_{i+3})=(p,q,w),\quad m=p+q+w-27,
$$
$$
 X=(x,B),\qquad X'=(R,z)=(x-\alpha,B+\beta),\qquad
 \alpha=q-w,\quad\beta=q-p.
$$
El paso es rojo para $m<0$. Llamamos neutro al de $m=0$. Un hueco separa marcas consecutivas a distancia superior a tres. Un enlace va desde el final de un rojo hasta el comienzo del siguiente rojo, incluido el enlace de cierre. Puede ser vacío. Un intervalo tranquilo es cualquier intervalo entre marcas sin pasos rojos completos en su interior, incluidos los que tocan los extremos. Todos los enlaces son tranquilos. Usamos la banda $\max(A,B)\le8r-14,\ A+B\le10r-20$ de la nota XI, que contiene los dos cortes de cada rojo.

## 2. Una reserva que solo necesita correcciones en los pasos neutros

En una marca se define
$$
 S(A,B)=\min\left(\frac{14r-9-A-B}{14},
                 \frac{d-2A-B}{25},\frac{d-A-2B}{25}\right)-\frac{21}{4}.
$$
En las definiciones de Lean se multiplica por 42700 y se permite truncar el mínimo a una altura arbitraria antes de restar la constante. Elegir el truncamiento $42700r$ deja el mínimo intacto en todas las marcas. Denotamos por $X^*$ el intercambio de las coordenadas.

Recordemos el reparto exterior utilizado en la nota XI. Escribimos
$$
 M(X)=\min(28r-18-2A-2B,d-2A-B,d-A-2B),
$$
$$
 h(X)=\frac{\max(r[M(X)-30]_+,11r-12B)-4(A-B)}{4K}.
$$
Un hueco $X\to Y$ paga $J\ge h(X^*)+h(Y)$. En una cadena tranquila de pasos a distancia tres, $J+h(X)+h(Y^*)\ge0$ y $J\ge0$. Si $X$ está en la banda se tiene $J+h(Y^*)\ge0$. Si lo está $Y$ se tiene $J+h(X)\ge0$. Son los lemas `bridge`, `neutral`, `right` y `left`, usando la no negatividad de `feeAt` en los dos últimos. Por `Pass.dominated`,
$$ S(X)\le h(X),\qquad S(X)=S(X^*)\le h(X^*). $$
En efecto $S+21/4\le M/25$ y $2(A-B)\le d-M-3B$. En la comparación se usa que el máximo del numerador de $h$ supera tanto $r(M-30)$ como $11r-12B$ y cero. La demostración es la de `Loop.coverage` sin su truncamiento fijo.

**Transferencia.** Si $m\ge1$, se tiene $|S(X')-S(X)|\le m$. Si $m=0$ se tiene $|S(X')-S(X)|\le24/25$. Basta comparar por separado las tres entradas. Sus incrementos son
$$
 \frac{p-w}{14},\qquad \frac{27+m-3w}{25},\qquad
 -\frac{27+m-3p}{25}.
$$
Para $m=0$, $q\ge14$ y $p+w\le13$. Para $m=1$, $q\ge12$ y $p+w\le16$. Para $m=2$, $q\ge11$ y para $m\ge3$ basta $q\ge7$. Estas cotas vienen de las parejas de la nota XVIII. Dan los límites anteriores por $p,w\ge1$, incluidos los incrementos negativos.

**En un extremo rojo** se tiene
$$ S(X)\ge(34r-427)/84. \tag{2} $$
Para $14\le q\le18$ las parejas dan $(q-p-w)x\le p(2q-27)N$ y la desigualdad reflejada para $z$. De $p+w\le26-q$ se obtiene
$$
 3(x+z)\le25N,\qquad 2\max(x,z)\le15N.
$$
Para la primera, el máximo de $(26-q)(2q-27)/(2q-26)$ entre esos cinco enteros es $25/3$ en $q=16$. Para la segunda se sustituye $26-q$ por $25-q$ solo en el numerador. Desde $q=19$ basta $x+z\le(p+w)N\le7N$ como en XVIII. Ahora $\alpha,\beta\ge3$. Sustituyendo $x+B=x+z-\beta$ y $R+z=x+z-\alpha$ en las tres entradas del mínimo sale (2).

**Variación total.** Para todo intervalo tranquilo $X\to Y$ con algún hueco se cumple
$$ J\ \ge\ S(X)+S(Y)-\sum_{\text{pasos neutros}}|\Delta S|.\tag{3} $$
En efecto se suman los incrementos hacia atrás desde el primer hueco hasta $X$, y hacia delante desde el último hueco hasta $Y$. Las cadenas tranquilas intermedias son absorbidas por las dos reservas adyacentes mediante `neutral`. A las dos cadenas exteriores les basta la transferencia y el pago por $h$. Cuando hay un solo hueco interviene una única vez, una reserva en cada extremo. Si se extiende la suma de variaciones a todo el intervalo, la cota sigue siendo válida.

Aplicando (2) y (3) a los $b$ enlaces con huecos, reteniendo los $-L$ de los rojos y usando $J\ge0$ en los otros enlaces, se obtiene
$$ 3E\ge-L+\frac{34r-427}{42}\,b-\frac{24}{25}Z. $$
La integridad de $E$ da (1). El hecho de que $E<0$ implica la existencia de rojos y $b\ge1$ se toma de `Loop.circuit`. No se supone una separación uniforme entre los rojos.

## 3. Eliminar el doble cobro de los mismos niveles

En un intervalo tranquilo $X\to Y$ con huecos, cada paso neutro ascendente elimina el intervalo de niveles $[S_{\rm antes},S_{\rm después})$. Sean $U_+$ la **unión** de todos ellos y $U_-$ la unión análoga para los descensos, ordenando los extremos de menor a mayor. Para $a\ge-21/4$ ponemos
$$
 F_\pm(a)=a-\left|U_\pm\cap[-21/4,a)\right|,
$$
donde las barras indican longitud. Prolongamos por la identidad por debajo de $-21/4$. Entonces
$$
 \boxed{\qquad J\ge F_-(S(X))+F_+(S(Y)).\qquad}\tag{4}
$$
La función $F_+$ es monótona, de Lipschitz uno y no supera la identidad. En un paso neutro no aumenta, tanto en un ascenso cuyos niveles se han eliminado como en un descenso. En un paso de $m>0$ aumenta como mucho $m$. Para $F_-$ lo mismo vale en sentido inverso. Se repite el argumento de (3) con esas dos funciones, sin volver a descontar nada. La longitud eliminada es como máximo la suma de variaciones en (3), incluso si hay muchos ascensos y descensos repetidos.

**Óptimo dentro de esta clase.** Cualquier función monótona de Lipschitz uno, dominada por la identidad y que no crezca en los pasos neutros en el sentido indicado, tiene que ser constante en cada intervalo eliminado. Arranca como mucho en $-21/4$ y crece a velocidad a lo sumo uno en el complemento. De ahí que esté por debajo de $F_\pm$. En Lean, `picked` cuenta los niveles enteros de escala $1/42700$ que quedan, y `optimal` y `best` prueban la maximalidad en esa escala. Los extremos son múltiplos de la unidad de la escala, así que se obtiene exactamente la longitud anterior. El argumento sobre funciones reales es el de este párrafo. La optimalidad se limita a estas contracciones de $S$ y a la exigencia de cubrir individualmente cada paso neutro del intervalo.

## 4. Subdivisión en orden físico

La cota de (4) pierde el orden en que se atravesaron los niveles. Conviene poder interrumpir el cálculo en cualquier marca.

Para una marca $X$ sea $c_X=0$ en la banda y $4$ fuera de ella. En todo intervalo tranquilo entre marcas, incluso vacío,
$$
 \boxed{J(X,Y)\ge-c_X-c_Y.}\tag{5}
$$
Si no hay huecos es inmediato. Si los hay, agrupamos los huecos y sus cadenas tranquilas intermedias como antes. Se tiene $h(T)>-9/2$ en toda marca, pues $2(A-B)<d=9K$ y el máximo del numerador es no negativo. La cadena inicial junto con su reserva aporta más de $-9/2$, y al menos cero cuando $X$ está en la banda. Lo mismo vale al final con $Y$. De la suma y el redondeo entero resultan exactamente $-8,-4,0$ como cotas inferiores. Así se mejora el límite de ocho por hueco a ocho por intervalo completo.

En un enlace se pueden seleccionar cualesquiera pasos marcados con $m>8$. Si son $k>0$ se conservan sus saldos y se aplica (5) a los $k+1$ intervalos restantes. Los extremos originales están en la banda y cada uno de los $2k$ extremos nuevos cuesta como máximo cuatro. El caso $k=0$ sale directamente de (5). Por tanto, para cada enlace,
$$ J\ge \sum_{\text{pasos marcados del enlace}}[m-8]_+. \tag{6} $$
En particular en todo ciclo deficitario, la suma de esos términos sobre todos los enlaces sería como máximo $L-3$. La selección en orden se formaliza por `Picks` y `selected`. La selección de todos los pasos de $m>8$ es válida porque dos pasos marcados distintos no se solapan en su interior.

Más generalmente se permite una partición del enlace en intervalos consecutivos con extremos marcados. Cada pieza puede aplicar (5), conservar el saldo de un paso individual o aplicar (4) si contiene un hueco. Se puede redondear al alza con el residuo de $J$ módulo tres, determinado por el cambio de $A-B$. Este redondeo se usa en (4) y al final del enlace. Se elige el mayor entre lo ganado por la partición y los pagos ya disponibles por XI, (3) y (4) en el enlace completo. Jamás se suman dos cotas alternativas de la misma pieza.

Si $s$ es la suma de esos pagos menos $L$, se tiene $s\le3E$ y $s\equiv0\bmod3$. La prueba de `E612.Pass.transport` parte de los contactos. Si $E<0$ existe un recorrido con (1) en el que **toda elección** de particiones tiene $s\le-3$. El vínculo entre las selecciones, los pagos locales y el cierre se prueba en `PortZoom.lean`. Falta excluir un recorrido que satisfaga estas exigencias.

## 5. Tres controles de alcance

Los siguientes ejemplos se explican por series de pasos, sin generar la lista completa de capas. Muestran la diferencia entre tres condiciones suficientes. Todos son admisibles y tienen $E>0$.

Tomamos $r=10^6$ y comenzamos con la letra $H=740000$ y el estado $(x,B)=((d+1-H)/2,H)$. Cada instrucción $(p,q,w)$ escribe $x,y=d+p-x-B,z=B+q-p$ y cambia el estado a $(x+w-q,z)$. Las dos primeras listas de 23 series y sus recuentos están en `controls21.py`, como `lo,loN` y `big,hiN`. Ambas terminan en un estado de coordenadas iguales. Se añade el camino reflejado, en orden inverso e intercambiando $p,w$. El estado queda en $(H,(d+1-H)/2)$, cerrándose con la letra inicial de exceso 1. Para el tercer ejemplo se sustituye el primer paso de la segunda lista, antes de reflejar, por las siguientes cinco series

```text
   1    2730014  2730014       18
40000         12       14        1
   1      260018    80018       18
40000         12       14        1
   1          18    20015  3870000
```

La comprobación de los contactos usa $\lceil x/p\rceil+\lceil y/q\rceil\le 2r$ y las otras parejas. Dentro de una serie basta $q(x+p-1)+py\le2rpq$ y su reflejo, y la misma desigualdad con los dos laterales consecutivos. Los dos miembros son afines en el índice de repetición, de modo que se comprueban sus extremos. En las uniones se calculan los techos exactos. Igual se procede con la positividad, las marcas y el límite superior $2d$. La primera marca es la de índice 3 y las demás continúan de tres en tres hasta $n-4$. En el hueco de longitud siete, los otros dos candidatos tienen $2x+H=d+1$. Todos los rojos son consecutivos en un único tramo central. El enlace con hueco contiene dos brazos reflejados. En cada serie neutra de ida $p\ge w$ y $2\alpha\ge\beta$, con la primera coordenada mayor o igual que la segunda. Por ello $S$ no decrece y solo se necesitan las alturas inicial y final de cada serie para obtener la unión de niveles.

| Capas | $E$ real | $L$ | Pago XI menos $L$ | Pago por niveles con XI menos $L$ |
|---:|---:|---:|---:|---:|
| 4 758 505 | 159 232 | 67 090 | 75 765 | 425 625 |
| 5 013 229 | 38 422 | 652 442 | −79 143 | 83 709 |
| 5 493 241 | 6 498 456 | 652 442 | −79 143 | −42 006 |

En el primer ejemplo falla el criterio suficiente de XIX, pues $\Sigma^+-((3N/5+11)b-3)=-1389300452647/106060500$. En el segundo ejemplo los niveles bastan donde XI era insuficiente. En el tercero cambian las travesías de niveles interiores mientras los rojos y sus extremos permanecen iguales. En estos tres controles los intervalos eliminados no se superponen en cada sentido y (3) da el mismo resultado que (4). En el tercero, al seleccionar únicamente los seis pasos grandes de las dos inserciones, (6) da **18 727 614 después de restar $L$**, antes del redondeo final. Esto descarta usar (4) sobre el enlace entero como única estimación universal. En particular, su saldo escalar es estrictamente positivo.

## 6. Alcance formal y reproducción

La prueba general compila con Lean 4.37.1 y `Std`. Incluye las 92 dependencias de XIX y once módulos nuevos. Las 49 consultas de axiomas nuevas solo informan de `propext`, `Classical.choice` y `Quot.sound`. Las pruebas en Lean se aplican a periodos arbitrarios. La interpretación de las tres construcciones por series se argumenta en esta nota y se comprueba con aritmética entera y racional de Python. La búsqueda exploratoria de los patrones se hizo aparte. No se utiliza ningún ejemplo en la demostración general.

Desde la extracción del paquete con Lean 4.37.1 y Python 3

```sh
sha256sum -c SHA256SUMS
sh reproduce21.sh
```

La cuestión pendiente es si los pasos de coste pequeño pueden acumular demasiada pérdida neta al encadenarse con los huecos. La selección (6) conserva todo lo que excede de ocho en un paso. El régimen difícil incluye muchos pasos de coste uno y neutros que atraviesan niveles diferentes. Para avanzar haría falta vincular el orden de esas travesías a las restricciones de las parejas y de los contactos, o una desigualdad que controle directamente su suma junto con las pérdidas rojas. Esta nota no demuestra la clasificación analítica general ni extiende (1) a otros multiplicadores.
