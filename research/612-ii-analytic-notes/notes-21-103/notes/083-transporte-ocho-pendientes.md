# Erdős 612(ii) · Transporte de una deuda con ocho pendientes

**Ivaj · Nota LXXXIII.** Asistencia de IA en investigación, exploración, formalización y redacción. Se usan las reducciones de LXIV, LXVII, LXXI, LXXIV y la reserva de LXXVIII. Los lemas nuevos se demuestran en Lean sin tablas de rangos ni comparaciones externas.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 83`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 83 --export nota-83` y entre en `nota-83`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Enunciado

Fijemos $t=9$ y $r\ge16$. En el semiplano superior un camino que va de $(A,B)$ a $(C,D)$ tiene saldo $M$ igual a la suma de $m=p+q+w-27$. Si **todos** los saldos parciales son no positivos, entonces
$$
 \boxed{2(A-C)-17(D-B)\le17M.} \tag{1}
$$
La constante $17/2$ es óptima para $M=0$. El máximo de pérdidas intermedias y el número de retornos pueden ser arbitrariamente grandes.

Si además $2A\le15r$, hay una versión no lineal. Escribamos $W(x,L)=x+G_r(L)$, donde
$$
 G_r(L)=\min_{0\le i\le7}\{\rho_iL+c_i r\}.
$$
Los números de la última columna son las abscisas $L/r$ en que empieza cada tramo para $L\ge0$.

| $i$ | $\rho_i$ | $c_i$ | $l_i$ |
|---|---|---|---|
|0|$17/2$|$0$|$0$|
|1|$13/2$|$1$|$1/2$|
|2|$5$|$2$|$2/3$|
|3|$17/4$|$41/16$|$3/4$|
|4|$4$|$45/16$|$1$|
|5|$11/4$|$75/16$|$3/2$|
|6|$2$|$103/16$|$7/3$|
|7|$3/2$|$135/16$|$4$|

Se tiene
$$
 \boxed{ W(C,D)-W(A,B)\ge-\tfrac72 M.} \tag{2}
$$
En una etapa de pérdida neta $k>0$, cuya primera ventana pierde $v$, se cumple una comparación adicional, con $\tau=k/v$,
$$
 \boxed{C\le A-\alpha\tau,\qquad D\ge B+\beta\tau,\qquad
 W(C,D)\ge W(A-\alpha\tau,B+\beta\tau).} \tag{3}
$$
Así se carga la parte $\tau$ de la primera ventana. Todo el resto se sustituye por un desplazamiento que respeta el orden de las coordenadas y no disminuye $W$. Esto vale incluso si las devoluciones contienen pérdidas nuevas. El caso $k=0$ usa directamente (2).

## 2. Modelo y procedencia

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$ ponemos
$$
 \alpha=x-R=q-w,\quad\beta=z-L=q-p,\quad m=p+q+w-27,\quad
 x+y+z=27r-9+q.
$$
Para los pasos de la llegada se imponen los contactos de las ventanas de LXVII y las dos marcas, $(x,L)$ y $(R,z)$. El inicio es $(A,B)$ con $A\ge B$. Todo saldo parcial a partir de él, incluido el inicial cero, es a lo sumo el saldo final $H$. En `Lake.Below` el coste del camino y la cota de los saldos parciales son ambos $H$, y $N$ denota allí la suma de las partes negativas con signo cambiado. La ventana negativa disponible en el extremo no se incluye en la llegada.

Ponemos $E=2q-27$, $s=\alpha+\beta$, $D=x-L$, $v=-m$. Las parejas de una ventana dan
$$
 (q-p)x\le p(Er+9-p+L),\qquad (q-w)z\le w(Er+9-q+x).
$$
Para $m\le0$ se tiene $q\ge14$, $\alpha,\beta\ge2$ y $x\le p(r-1)$ por el contacto entero. Para $m<0$ se añaden
$$
 14\le q\le24,\qquad e=q-p-w=E+v,\quad F=Er+9-q,\qquad
 ex\le pF,\quad ez\le wF,\quad 2x\le15r. \tag{2}
$$
Toda ventana superior satisface $\alpha+m=p+2q-27\ge2$.

Una etapa toma una ventana de saldo $-v\le0$ y un camino de devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. La etapa completa tiene sus saldos parciales a lo sumo cero. La primera coordenada disminuye y la segunda aumenta. Si $k>0$, la caída de $D$ es al menos $ks/v$ por LXXI. Un descenso es una concatenación de etapas. En el cruce $R\le z$ el cargo doble es $2vD/(D+z-R)$ si $v>0$ y $v$ en otro caso. En el primer caso el denominador es $s$. Ambos lados del cruce pagan en total exactamente $2v$ en unidades dobles. Decir que un presupuesto financia el descenso significa que, para cualquier descenso de pérdida $K$ y cualquier cruce al final, el cargo doble es a lo sumo $b-2K$.


En un camino del semiplano superior se exige $x\ge L$ y $R\ge z$ en cada paso. Los dos contactos laterales de una ventana solo tienen en cuenta al vecino central. El contacto central se impone con sus dos vecinos. Al pasar de una palabra a las ventanas se olvidan en general condiciones exteriores. Por ello una construcción en las ventanas por sí sola no prueba un fallo de la cota de diámetro.

## 3. La tasa depende del corte

En lo que sigue $h\ge0$ mide la deuda previa. Al dar un paso con $m\le h$ queda $h-m\ge0$. Se trabajará con $2(x+h)\le15r$, invariante porque $R-m=x-(\alpha+m)\le x-2$. Para cada $i$ construiremos una tasa $\lambda_i$ tal que
$$
 \alpha-\rho_i\beta\le\lambda_i(x,L)m \quad\text{si } z\ge l_i r. \tag{4}
$$
El umbral se evalúa a la **salida**. La tasa se evalúa a la **entrada**.

En la primera pendiente sean
$$
 U=\max(16(3x-10r),6(2x-5L-5(r-1))),\qquad V=3x-11L-11(r-2).
$$
Con corchetes de Iverson escribimos
$$
 12\lambda_0=102+9[x>r]+7[5x>8r]+8[4x>9r]
   +24[U>0]+24[V>0]+96[2x>11r].
$$
Para las otras siete pendientes se dan el valor inicial y los incrementos de $\lambda_i$ que se suman cuando $x/r$ supera estrictamente el punto indicado.

| $i$ | inicial | pares (punto, incremento) |
|---|---|---|
|1|$17/2$|$(3,2),(10/3,2),(11/2,6)$|
|2|$6$|$(3,2),(5,3)$|
|3|$5$|$(5,6)$|
|4|$5$|$(5,5/2),(13/2,7/2)$|
|5|$7/2$|$(5,3/2),(6,9/4)$|
|6|$7/2$|$(5,3/2)$|
|7|$7/2$|ninguno|

**Justificación de (4).** Se incluyen las reglas de eliminación para que se puedan comprobar las cotas sin buscar ventanas ni resolver un problema de optimización. Para $m\le0$ valen $q\ge14$, $e=q-p-w>0$. Si $z\ge l_i r$, la cota $ez\le w(Er+9-q)$ da $l_i e<wE$. Si $m<0$ y $x>ar$, entonces $ae<pE$. Cuando $w\le q$ y $2x\le15r$, se tiene $q\ge10$. La segunda pareja para $z\ge l_i r$, $x\le br$ da
$$
 l_i(q-w)<w(b+2q-27).
$$
Cuando además $q\le13$, la primera pareja y la cota sobre $x$ dan $p(27-2q)< b(p+w-q)$. Para $w>q$ se aplica la cota de `Lake.cliff`, $(27-2q)r+p-9<2x$, en el semiplano superior. Las restricciones se sustituyen en (4) en cada intervalo de la tasa. Los módulos `LagoonLift1` a `LagoonLift7` dan las eliminaciones enteras completas, separando valores pequeños de $q$ y, cuando hace falta, de $w$. Al fijar $q$ las desigualdades anteriores son lineales en $p,w$. No se fija el rango $r$.

La primera tasa necesita además las oblicuas $U,V$. En particular, para $q=14,w=1$ se tiene $V\le0$ si $p=11$ y $U\le0$ si $p=10$, por la primera pareja y las cotas de $x$. Por el otro lado, con $q=13,w=1$ se tiene $V>0$ si $p=15$ y $U>0$ si $p=18$, por la segunda pareja. Estas comparaciones separan los costes de perder y de devolver en puntos cercanos. Las implicaciones exactas son `Lagoon.expensive`, `narrow`, `other` y `price`.

## 4. Transporte entre cortes

Para $h\ge0$ sea $T(u,h)=[u+48h]_+-[u]_+$. Definimos los descuentos $P_i$. Para el primero se toma
$$
 P_0=48\cdot102h+\sum aT(u,h),
$$
con los seis pares $(a,u)$
$$
 (9,48(x-r)),\ (7,48(x-\lfloor8r/5\rfloor)),\
 (8,48(x-\lfloor9r/4\rfloor)),\ (24,U),\ (24,3V),\
 (96,48(x-\lfloor11r/2\rfloor)).
$$
Para $i\ge1$ sea
$$
 P_i=576\int_x^{x+h}\lambda_i(t,L)\,dt .
$$
Esta expresión representa una suma finita de partes positivas. Para cada incremento $\delta$ en $a$ se añade $12\delta T(48(x-ar),h)$ a $576h$ veces el valor inicial de la tasa.

Cada argumento $u$ cambia a $u'\le u+48m$ en un paso. Para las expresiones horizontales basta $R\le x+m$ y para $U,3V$ se comprueba por las dos parejas en `Lagoon.bands`. Para todo $m\le m'\le h$,
$$
 T(u',h-m')\le T(u,h)-48m'[u>0].
$$
En efecto, si $u\le0$ basta acotar el primer término positivo. Si $u>0$ basta usar $T(u',h-m')\le48(h-m')$. Así
$$
 P_i(R,z,h-m')\le P_i(x,L,h)-576\lambda_i(x,L)m'. \tag{5}
$$
En particular, con $m'=m$, el valor
$$
 F_i(x,L,h)=576(x+\rho_iL+c_i r)-P_i(x,L,h)
$$
no disminuye cuando se cumple el umbral de (4).

El hecho clave es $P_0\ge P_1\ge\cdots\ge P_7=2016h$. Para comparar los dos primeros, los incrementos $9+7+8$ alcanzan 24 antes del nivel $3r$, $U\ge48x-160r$ y $96$ en el último término basta para el incremento 72 de $P_1$. Se usa que $0\le T(u,h)\le48h$ y que $T$ crece con $u$. Las restantes comparaciones se demuestran en `Lagoon.ordered` con estas mismas desigualdades. Por tanto, si $F_i$ mejora estrictamente el mínimo anterior en el destino, su recta sin descuento también es menor que la anterior allí. Luego $z\ge l_i r$. En caso de empate se puede elegir la recta anterior. Esto demuestra que $\min_i F_i$ no disminuye en **ningún** paso admisible del camino.

Al principio $h=0$ y al final $h=-M$. El mínimo final es a lo sumo $576W(C,D)+2016M$. Se obtiene (2). Repitiendo con $F_0$ solo, usando $P_0\ge4896h$, se obtiene (1) si $2A\le15r$. Para el caso general, hasta el primer paso negativo solo puede haber pasos de coste cero, pues el saldo parcial nunca supera cero. Estos cumplen $\alpha\le(17/2)\beta$ por $q\ge14$, $p+w=27-q$ y $p,w\ge1$. El primer paso negativo ya garantiza $2x\le15r$. Esto completa (1).

Para (3) se toma $h=0$, $m=-v$, $m'=k-v$ en (5). En el destino el descuento es a lo sumo $576\lambda_i(v-k)$. El avance de la recta desde la fracción $\tau$ hasta el final de la primera ventana es al menos esa cantidad en escala 576, por (4). Se aplica otra vez el argumento del mínimo y se continúa con la devolución cuya deuda inicial es $v-k$ y cuya deuda final es cero. Las dos desigualdades de coordenadas son `Lake.ratio`. En Lean, `Lagoon.charged` usa la homogeneidad $vG_r(B+k\beta/v)=G_{vr}(vB+k\beta)$ para eliminar divisiones. El mismo argumento con la primera recta da
$$
 (17\beta-2\alpha)k\le(17(D-B)-2(A-C))v .
$$

## 5. Igualdad y límites del resultado

Para $n\ge1$ sea $r=1000n$. Desde $(4500n,250n)$ se repite $n$ veces
$$
 (11,14,1)^3(16,13,1).
$$
Los saldos dentro de cada bloque son $-1,-2,-3,0$. Cada bloque avanza $(-51,6)$, por lo que el extremo es $(4449n,256n)$ y se alcanza la igualdad en (1). Todo el camino queda en el primer tramo de $G_r$. `Lagoon.down` y `up` verifican los contactos enteros y la desigualdad $x\le(2r-L)p$ para el empalme con exceso anterior uno. `Lagoon.sharp` demuestra la existencia de todos los caminos. La igualdad se refiere a este problema de transporte entre extremos. No se afirma que el camino cierre una palabra cíclica.

En la relajación de rango 30 de LXXIV, el salto inicial desde $(180,35)$ en las coordenadas originales exigiría $48\le G_{30}(35+24/5)-G_{30}(35)=96/5$. Queda excluido, como ya ocurría por la segunda desigualdad de LXXIV.

Para la llegada de LXXVIII con $r=1000n$, $n\ge2$, al punto $(7005n,610n)$ se tiene
$$
 W/r=1197/100,\qquad (x-L)/r=1279/200,\qquad 808n-9\le b\le808n-2.
$$
Esta última familia exige aprovechar los dos extremos en el pago de todos los pasos que dejan pérdidas.

## 6. Enlace con el ciclo y condición pendiente

En `Lagoon.allowed` se guardan (1), (2), la caída horizontal al menos $k+2$ y el aumento vertical al menos $k+1$. Para $k>0$ se guarda además una primera ventana entera con $v\ge k$ y (3). `Sweep` concatena estos desplazamientos con sus pérdidas netas. `Lagoon.reduce` convierte todo descenso desde $2A\le15r$ en tal concatenación.

La condición `Lagoon.arrivals` pide que para toda llegada de saldo máximo $H$ desde una marca $(A,B)$ al punto $(X,Y)$ con una ventana negativa disponible, y toda concatenación desde ese punto con pérdida neta $K$, se pague el cargo doble del cruce final con
$$
 2H-j(A,B)-2K .
$$
Aquí $j$ es el precio entero de LXXVIII. `Lagoon.criterion` demuestra para $r\ge26$ que esta condición implica $\sum_i a_i\ge9rN$ para todas las palabras válidas. Este último paso reutiliza `Sea.assembly`. La condición sigue pendiente. Los rangos 16 a 25 requieren además el tratamiento de los bordes de la reducción. No se ha deducido la clasificación analítica.

## 7. Reproducción

En una carpeta limpia con Lean 4.37.1 y Python 3 en el PATH ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce90.sh
~~~

El guion recompila 274 módulos, 21 de ellos nuevos, y compara 103 consultas de axiomas. De ellas 101 dan solo `propext`, `Classical.choice` y `Quot.sound` y dos solo `propext`. Las dependencias incluyen las versiones de `BeamSlack` y `SeaWitness` de LXXVIII. Hay un aviso de argumento de simplificación redundante en `LagoonSheets.lean` al usar `area` en la prueba de `safe7`. Los ejemplos de `controls90.py` se ejecutan con enteros y racionales y no intervienen en los teoremas. Las notas históricas se conservan con sus hipótesis originales.
