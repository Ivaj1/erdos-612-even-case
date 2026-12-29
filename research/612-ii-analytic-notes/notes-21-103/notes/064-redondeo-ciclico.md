# Erdős 612(ii) · Redondeo de las reservas en el ciclo

**Ivaj · Nota LXIV.** Investigación, programación, formalización y redacción con asistencia de IA. Los resultados nuevos de esta nota se han formalizado en Lean 4.37.1. Las notas LXI y LXII aportan la reserva y los primeros criterios de pago.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 64`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 64 --export nota-64` y entre en `nota-64`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $r\ge16$ entero, $t=9$, $d=27r-9$ y $a_i,u_i$ enteros positivos con periodo común $n\ge1$. Escribamos
$$
u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad k_i=\lceil a_i/u_i\rceil\le 2r,\qquad
a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se cuentan las dos posiciones vecinas aun si coinciden módulo el periodo. La parte local solo usa $a_i/u_i+a_{i+1}/u_{i+1}\le2r$, que se deduce del contacto en la posición de menor exceso.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Un corte $X_i=(a_{i+1},a_i)=(A,B)$ está marcado si
$$
A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d.
$$
Escribimos $X^*=(B,A)$ y $D(X)=A-B$. Las marcas distan al menos tres índices. Una excursión abierta maximal tiene marcas en $i,i+3,\dots,i+3k$ y carece de ellas en $i-3$ e $i+3k+3$. Se admite $k=0$. Sean $U=X_i$, $V=X_{i+3k}^*$ y
$$
 m_j=u_{i+3j+1}+u_{i+3j+2}+u_{i+3j+3}-27,\quad
 M=\sum_{j=0}^{k-1}m_j,\qquad L_-=\sum_{j=0}^{k-1}[-m_j]_+ .
$$
Un hueco va de una marca a la siguiente, a distancia $g\ge4$, sin marcas intermedias. La orientación para sus dos extremos es $V=X_s^*$ al principio y $U'=X_{s+g}$ al final.

Sea $\mathcal R$ la función explícita (2) de LXI, que se reproduce en el paquete. Definimos
$$
 b(X)=\frac{D(X)-3\mathcal R(X)}{3r-1},\qquad
 j(X)=\lfloor b(X)\rfloor-\lfloor-b(X)\rfloor .
$$
Por tanto $j/2$ conserva los enteros y envía cada intervalo abierto entre enteros consecutivos a su punto medio. Los valores negativos están permitidos.

**Teorema.** Se verifican las siguientes tres afirmaciones.

1. En un corte marcado $j(X)\le7$. En todo hueco, por largo que sea,
$$
 G=\sum_{\ell=1}^{g}(u_{s+\ell}-9)\ \ge\
 \left\lceil-\frac{j(V)+j(U')}{2}\right\rceil \ \ge -7 .\tag{1}
$$
El último límite es óptimo para cada $r\ge16$, incluso con contactos enteros.
2. Si en cada excursión abierta maximal de $k<n$ pasos se tiene
$$
 \boxed{2M\ge j(U)+j(V),}\tag{2}
$$
entonces $\sum_{i=0}^{n-1} a_i\ge9rn$. Esta condición se cumple automáticamente para $M\ge7$ y también en todos los casos cubiertos por el criterio de LXII. Aquí (2) se usa junto a (1). El cargo inicial de una excursión aislada de LXI puede ser diferente del nuevo cargo.
3. Toda palabra deficitaria tendría una misma excursión abierta maximal, $k<n$, con
$$
 \boxed{2M<j(U)+j(V),\qquad M\le6,\qquad
     b(U),b(V)\ge M-3,\qquad 25L_->2\max(0,\min(r-4,3r-78)).}\tag{3}
$$
Además se conservan **todas** las restricciones de LXII. En particular cuando $M=6$ ambos $b$ son al menos tres y alguno es estrictamente mayor que tres. En este caso, para cada extremo $(A,B)$,
$$
 D(A,B)\ge9r-3+3\mathcal R(A,B),\qquad
 d-2A-B+3[B-2r+6]_+\le 3r+15 .
$$

Queda abierta la exclusión de (3) para cualquier mezcla de pasos o su compensación mediante un argumento que use más información. La implicación (2) es suficiente. El incumplimiento de (2) en un tramo por sí solo no probaría que su periodo fuera deficitario.

## 2. Por qué se pueden redondear los dos extremos a la vez

Para $x\in\mathbb Q$ pongamos $J(x)=\lfloor x\rfloor-\lfloor-x\rfloor$. Para un entero $c$,
$$
 x+y\le c\quad\Longrightarrow\quad J(x)+J(y)\le2c.\tag{4}
$$
En efecto, $\lfloor x\rfloor\le c+\lfloor-y\rfloor$ y análogamente al intercambiar $x,y$. La implicación de sentido inverso para ambas desigualdades, es decir, con $\ge$ en los dos lugares, sigue de la imparidad de $J$. También $x<c$ implica $J(x)\le2c-1$.

Por LXI $\mathcal R(A,B)\ge[r-3-B/2]_+$. Con $K_+=d-2A-B+3[B-2r+6]_+$ esto da
$$
 2(3r-1)b(A,B)\le21r+9-K_+ .
$$
En una marca $K_+\ge0$, y $21r+9<8(3r-1)$ para $r\ge16$. Así $b<4$ y $j\le7$. La pérdida admisible en una frontera se convierte en una cantidad semientera, sin exigir que los dos extremos tengan la misma reserva. Se aplica (4) después de identificar los saldos enteros.

## 3. Pago de los huecos

Para $F(s,g)=\sum_{\ell=1}^g (u_{s+\ell}-9)$ la identidad telescópica de las anchuras da
$$
 (3r-1)F(s,g)+D(X_{s+g})-D(X_s)
  =3\sum_{\ell=1}^{g}(ru_{s+\ell}-a_{s+\ell}).\tag{5}
$$
Sea $\rho=2(1+1/r)/r$. En la notación de LXI la energía de una letra es $\rho(ru_i-a_i)$. Se descompone en las dos mitades $T(a_i,u_i;a_{i\pm1})$. La suma de las dos mitades orientadas a una misma arista da su energía $E$. En todo corte sin marca esa energía es no negativa, pues $2(a_i+a_{i+1})\ge d$ y vale la desigualdad de pareja.

En un hueco la suma del lado derecho de (5), una vez dividida entre tres, es al menos $\mathcal R(V)+\mathcal R(U')$. Para $g=4$ se emplea directamente la desigualdad de conflicto `Beam.across` de LXI, que cuenta una sola vez la arista compartida. Para $g\ge5$, al multiplicar la suma por $\rho$ quedan la mitad inicial, las $g-1$ aristas interiores y la mitad final. Se asignan al primer extremo su mitad y las dos primeras aristas, al segundo su mitad y las dos últimas aristas. Estos conjuntos son disjuntos incluso en $g=5$. Cada extremo recibe al menos $\rho\mathcal R$ por `Beam.guarantee`. Las $g-5$ aristas sobrantes tienen energía no negativa.

En (5) el incremento de la diferencia es $D(V)+D(U')$. Resulta
$$
 -G\le b(V)+b(U').
$$
La versión de (4) para $\ge$ da (1). En particular no se pierde una unidad cuando ambos valores de $b$ están entre $7/2$ y $4$.

## 4. Excursiones y cierre

El coste de LXII es $C=\sum_j(rm_j+9-u_{i+3j+2})$. Ahora (5) da
$$
 (3r-1)M-D(U)-D(V)=3C.
$$
Así $\mathcal R(U)+C+\mathcal R(V)\ge0$ equivale a $b(U)+b(V)\le M$ e implica (2) por (4). Ninguna comparación previamente válida para una excursión se pierde con el redondeo.

Cuando hay un inicio de excursión maximal, cortamos allí el periodo. La primera excursión y el hueco que la sigue terminan en el siguiente inicio. La suma de (1) y (2) da
$$
 2(M+G)\ge j(U)-j(U').
$$
Se repite hasta llegar al corte inicial desplazado un periodo. Los términos $j$ se cancelan y $\sum(u_i-9)=3\sum(a_i-9r)$. El argumento es válido con un número cualquiera de excursiones y para cualquier residuo de sus longitudes físicas. En `Reef.splitArc` se obtiene la partición por inducción, y `Reef.route` la suma entre dos inicios. En caso de déficit la existencia de al menos un inicio ya viene de `Hill.witness`, que incluye el caso de órbitas enteramente marcadas. Esto justifica el uso de la partición sin suponer que existan huecos a priori.

Si falla (2), entonces $2M<j(U)+j(V)\le14$. Como los sumandos y $M$ son enteros, $M\le6$ y tanto $j(U)$ como $j(V)$ valen al menos $2M-6$. Por (4) y su versión estricta se tiene $b(U),b(V)\ge M-3$. En general,
$$
 K_+(U),K_+(V)\le21r+9-2(3r-1)(M-3).
$$
Al fallar el criterio de LXI se recuperan las demás condiciones de LXII en esa misma excursión, entre ellas
$$
 K_+(U)+K_+(V)+2(3r-1)(M-7)\le29,\qquad
 31(3r-1)k<(15r+4)(D(U)+D(V))\le(15r+4)(27r-12).
$$
Estos enlaces y (3) se verifican en `Reef.tight`, `Reef.barrier`, `Reef.refineRisk` y `Reef.witness`.

## 5. La cota de los huecos es exacta

Consideremos la palabra cíclica de ocho anchuras
$$
 (13r-4,\ r-5,\ 13r+1,\ 13r+9,\ r-6,\ 13r-11,\ d,\ d).
$$
Sus excesos son
$$
 (14r-9,\ 1,\ 14,\ 13,\ 1,\ 14r-17,\ 40r-20,\ 40r-13).
$$
Las cotas superiores siguientes para los techos se comprueban por multiplicación,
$$
 (1,\ r-5,\ r-1,\ r+1,\ r-6,\ 1,\ 1,\ 1).
$$
Toda suma de dos cotas adyacentes vale a lo sumo $2r$. En consecuencia cada sumando de contacto con un vecino es cero. Entre los cortes 0 y 4 hay un hueco de saldo $1+14+13+1-36=-7$. El superávit de anchura del periodo es $36r-34>0$. `Reef.sharp` demuestra esta familia para todo el intervalo, con los contactos completos. El ejemplo limita cualquier estimación que solo considere el signo del hueco.

## 6. Reproducción y alcance

Se incluyen ocho módulos nuevos y 87 dependencias. El control limpio consulta los axiomas de 40 teoremas nuevos. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. El guion auxiliar comprueba las identidades de la familia de ocho capas en varios rangos y mantiene los controles anteriores, incluido el contraejemplo para $r=500,t=10$. Las pruebas de Lean son independientes de Python.

En la carpeta extraída, con Lean 4.37.1 y Python 3 con aserciones activas, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce71.sh
```

El nuevo criterio controla el transporte en el periodo entero con el saldo entero de cada hueco y baja de siete a seis el saldo máximo de una excursión testigo. Falta demostrar que no hay déficit al permitir los casos restantes de (3). La clasificación computacional publicada tiene otra demostración. Esta nota no cierra la demostración analítica de nueve, los otros rangos pendientes ni la clasificación completa.
