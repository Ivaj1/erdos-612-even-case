# Erdős 612(ii) · Dos flancos y un centro para $t\ge142$

**Ivaj · Nota XLV.** Investigación y redacción asistidas por IA. Se utilizan la equivalencia escalar previa de Ivaj y las construcciones de XVII y XXVIII. La clasificación computacional v30 ya da el signo de estos parámetros. El propósito aquí es obtenerlo por una construcción directa, sin mirar la clasificación ni ejemplos por rango.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 45`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 45 --export nota-45` y entre en `nota-45`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para todos los enteros
$$
 \boxed{r\ge87,\quad t\ge142}
$$
existe una palabra cíclica deficitaria con los contactos completos. La fórmula usa una letra de cierre, dos tramos exteriores y un tramo central con a lo sumo dos incrementos consecutivos. La longitud de la palabra es
$$
 N=1+3(2r-1-n),\qquad n=\max\{1,\lfloor(r+1)/8\rfloor\}.
$$
El teorema `E612.Large.Broad.negative` verifica en Lean la existencia de un periodo, sus contactos y la desigualdad estricta. La longitud explícita se lee directamente de la fórmula y no es un requisito de la conclusión en Lean. Se mejora el umbral de 216 a 142 en estos rangos al reducir el exceso lateral y afinar la cota inferior de los incrementos. No se afirma que sea óptimo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Se escribe $d=t(3r-1)$. Las condiciones escalares para los índices de un ciclo son
$$
 1\le a_i\le 2d,\quad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 k_i=\lceil a_i/u_i\rceil\le2r,
$$
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
El saldo de los excesos es $B=\sum_i(u_i-t)=3(\sum_i a_i-rtN)$. Buscamos $B<0$.

## 2. Fórmula

Se toman
$$
 P=\left\lceil\frac d{2r-1}\right\rceil,\quad e=(2r-1)P-d,\quad
 H=1+\big((2r-2n-e-3)\bmod2\big),\quad C=\frac{2r-2n-e-3H}{2},\quad T=nP+C.
$$
El resto módulo dos es cero o uno. Así $H\in\{1,2\}$ y $C$ es entero. El parámetro lateral es
$$
 p=\lceil(P+9)/4\rceil
$$
Para dividir $T$ en $n$ partes, empezamos con $W=T$. Cuando faltan $m$ partes, elegimos $D=\lfloor W/m\rfloor$ y reemplazamos $W$ por $W-D$. El resultado consta de $n-(T\bmod n)$ copias de $\lfloor T/n\rfloor$ seguidas de $T\bmod n$ copias de $\lfloor T/n\rfloor+1$.

Partiendo del estado $(x,L)$, un paso $(f,q,w)$ escribe $x,y,z$ y entrega el estado siguiente, con
$$
 y=d+f-x-L,\qquad z=L+q-f,\qquad (R,z)=(x+w-q,z).
$$
Las tres letras tienen excesos $f,q,w$ por construcción, incluido el exceso en $z$ que usa la letra siguiente $R$.

Escribimos primero una letra $H$ de exceso uno. Con $a=r-n-1,\ b=r-n$, el primer estado es $(H+T+a(P-1),H)$. Se procede en el orden siguiente.

1. Se dan $a$ pasos $(P,P,1)$. El estado pasa a $(H+T,H)$.
2. Para cada parte $D$ se da un paso $(p,p+D,p)$. Las dos coordenadas conservan su suma. Al consumirse todas las partes se llega a $(H,H+T)$.
3. Se dan $b$ pasos $(1,P,P)$, que son el inverso reflejado del primer tramo con una copia adicional. Se llega a $(H,H+T+b(P-1))$.

El cierre es exacto por
$$
 3H+2T+(2r-1-2n)(P-1)=d+1 .
$$
Esta es la razón de usar $H=1$ o $2$ en función de la paridad. La cantidad de exceso que debe absorberse en el centro queda repartida en el entero $T$.

## 3. Contactos

Cuando dos recuentos contiguos suman a lo sumo $2r$, ninguno de los dos lados cobra contacto. En los exteriores se necesita también la holgura exacta de una pareja.

Se tiene
$$
 0\le e\le2r-2,\quad 2P>3t,\quad P\ge214,\quad
 11\le n,\quad 4n\le r,\quad r\le8n+6,\quad
 -n-2\le C\le r-n-2,\quad C\le8n.
$$
Además $rP\le d$. Por la definición de $n$ se tienen $8n-1\le r$ y
$$
 n(P-2)\le T\le n(P+13),\qquad H+T\le4np\le rP .
$$
Por la regla de división todos los $D$ están entre $P-2$ y $P+13$.

### Exterior

En un paso directo, $L=z=H$ y $x+y=d+P-H=2rP-e-H$. El mayor valor posible de $x$ al considerar ambos tramos en sentido directo es
$$ H+T+(r-n)(P-1)=rP-(e+H)/2 .$$
El menor es $H+T+(P-1)$. Se deduce $x,y\in[1,2d]$ y $x,y\le(2r-2)P$. Para la segunda cota de $y$ basta $e+H+x\ge2P$, que se sigue de $x\ge H+nP+C+P-1$ y la fórmula de $2C$. El recuento de $H$ es $H\le2$, de modo que no hay gasto en las aristas exteriores del par $x,y$. Dentro del par, para $k_x=\lceil x/P\rceil$ se cumple
$$
 [y-(2r-k_x)P]_+\le k_xP-x
$$
por $x+y\le2rP$. El lado de $y$ se trata igual. El argumento no requiere que la suma de los dos techos sea a lo sumo $2r$ en esta arista.

### Interior

Las letras laterales de cada paso tienen anchos como máximo $H+T$ y exceso $p$. Su recuento es como máximo $4n\le r$. La letra central es la misma en todos los pasos y vale $y=d+p-2H-T$. Se tiene $1\le y\le 2d$ y
$$
 y\le (2r-4n)(p+D).
$$
Para la última desigualdad basta $D\ge P-2$ y $y\le(2r-1-n)P+p+n+2$. Cuatro veces la diferencia entre el lado derecho propuesto y esta cota superior se minora, usando $4p\ge P+9$, por
$$
 (2r+3-16n)P+2r-8n-17>0.
$$
Por tanto el recuento de la letra central es a lo sumo $2r-4n$. Esto paga los dos contactos interiores de cada paso y todos los empalmes entre pasos, aunque los incrementos sean distintos.

## 4. Saldo

Los dos tramos exteriores tienen saldo $2P+1-3t$ por terna. Los incrementos centrales suman $T$. Al sustituir $C$ y $e$ queda
$$
\begin{aligned}
 B&=1-t+(2r-1-2n)(2P+1-3t)+(3p-3t)n+T,\\
 2B&=6r-6n+3e-3H-6n(P-p-t).
\end{aligned}
$$
Como $2P\ge3t+1$ y $4p\le P+12$, tenemos
$$
 8(P-p-t)\ge t-21\ge121.
$$
La cantidad $P-p-t$ es entera, luego vale al menos 16. Se concluye
$$
 2B\le12r-6n-9-96n\le63-6n<0 .
$$
No hay dependencia de una propiedad de monotonía en $t$.

## 5. Verificación

Se incluyen las cuatro dependencias de XXVIII `HalfCore`, `LargeScan`, `LargeCounter` y `LargePort`. Los cinco módulos nuevos adaptan su construcción en un espacio de nombres distinto. `BroadData` elige todos los parámetros y prueba el saldo. `BroadCap` y `BroadSide` justifican las conexiones exteriores y el cierre. `BroadCore` y `BroadCycle` demuestran las condiciones del interior, la división entera y la concatenación hasta obtener `Counter`.

Los 17 teoremas consultados dependen solo de `propext`, `Classical.choice` y `Quot.sound`. El control independiente `controls52.py` reconstruye palabras completas y recalcula sus contactos. Para $(87,142)$, por ejemplo, se obtiene un periodo de longitud 487 y saldo en anchuras $-50$. Desde una extracción limpia, con Python 3 y Lean 4.37.1, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce52.sh
```

Esta nota cubre una región infinita del signo negativo. Para los rangos inferiores se conserva el argumento previo de XXVIII y XXIX desde $t=216$. La clasificación completa por una prueba puramente analítica sigue pendiente.
