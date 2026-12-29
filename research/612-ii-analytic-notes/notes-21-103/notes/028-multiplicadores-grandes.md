# Erdős 612(ii) · Una familia explícita para los multiplicadores grandes

**Ivaj · Nota XXVIII.** Investigación y redacción asistidas por IA. Se utilizan la equivalencia escalar previa de Ivaj y la forma de concatenar listas de la nota XVII. La clasificación computacional v30 ya da el signo de estos parámetros. El propósito aquí es obtenerlo por una construcción directa, sin mirar la clasificación ni ejemplos por rango.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 28`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 28 --export nota-28` y entre en `nota-28`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para todos los enteros
$$
 \boxed{r\ge4,\quad t\ge216}
$$
existe una palabra cíclica deficitaria con los contactos completos. La fórmula usa una letra de cierre, dos tramos exteriores y un tramo central con a lo sumo dos incrementos consecutivos. La longitud de la palabra es
$$
 N=1+3(2r-1-n),\qquad n=\max\{1,\lfloor(r+1)/8\rfloor\}.
$$
El teorema `E612.Large.allLarge` verifica en Lean la existencia de un periodo, sus contactos y la desigualdad estricta. La longitud explícita se lee directamente de la fórmula y no es un requisito de la conclusión en Lean. El umbral 216 es suficiente para el argumento. No se afirma que sea óptimo.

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
 p=\begin{cases}
 \lceil(P+15)/4\rceil,&r\ge7,\\
 \lceil(d-2H-9T)/7\rceil,&r=6,\\
 \lceil(H+T)/3\rceil,&r=4,5 .
 \end{cases}
$$
Para dividir $T$ en $n$ partes, empezamos con $W=T$. Cuando faltan $m$ partes, elegimos $D=\lfloor W/m\rfloor$ y reemplazamos $W$ por $W-D$. El resultado consta de $n-(T\bmod n)$ copias de $\lfloor T/n\rfloor$ seguidas de $T\bmod n$ copias de $\lfloor T/n\rfloor+1$. En particular, para $4\le r\le6$ hay un solo incremento $D=T$.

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
 0\le e\le2r-2,\quad 2P>3t,\quad P\ge325,\quad
 1\le n,\quad 4n\le r,\quad r\le8n+6,\quad
 -n-2\le C\le r-n-2,\quad C\le13n.
$$
Además $rP\le d$. Para $r\ge7$ valen $8n-1\le r$ y
$$
 n(P-3)\le T\le n(P+13),\qquad H+T\le4np\le rP .
$$
Por la regla de división todos los $D$ están entre $P-3$ y $P+13$.

### Exterior

En un paso directo, $L=z=H$ y $x+y=d+P-H=2rP-e-H$. El mayor valor posible de $x$ al considerar ambos tramos en sentido directo es
$$ H+T+(r-n)(P-1)=rP-(e+H)/2 .$$
El menor es $H+T+(P-1)$. Se deduce $x,y\in[1,2d]$ y $x,y\le(2r-2)P$. Para la segunda cota de $y$ basta $e+H+x\ge2P$, que se sigue de $x\ge H+nP+C+P-1$ y la fórmula de $2C$. El recuento de $H$ es $H\le2$, de modo que no hay gasto en las aristas exteriores del par $x,y$. Dentro del par, para $k_x=\lceil x/P\rceil$ se cumple
$$
 [y-(2r-k_x)P]_+\le k_xP-x
$$
por $x+y\le2rP$. El lado de $y$ se trata igual. El argumento no requiere que la suma de los dos techos sea a lo sumo $2r$ en esta arista.

### Interior para $r\ge7$

Las letras laterales de cada paso tienen anchos como máximo $H+T$ y exceso $p$. Su recuento es como máximo $4n\le r$. La letra central es la misma en todos los pasos y vale $y=d+p-2H-T$. Se tiene $1\le y\le 2d$ y
$$
 y\le (2r-4n)(p+D).
$$
Para la última desigualdad basta $D\ge P-3$ y $y\le(2r-1-n)P+p+n+2$. Cuatro veces la diferencia entre el lado derecho propuesto y esta cota superior se minora, usando $4p\ge P+15$, por
$$
 (2r+3-16n)P+6r-16n-23>0.
$$
Por tanto el recuento de la letra central es a lo sumo $2r-4n$. Esto paga los dos contactos interiores de cada paso y todos los empalmes entre pasos, aunque los incrementos sean distintos.

### Interior para $r=4,5,6$

Solo hay una terna de anchos $H+T,\ y=d+p-2H-T,\ H+T$. Para $r=4,5$ se toma $j=3$ y para $r=6$ se toma $j=4$. Entonces
$$
 H+T\le jp,\qquad y\le(2r-j)(p+T).
$$
Para $r=4,5$ la primera es la definición del techo. La segunda equivale a
$$
 (2r-4)p+(2r-2)C+2H+e\ge P.
$$
Basta $p\ge(P+C+H)/3$, $C\ge-3$, $H\ge1$ y $P\ge325$. Para $r=6$ la segunda es la definición del techo. La primera se deduce de $4(d-2H-9T)\ge7(H+T)$ usando $d=11P-e$, $T=P+C$, $e\le10$, $C\le3$, $H\le2$ y $P\ge325$. La positividad y las cotas superiores de las letras se siguen sustituyendo las mismas expresiones. Los recuentos son compatibles porque $j\le r$.

En las uniones de interior con exterior una de las dos letras es $H$, y sus contactos están cubiertos por los límites que acabamos de demostrar. En el cierre los dos vecinos de $H$ son letras de recuento a lo sumo $2r-2$. Esto verifica las condiciones en los dos sentidos de cada arista.

## 4. Déficit estricto

Al sumar los excesos se obtiene la identidad
$$
\begin{aligned}
 B&=1-t+(2r-1-2n)(2P+1-3t)+n(3p-3t)+T\\
  &=2e+2r-2n+C-3n(P-p-t),\\
 2B&=3e+6r-6n-3H-6n(P-p-t).
\end{aligned}
$$
Para $r\ge7$ basta
$$
 6n(P-p-t)>12r-6n-9 .
$$
Si $n\ge2$, de $2P>3t$ y $4p\le P+18$ resulta $P-p-t\ge23$ por integridad. Como $r\le8n+6$, basta $138n>90n+63$. Para $n=1$ se tiene $r\le14$ y $2P-3t=(t+2e)/(2r-1)\ge8$. Se obtiene $P-p-t\ge26$ y $156>153$.

Para $r=4,5$ usamos $3p\le H+T+2$ y obtenemos
$$
 B\le e+4r-2-2H-(2P-3t)<0
$$
por $e\le2r-2$, $H\ge1$ y $2P-3t=(t+2e)/(2r-1)$. Para $r=6$ se usa $7p\le d-2H-9T+6$ y resulta
$$
 7B\le21e-12+24H-15P+21t<0.
$$
En efecto $e\le10$, $H\le2$ y $11P\ge17t$. No se usa ningún paso de monotonía entre multiplicadores.

## 5. Verificación

En Lean 4.37.1, `LargeScan`, `LargeCounter` y `LargePort` generalizan la concatenación y el cierre de la nota XVII. `LargeData` elige los parámetros y prueba la desigualdad de saldo en el régimen grande. `LargeCap` y `LargeSide` prueban los contactos exteriores. `LargeCore` y `LargeCycle` prueban el reparto por división entera y la palabra deficitaria para $r\ge7$. `LargeMinor` y `LargeFinal` añaden los tres rangos inferiores y reúnen el enunciado. `HalfCore` es una dependencia previa.

El programa `controls33.py` escribe directamente las palabras y recalcula todos los excesos y contactos. Por ejemplo, para $(r,t)=(4,216),(5,216),(6,216),(7,216)$ se obtienen longitudes $19,25,31,37$ y valores $\sum a_i-rtN=-6,-4,-19,-20$, respectivamente. Estos ejemplos son controles independientes. Los 40 teoremas de los diez módulos nuevos se consultan por separado. Tres consultas no usan axiomas, una declara `propext` y `Quot.sound`, y las otras 36 declaran además `Classical.choice`. Para reproducir desde una extracción limpia, con Python 3 y Lean 4.37.1, se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce33.sh
```

**Alcance.** Este argumento no decide $r=3$ ni reduce a 216 el umbral real de los demás rangos. Es una construcción uniforme en una zona infinita del signo negativo. El resto de la clasificación analítica, en particular las excepciones de $t=10$, exige argumentos adicionales.
