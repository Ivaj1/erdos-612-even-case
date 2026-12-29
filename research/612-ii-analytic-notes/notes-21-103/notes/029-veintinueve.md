# Erdős 612(ii) · Dos centros y un periodo de 29 capas para el rango tres

**Ivaj · Nota XXIX.** Investigación y redacción asistidas por IA. Esta nota completa el rango tres en el régimen de multiplicadores grandes de XXVIII. El signo de estos parámetros figura en la clasificación computacional previa de Ivaj. La demostración de aquí parte de fórmulas para las anchuras y utiliza la aritmética de sus redondeos.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 29`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 29 --export nota-29` y entre en `nota-29`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $r=3$ se obtiene una palabra cíclica deficitaria si
$$
 \boxed{t\ge74\quad\text{o bien}\quad t\ge22,\quad t\equiv2\pmod5.}
$$
La misma fórmula satisface los contactos para todo $t\ge22$. El criterio explícito de signo de la sección 4 puede dar también otros casos. En particular la fórmula **no** da un déficit para $t=23$ ni para $t=73$. El segundo valor muestra que el inicio 74 de la cola consecutiva es exacto para esta elección de redondeos.

Junto con XXVIII, resulta
$$
 \boxed{\text{Para todo }r\ge3,\ t\ge216,\text{ existe una palabra deficitaria}.}
$$
El teorema conjunto es `E612.Pairing.combined`. No se utiliza monotonía en $t$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $d=8t$. Para una palabra de periodo 29, $u_i=a_{i-1}+a_i+a_{i+1}-d$ y $k_i=\lceil a_i/u_i\rceil$, se exigen
$$
 1\le a_i\le 2d,\quad u_i>0,\quad k_i\le6,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(6-k_i)u_j]_+\le k_i u_i .
$$
Hay déficit si $\sum_i a_i<87t$.

## 2. Fórmula y motivo de los dos centros

Ponemos
$$
 P=\lfloor d/5\rfloor,\quad e=d-5P,\quad H=\max(1,e),\quad G=P-H.
$$
Los lados de cada centro constan de pasos con excesos $(P,P,H)$ o $(H,P,P)$, con avance $G$ en una sola coordenada. Los dos centros emplean respectivamente una terna y dos ternas. Entre ellos hay tres pasos exteriores y una letra de cierre $H$. Al partir de los dos anchos terminales $A,B$ se necesita
$$ A+B+3G=d .$$
Así se puede elegir $A$ cerca del primer valor que permite recuentos $2,4,2$ en el centro corto. En el límite continuo se igualan $p=A/2$ y $3p=d+3H-5A$, lo que da $13A=2(d+3H)$. El segundo centro absorbe la diferencia de longitud y los restos enteros.

Las elecciones exactas son
$$
\begin{aligned}
 A&=\left\lfloor\frac{2(d+3H)+6}{13}\right\rfloor,\quad B=d+3H-3P-A,\\
 p&=\max\left(\lceil A/2\rceil,\lceil(d+3H-5A)/3\rceil\right),\qquad q=p+A-H,\\
 u&=\lceil B/2\rceil,\qquad
 v=\max\left(\lceil(d-H+u-B)/4\rceil,\lceil(2B+u-H)/3\rceil\right),\\
 z&=H+v-u,\qquad w=v+z-B.
\end{aligned}
$$
Aquí $u$ sin índice es el exceso lateral del segundo centro. Sea $X=A+2G$, $Y=A+G$, $Z=B+G$, $\bar V=d+G-V$. Escribimos la palabra concatenando estas dos filas, con la segunda seguida cíclicamente de la primera.
$$
\begin{aligned}
 &H,X,\bar X,H,Y,\bar Y,H,A,d-H+p-A,A,H,\bar Y,Y,H,\bar X,X,\\
 &H,Z,\bar Z,H,B,d-H+u-B,z,z,d-H+u-B,B,H,\bar Z,Z .
\end{aligned}
$$
Por $X+Z=d$ se cumplen las ecuaciones de exceso en los dos enlaces. Las letras $H$ tienen exceso $H$. Los pares exteriores tienen ambos excesos $P$. Los centros tienen excesos $(p,q,p)$ y $(u,v,w,w,v,u)$.

## 3. Verificación de los contactos

Las letras $H$ tienen recuento uno. Todos los anchos $X,Y,Z$ y sus complementarios están entre $1$ y $5P$, por las definiciones, $t\ge22$ y $0\le e\le4$. En un par exterior $V,\bar V$ se tiene $V+\bar V=d+G\le6P$, pues $e\le H$. El recuento de cada miembro es como máximo cinco. Su contacto con $H$ no cobra nada y
$$
 [\bar V-(6-k_V)P]_+\le k_V P-V
$$
paga el otro lado. También se cumple intercambiando los miembros.

En el primer centro las tres cotas de recuento son $2,4,2$. En efecto $A\le2p$ y $d-H+p-A\le4q$ por las dos entradas del máximo de $p$. En el segundo son $2,4,2,2,4,2$, ya que $B\le2u$, $d-H+u-B\le4v$ y $z\le2w$. La última equivale a $2B+u-H\le3v$. Cada pareja de recuentos vecinos de estos centros suma a lo sumo seis.

Para verificar la positividad y las cotas de ancho basta sustituir en las ecuaciones anteriores
$$
 1\le H\le4,\quad -6\le 13A-16t-6H\le6,\quad
 0\le2p-A\le3,\quad0\le2u-B\le1,\quad
 \frac{d-H+u-B}{4}\le v\le2t+u+B .
$$
Estas desigualdades y las cotas para $X,Y,Z$ se demuestran en `PairData` y `PairBox`. `PairArc` y `PairRank` convierten los recuentos máximos en condiciones sobre los techos efectivos. `PairPeriod` realiza las dos filas y cierra el ciclo.

## 4. Cálculo del signo

Contando los excesos se obtiene
$$
 3\left(\sum_i a_i-87t\right)
 =8H+12P+2p+q+2u+2v+2w-29t .
$$
Por tanto la condición exacta para el déficit de esta palabra es
$$ E=H+6P+p+A+2v-15t<0. $$
Sea $\delta=13A-16t-6H$, $\gamma=2p-A$, $\lambda=2u-B$. Tenemos $35\delta+130\gamma\le340$. Si $\gamma\le1$ se usa $\delta\le6$. Si $\gamma>1$ la segunda opción de $p$ da $3\gamma+\delta\le4$ y basta $\gamma\le3$.

Si $4v\le d-H+u-B+3$, al sustituir $B$ y multiplicar por 65 se obtiene
$$
 260E\le-12t+145H-351e+35\delta+130\gamma+65\lambda+390
 \le-12t+145H-351e+795.
$$
En la otra rama $3v\le2B+u-H+2$ y
$$
 390E\le-106t+2050H-78e-5\delta+195\gamma+130\lambda+520
 \le-106t+2050H-78e+1265 .
$$
Para $t\ge74$ o $t\equiv2\bmod5$ con $t\ge22$, usando $e=8t\bmod 5$ y $H=\max(1,e)$, estas desigualdades fuerzan $E<0$ salvo, a priori, en
$$22,27,32,37,42,47,75,78,83.$$
En esos nueve argumentos la sustitución directa en la fórmula de $E$ da respectivamente
$$ -1,-1,-1,-1,-2,-2,-2,-1,-1 .$$
La demostración usa estas nueve evaluaciones fijas de la misma expresión, además de desigualdades uniformes. No requiere un catálogo de palabras.

Por ejemplo para $t=22$ los valores $(P,H,A,B,p,q,u,v,z,w)$ son $(35,1,28,46,14,41,23,38,16,8)$. La palabra es
$$
\begin{aligned}
 &1,96,114,1,62,148,1,28,161,28,1,148,62,1,114,96,\\
 &1,80,130,1,46,152,16,16,152,46,1,130,80 .
\end{aligned}
$$
Su suma es $1913=87\cdot22-1$.

## 5. Reproducción y alcance

En una extracción limpia, con Lean 4.37.1 y Python 3, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce34.sh
```

El paquete lleva las once dependencias de XXVIII y siete módulos adicionales. Las 17 consultas sobre los teoremas nuevos dan una sin axiomas y 16 que declaran `propext`, `Classical.choice` y `Quot.sound`. `PairScore` prueba las dos ramas del redondeo y los nueve valores restantes. `PairFinal` reúne este resultado con el de XXVIII. El guion `controls34.py` comprueba directamente los ejemplos, incluidos los dos fallos de signo indicados en la sección 1. Las verificaciones numéricas externas son independientes.

Quedan pendientes los multiplicadores de rango tres no cubiertos por la fórmula, los otros casos de multiplicador inferior a 216 que no tengan argumento propio y, en particular, la ley general positiva para $t=9$. La clasificación computacional previa no es una premisa de las demostraciones anteriores.
