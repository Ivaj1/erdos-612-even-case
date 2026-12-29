# Erdős 612(ii) · Un periodo de dos tramos y su reflexión

**Ivaj · Nota L.** Investigación, formalización y redacción con asistencia de IA. El resultado usa una sola expresión por paridad, sin consultas a la clasificación computacional.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 50`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 50 --export nota-50` y entre en `nota-50`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $r,t$ enteros, $r\ge2$, $t\ge1$, $d=t(3r-1)$. Escribimos $C(r,t)$ si existe un periodo $n\ge1$ de enteros $a_i,u_i$ tales que, con $[x]_+=\max(0,x)$,
$$
\begin{gathered}
 1\le a_i\le2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 k_i=\lceil a_i/u_i\rceil\le2r,\\
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,\qquad
 \sum_i a_i<rtn .
\end{gathered}
$$
Se cuentan las dos posiciones vecinas aun cuando coincidan módulo el periodo. Esta definición es `E612.Large.Counter`.

Probamos `E612.Twin.negative`. Para todo $r\ge500$ se da $C(r,t)$ en los dos intervalos
$$
 50\le t\le142\ \text{par},\qquad 67\le t\le143\ \text{impar}.
$$
El límite superior solo facilita la unión con la construcción de XLV, que cubre $t\ge142$ desde $r=87$. Esta nota mejora XLVI para estos multiplicadores mediante una familia de periodos más sencilla.

## 2. La construcción

Ponemos $n=\lfloor r/12\rfloor\ge41$, $P=\lceil3t/2\rceil$, $e=(2r-1)P-d$. Los datos por paridad son
$$
\begin{array}{c|cccc}
 t& b & j & L & e\\ \hline
 2a & a-6&4&a&-a\\
 2a+1 & a-8&2&1&r-a-1
\end{array}
$$
y definimos
$$
 \begin{aligned}
 p&=\lfloor(4b+1)/3\rfloor,\qquad w=2b-p,\\
 H&=L+\big(3(2r-4n-e-3L)\bmod4\big),\\
 2C&=2r-4n-e-3H,\qquad D=nP+C/2,\qquad k=2r-1-4n .
 \end{aligned}
$$
Aquí $2C$ es divisible por cuatro, ya que $3^2\equiv1\pmod4$. Tenemos $C\ge2nj$ por las desigualdades de la siguiente sección. Elegimos $n-1$ veces $v=P+j$ y una vez $v=D-(n-1)(P+j)\ge P+j$. La suma de los $v$ es $D$. La última terna absorbe todo el ajuste de longitud.

Comenzamos con el corte $(x,B)=(2D+H,H)$. Para cada $v$, ponemos $q=b+v$ y escribimos
$$
 (x,y,z)=(x,d+p-x-B,B+q-p),\qquad (x,B)\longleftarrow(x+w-q,z).
$$
En la coordenada $x$ se resta $v+(p-b)$ y en $B$ se suma $v-(p-b)$. Ambas coordenadas finales valen $H+D-n(p-b)$. Añadimos la inversión de la lista entera recién escrita, seguida por $H$. Con $X=2D+H$ repetimos $k$ veces
$$
 \text{escribir }(d+1-H-X,X+P-1,H),\qquad X\longleftarrow X+P-1.
$$
El cierre es exacto por
$$
 2(2D+H)+(P-1)k=d+1-H.
$$
El periodo tiene longitud $N=6n+1+3k$. Por sustitución los excesos de la primera parte son $p,q,w$ en cada terna. En la reflexión se invierten y el enlace tiene excesos $1$ seguido de $k$ ternas $(P,P,1)$.

## 3. Contactos

Damos los detalles para comprobar todas las condiciones incluso en los empalmes. Las desigualdades afines que se usan abajo salen de $12n\le r\le12n+11$, $n\ge41$, $4b-1\le3p\le4b+1$, $L\le H\le L+3$, las dos filas de la tabla y las fórmulas para $w,C$. En concreto,
$$
 1\le H\le2n,\quad 1\le w\le b\le p\le t\le P,\quad C\ge2nj .
$$
Para $t$ par se tiene
$$
 C+H\le12n,\quad C+2H\le14n,\quad
 4(P+6)\le13p,\quad 2(P-p+b+7)\le13w .
$$
Para $t$ impar se tiene
$$
 C+2H\le6n,\quad 4(P+3)\le13p,\quad 2(P-p+b+3)\le13w .
$$
Esas cotas dan
$$
 2x\le 2(2D+H)\le13np,\qquad 2z\le2(H+D-n(p-b))\le13nw.
$$
Se usó que $x$ decrece y $B$ crece. Con $K=\lfloor(13n+3)/2\rfloor\le r$ se obtiene $x+p-1\le Kp$ y $z+w-1\le Kw$. Tanto $x$ como $z$ son positivos y no superan $rP\le d$. Además $x+B\le2D+2H\le rP+H$ y $d-rP=(r-1)P-e\ge H$, así que $1\le y\le2d$.

Para el término central basta
$$
 d+p-2H-2D+2n(p-b)\le(2r-K)(P+b+j),
$$
pues $x+B$ disminuye en $2(p-b)$ por paso. Como $d+p\le2rP$, $C\ge2nj$, $2K\le13n+3$ y $r\ge12n$, el doble de la diferencia entre lado derecho e izquierdo es al menos
$$
 nQ-3(P+b+j),\qquad Q=35b+39j-9P-4(p-b).
$$
Las mismas relaciones afines dan $40Q\ge3(P+b+j)$. Así el recuento central es a lo sumo $2r-K$ y los laterales son a lo sumo $K$. Las sumas de recuentos vecinos no superan $2r$, también en la reflexión.

En el enlace se tienen
$$
 d+P-H\le 2rP,\qquad d+1-H-(2D+H)\le(2r-H)P .
$$
La primera usa $e+H\ge0$. Para la segunda basta $(H-1)P\le 2D+2H+e-1$, que se sigue de $H\le2n$, $2D\ge2nP$ y $e+H\ge0$. Los dos miembros de cada pareja de exceso $P$ tienen anchura a lo sumo $d+1-H-(2D+H)$ y suma $d+P-H$. Para el miembro de anchura $a$ y recuento $m=\lceil a/P\rceil$, el único posible cargo se cubre con $mP-a$ por la cota de la suma. El separador tiene recuento $H$ y todos sus vecinos tienen recuento a lo sumo $2r-H$, incluidos los dos laterales de las mitades interiores. La positividad y el límite de las anchuras del enlace se siguen de la identidad de cierre y $2D+H\ge1$. El montaje se verifica en `Lane.close`.

## 4. El saldo

La suma $F=\sum_i(u_i-t)$ satisface
$$
\begin{aligned}
 F &= 1-t+(2P+1-3t)k+2n(3b-3t)+2nP+C,\\
 2F&=6r+3e-3H-12n(P-b-t+1).
\end{aligned}
$$
El paréntesis final vale 7 para $t$ par y 10 para $t$ impar. En el primer caso $2F\le66-12n<0$. En el segundo $2F\le99-12n<0$. Por $F=3(\sum_i a_i-rtN)$ queda demostrada la afirmación. Para $(r,t)=(500,50)$ y $(500,67)$ las dos longitudes son 2752 y los saldos en anchuras son $-100$ y $-88$.

## 5. Reproducción

En la carpeta extraída, con Lean 4.37.1 y Python 3 en la ruta, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce57.sh
```

Se incluyen dieciocho dependencias, cuatro módulos nuevos y nueve consultas de axiomas. El auditor solo registra `propext`, `Classical.choice` y `Quot.sound`. Las verificaciones de las cotas afines, productos y empalmes se hallan en `TwinData`, `TwinLimit`, `TwinStep` y `TwinClose`. `controls57.py` reconstruye de forma independiente nueve ejemplos. La demostración no depende de esos ejemplos.
