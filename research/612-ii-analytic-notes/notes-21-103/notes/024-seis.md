# Erdős 612(ii) · El sexto multiplicador desde el rango 64

**Ivaj · Nota XXIV.** Investigación y escritura asistidas por IA. Se emplean la equivalencia escalar previa de Ivaj y el reparto cíclico de las notas XII, XIII y XXIII. El potencial de esta nota se obtuvo explorando pendientes de funciones cóncavas. La prueba final solo usa las fórmulas siguientes.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 24`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 24 --export nota-24` y entre en `nota-24`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $r\ge64$, $t=6$, $d=18r-6$ y $a_i,u_i$ dos sucesiones periódicas de enteros positivos con un periodo común $n>0$. Supóngase que
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 a_i/u_i+a_{i+1}/u_{i+1}\le2r .
$$
Entonces
$$
 \boxed{\sum_{i=0}^{n-1}a_i\ge6rn.}
$$
El enunciado con parejas es `E612.Six.mean`. En `E612.Six.six` se prueba la misma cota bajo los contactos exactos, es decir, para $k_i=\lceil a_i/u_i\rceil\le2r$ con $a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i$. Escribimos $[s]_+=\max(s,0)$. La conclusión es óptima en las palabras porque $a_i=6r$ da igualdad. No se afirma optimalidad del umbral 64.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 2. Potencial y ley de paso

Se marca el corte $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. En cinco capas consecutivas $L,x,y,z,R$, sean $p,q,w$ los excesos de $x,y,z$. Escribimos
$$
 \alpha=q-w,\quad\beta=q-p,\quad m=p+q+w-18,\quad c=rm+6-q .
$$
Las identidades de tres capas y las parejas dan
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad L=z-\beta,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y). \tag{1}
$$
La curva que se aplica a cada anchura es
$$
 F(A)=\min(34A,24A+5r,16A+13r,12A+19r,6A+31r,4A+36r,2A+42r,49r).
$$
Para $A\ge B$ se definen
$$
\begin{aligned}
 Z(A,B)&=\min(13(F(A)-F(B)),[970r-96A-288B]_+),\\
 V(A,B)&=208(r-2)[18r-24-2(A+B)]_+,\\
 \Phi(A,B)&=\min\{1248(A-B)+(3r-1)Z(A,B),V(A,B)\}.
\end{aligned}
$$
Se extienden $Z,\Phi$ por antisimetría y $V$ por simetría. El objetivo para dos marcas $(x,L),(R,z)$ es
$$
 \Phi(R,z)-\Phi(x,L)\le3744 c. \tag{2}
$$
La parte lineal cambia en $1248(m+18-3q)$. Si no actúa $V$, basta por tanto que $Z(R,z)-Z(x,L)\le1248m$. Este es el motivo de usar el factor $3r-1$ delante de $Z$.

### Geometría de los pasos

Sea $s=x+z$, $H=2rq-y=s+(2q-18)r+6-q$. Con dos marcas se tiene $H>0,\ y>d/2+\max(p,w)$ y $qs\le(p+w)H$. Por ello
$$
 q\ge5,\qquad m\le5\Rightarrow q\ge7,\qquad
 m\le1\Rightarrow q\ge8,\qquad m\le0\Rightarrow q\ge10.
$$
Para ver los saltos, se usa $p+w\le18+m-q$ en la cota de $qs$ y se descartan $q=5,6$, después $q=7$ y finalmente $q=8,9$, con el correspondiente límite de $m$. Para $m\le0$ resulta
$$
 (q-p-w)x\le p((2q-18)r+6-q),\qquad
 (q-p-w)z\le w((2q-18)r+6-q). \tag{3}
$$
Poniendo $10\le q\le16$ y $p+w\le18-q$ en (1) y (3) se obtiene
$$
 s\le8r-16,\quad x\le7r,\quad 5x-12L\le24r,\quad
 \beta\ge3,\quad\alpha\le3\beta ,
$$
así como las cotas reflejadas. En la desigualdad mixta se puede usar $(q-p)x\le p(L+(2q-18)r+6-p)$. Véanse `Six.low`, `caps` y `basic`.

En cualquier orden positivo $A\ge B$ de los cortes se tiene por tanto $A+B\le8r-16,\ A\le7r,\ 5A-12B\le24r$. La reserva no recorta la cara. Si el corchete de $Z$ se anula basta $208(r-2)(2r+8)\ge1248\cdot7r$. En el caso restante, la diferencia entre $V$ y la cara está acotada inferiormente por
$$
 834r^2-11510r-128rA+448rB-512A+1792B+9984
 \ \ge\ (1098r^2-69838r)/5+9984\ge0.
$$
Aquí se ha sustituido $5A\le24r+12B$ y descartado términos no negativos en $B$. Esta cota explica la elección $r\ge64$.

### Caso $m<0$

Escribamos $k=-m>0$. De (1) y (3) con $10\le q\le15,\ p+w\le17-q$ se sigue
$$
 x\le4r,\quad5(x+z)\le24r,\quad
 6x-5L\le20r+5\quad\text{o}\quad2x-3L\le6r. \tag{4}
$$
Las dos primeras cotas son simultáneas y la disyunción se refiere a las dos últimas. Se pueden comprobar tomando $p\le16-q$ en la cota mixta anterior. Las condiciones se heredan al ordenar cada corte, usando la versión reflejada de (4) cuando sea necesario. Bajo ellas,
$$
 13(F(A)-F(B))+96A+288B\le970r\qquad(A\ge B).
$$
La última desigualdad es lineal en cada tramo de $F$ y está demostrada en `Six.slope`. Una forma de comprobarla a mano es sustituir sucesivamente $B$ en los intervalos de extremos $0,r/2,r,3r/2,2r,5r/2,3r,7r/2$. Por $B\le A$ y $5(A+B)\le24r$ solo se llega hasta $12r/5$. En cada intervalo se acota $A$ por el mínimo de $4r,\ 24r/5-B$ y la cota correspondiente de la disyunción de (4). El miembro izquierdo es creciente en $A$.

Así también el recorte de $Z$ es innecesario en los pasos de pérdida. Las pendientes de $F$ en intervalos consecutivos de anchura $r/2$ son $34,24,16,12,6,4,2$ y después cero. Sea $\lambda$ la pendiente por la izquierda. Al retroceder desde $x$ a $R$ se gana al menos $\alpha\lambda(x)$ y desde $z$ a $L$ al menos $\beta\lambda(z)$. Tenemos
$$
 F(x)-F(R)+F(z)-F(L)\ge96 k . \tag{5}
$$
Para reproducir el paso aritmético, se pone $D=q-p-w$ y se aplica la pendiente $s_j$ del tramo $j$ si $2p(2q-18)\le jD$, pues entonces $2x\le jr$. Del otro lado se sustituye $p$ por $w$ en el coeficiente lateral, es decir, se usa $2w(2q-18)\le jD$ para $z$. Se toma la mayor pendiente permitida en cada lado. Con $10\le q\le15$, $1\le p,w\le6$ y $p+w\le17-q$, las implicaciones dan $\alpha\lambda(x)+\beta\lambda(z)\ge96k$. `Six.gains` y `Six.paid` comprueban la versión con las diferencias de la curva. Al multiplicar (5) por 13 se obtiene el pago requerido en (2).

La igualdad en (2) puede darse en una pérdida. Para $r=64$ la palabra de contactos
$$
 (36,240,876,40,231,1146,1146)
$$
contiene el paso $(p,q,w)=(6,10,1)$. La variación del potencial y el segundo miembro de (2) valen ambos $-254592$.

### Caso $m\ge0$

Con $m=0$, la curva es creciente y el plano no aumenta porque $\alpha\le3\beta$. La reflexión cubre el otro sector y el cruce solo puede disminuir el signo.

Para $m\ge1$, las cotas inferiores de $q$ de esta sección implican
$$
\begin{aligned}
 2([R-x]_++[L-z]_+)&\le5m,\\
 96\alpha-288\beta&\le1248m,\\
 [2(p-w)]_+&\le18m,\qquad 62[2(p-w)]_+\le18(64m+6-q).
\end{aligned}
$$
La curva tiene pendiente máxima 34 y $13\cdot34\cdot5/2\le1248$. De aquí el aumento máximo $1248m$ para $Z$ en el sector positivo. Las últimas dos cotas dan $(r-2)[2(p-w)]_+\le18(rm+6-q)$, que controla el aumento de $V$. Por tanto (2) se transmite al mínimo. Para el cruce de signo creciente basta $|\Phi(A,B)|\le(442(3r-1)+1248)|A-B|$. La reflexión y $c\ge0$ completan la prueba, formalizada en `Six.mainStep`.

## 3. Pago en la entrada

Sea $e=1/r$, $X=ex,\ Y=ey,\ Z_0=ez,\ g=1-X/p,\ h=Y/q-1,\ b=1-Z_0/w,\ v=Y-9+3e$. Si $(R,z)$ es el único corte marcado de los dos, entonces
$$
 we\le v\le pe,\quad -1\le h\le\min(g,b)\le1,\quad q\ge5,\quad X+Y\le18+(q-7)e.
$$
El coste de una entrada en las unidades de la nota XXIII se expresa como
$$
 J=pg^2/2+(X+v)(g-h)+M+2w(1+e+h)(b-h),\quad
 M=(3q/2+2w)h^2-2(v-we)h .
$$
Usamos
$$
 \delta=p(g-h)+w(b-h)=(p+w-q)(1-h)+2q-18-(q-6)e\ge0 .
$$
La desigualdad $0\le g-h\le1-h$ y la identidad $pg=p-X$ dan
$$
 J\ge M+\max\left(0,\ p/2-X(1+h)/2,\ ph^2/2+(1+h)\delta/2\right).
$$
Probamos $J\ge\max(0,(p-10)/4)$.

* Si $h\le0$, $q\ge9$ y $M\ge0$. Si $h\ge-1/2$, $X\le19/2-9h$ y $X(1+h)\le10$. Si $h<-1/2$, $X\le18+q/64$ y $M\ge3q/8$. En ambos casos basta la segunda entrada del máximo.
* Si $h>0,\ q\le8$, $v-we\le qh+q-9+2e$. Por ello $M\ge-2h^2+(2-4e)h$ y $J\ge0$ añadiendo $ph^2/2$. Para $p\ge10$ se conserva también el término en $\delta$. Usando $w\ge1$ se obtiene
$$
 2J\ge p+q-17-(q-6)e+(18-2q-(q+2)e)h+3h^2 .
$$
Para $7\le q\le8$ se usa $h\ge1/9$ y para $5\le q\le6$ se usa $h\ge(9-2e)/6-1$. Estas cotas dan $2J\ge p-10$.
* Si $h>0,\ q\ge9,\ p\ge10$, $X\le9+1/32-9h$ y $M\ge-2peh$. Así $J\ge p/2-(9+1/32-9h)(1+h)/2-2peh\ge(p-10)/4$ por $0<h\le1,\ e\le1/64$.
* Si $h>0,\ q\ge9,\ p<10$, se fuerza $q=9$ por $v\le pe$. En este caso $\delta=(p+w-9)(1-h)-3e\ge0$ exige $p+w\ge10$. Por tanto $\delta\ge1-h-3e$ y $h\le1/64$. Basta la última entrada del máximo y $M\ge-2peh$.

La prueba es `Six.bound`. Para $\rho=(1+e)e/1872$, la ausencia de marca en $(x,L)$ implica $18r-24-2(R+z)\le2(p-10)$. En consecuencia
$$
 \rho V(R,z)=\tfrac{1-e-2e^2}{9}[18r-24-2(R+z)]_+\le J .
$$
El pago en la salida es su reflejo.

## 4. Ensamblaje, reproducción y alcance

Definimos $H(x,p;y)=pg^2+(2(X+Y)-18+6e)g$, $U(x,p)=2(1+e)(p-X)$ y $E(x,y)=H(x,p;y)+H(y,q;x)$. Entonces $U(x,p)=H(x,p;L)+H(x,p;y)$ y $E(x,y)\ge0$ en aristas no marcadas. Las marcas excluyen las dos posiciones siguientes.

Asignamos $\rho\Phi$ a los cortes marcados y cero al resto. La variación del precio en una ventana con dos marcas se paga por $U(x,p)+U(y,q)+U(z,w)=3744\rho c$. En una entrada se paga por $J=E(x,y)/2+H(y,q;z)+U(z,w)$ y en la salida por la regla reflejada. Sin marcas extremas se asigna coste cero. Cada arista marcada entrega sus dos contribuciones una sola vez. Una arista adyacente a una marca entrega su coste entero una vez y otra sin marca entrega a lo sumo dos mitades. El sobrante es no negativo. La suma periódica cancela todos los precios y
$$
 0\le\sum_i E(a_i,a_{i+1})=2(1+e)(3-e)\left(\sum_i a_i-6rn\right).
$$
`SixLedger` y `SixCycle` comprueban el reparto y la cancelación sin suponer nada sobre el orden o la longitud de los tramos. `SixFinal` parte de los contactos y aplica el resultado a periodos positivos.

El paquete contiene dos módulos auxiliares anteriores y diez nuevos, con 44 consultas sobre los teoremas nuevos. Las respuestas de Lean 4.37.1 solo indican `propext`, `Classical.choice` y `Quot.sound`. Para comprobarlo, extraer y ejecutar desde esa carpeta con Lean 4.37.1 y Python 3.

```sh
sha256sum -c SHA256SUMS
sh reproduce28.sh
```

La prueba incluye disyunciones sobre los excesos pequeños. No usa archivos de certificación de la clasificación. El guion vuelve a compilar las fuentes en un directorio temporal y compara las respuestas de Lean y los controles independientes con las salidas incluidas. El resultado de esta nota se limita a $t=6,\ r\ge64$. En particular, no concluye el caso crítico $t=9$ ni presupone monotonía en $t$.
