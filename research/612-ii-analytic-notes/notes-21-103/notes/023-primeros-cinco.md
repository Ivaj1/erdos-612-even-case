# Erdős 612(ii) · Los cinco primeros multiplicadores en todos los rangos

**Ivaj · Nota XXIII.** Investigación y escritura asistidas por IA. El desarrollo conserva la reducción de Ivaj a palabras escalares y la descarga por cadenas alternantes de notas anteriores. El lema nuevo para $t=5$ completa el intervalo de multiplicadores de las notas XII y XIII. Esta nota sustituye la restricción $r\ge27$ de la XXII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 23`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 23 --export nota-23` y entre en `nota-23`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Enunciado

Para toda pareja de enteros $r\ge2$, $1\le t\le5$, sea $d=t(3r-1)$. En una palabra de anchuras enteras positivas $a_i$ de periodo $n>0$, escribimos
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\left\lceil a_i/u_i\right\rceil .
$$
Si $[s]_+=\max(0,s)$ y los contactos satisfacen
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i ,
$$
entonces
$$
 \boxed{\sum_{i=0}^{n-1} a_i\ge rtn.} \tag{1}
$$
El resultado conjunto es `E612.Analytic.throughFive` y el caso nuevo es `E612.Analytic.five`, ambos en `FirstFive.lean`. Para $t=5$ y $r\ge3$ bastan las desigualdades de pareja $a_i/u_i+a_{i+1}/u_{i+1}\le2r$. Para $r=2$ usamos la descarga con contactos completos. La igualdad se alcanza en el modelo escalar con $a_i=rt$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

El argumento de (1) es uniforme en el periodo. Incluye divisiones en casos pequeños de aritmética entera. No se importa ningún inventario de ciclos, potenciales por rango ni certificados de la clasificación global. Las notas XII y XIII, incluidas, demuestran $1\le t\le4$. En el resto fijamos $t=5$.

## 2. Qué debe pagar el potencial

Para $r\ge3$, sean $d=15r-5$ y $e=1/r$. Marcamos el corte orientado $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. En cinco capas $L,x,y,z,R$ sean $p,q,w$ los excesos de $x,y,z$. Ponemos
$$
 \alpha=q-w,\quad \beta=q-p,\quad m=p+q+w-15,\quad c=rm+5-q .
$$
Siempre se tiene
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad L=z-\beta,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y). \tag{2}
$$
Buscamos un potencial antisimétrico $\Phi$ y una reserva $V\ge0$ con $-V(B,A)\le\Phi(A,B)\le V(A,B)$. Los tres pagos necesarios son

* si $(x,L)$ y $(R,z)$ están marcados, $\Phi(R,z)-\Phi(x,L)\le96c$,
* si solo se marca $(R,z)$, $J\ge\rho V(R,z)$, con $\rho=(1+e)e/48$,
* si solo se marca $(x,L)$, se aplica el pago precedente a la ventana invertida.

Para definir $J$, sean $X=ex,\ Y=ey,\ Z=ez$, $g=1-X/p,\ h=Y/q-1,\ b_0=1-Z/w,\ v=Y-15/2+5e/2$. Definimos
$$
 H(x,p;y)=p g^2+(2(X+Y)-15+5e)g,\quad
 U(x,p)=2(1+e)(p-X),\quad E(x,y)=H(x,p;y)+H(y,q;x).
$$
La identidad $H(x,p;L)+H(x,p;y)=U(x,p)$ es inmediata por (2). En una entrada,
$$
\begin{aligned}
 J&=E(x,y)/2+H(y,q;z)+U(z,w)\\
 &=pg^2/2+(X+v)(g-h)+(3q/2+2w)h^2
          -2(v-we)h+2w(1+e+h)(b_0-h).
\end{aligned} \tag{3}
$$

**Reparto y cierre.** Se asigna $\rho\Phi$ a las marcas y cero al resto. En una ventana con dos marcas, se toman las contribuciones de $x,z$ hacia los cortes exteriores más $E(x,y)+E(y,z)$. La suma es $96\rho c$. Con una marca se toma (3) o su reflejo. Con ninguna marca se toma cero. Una marca excluye las dos posiciones siguientes por positividad. Una arista marcada entrega cada contribución una vez, una arista a distancia uno de una marca entrega su coste entero una vez, las demás entregan a lo sumo dos mitades. Los costes no marcados son no negativos por (2), pues $g-h\ge0$. Al sumar se cancelan los valores de los cortes por rotación de tres índices y queda
$$
 0\le\sum_i E(a_i,a_{i+1})=
 2(1+e)(3-e)\left(\sum_i a_i-5rn\right).
$$
En los módulos `Ledger` y `Cycle` de cada familia se comprueban el reparto, la cancelación y las identidades de las sumas. En Lean el precio se guarda con el signo opuesto y se resta el precio final al inicial. No se necesita dividir el ciclo en periodos de longitud múltiplo de tres.

## 3. Una marca. Dos estimaciones que conservan ambos laterales

La entrada implica
$$
 we\le v\le pe,\qquad -1\le h\le\min(g,b_0)\le1,\qquad X+Y+Z=15+(q-5)e .
$$
El término
$$
 \delta=p(g-h)+w(b_0-h)=(p+w-q)(1-h)+2q-15-(q-5)e
$$
es no negativo. Puesto que $0\le g-h\le1-h$,
$$
 pg^2+2X(g-h)=ph^2+p(g-h)(2-(g-h))\ge ph^2+(1+h)p(g-h).
$$
De aquí salen dos cotas según qué parte del último sumando de (3) se conserve.
$$
\begin{aligned}
 2J&\ge ph^2+(1+h)\delta+(3q+4w)h^2-4(v-we)h, \tag{4}\\
 2J&\ge p+q-15-(q-5)e+(15-2q-(q+5)e)h\\
   &\hspace{3.5em}{}+4w(1+e)-(3+3h+4e)Z. \tag{5}
\end{aligned}
$$
Para (4) se reserva $(1+h)w(b_0-h)$ y para (5) se sustituye el último sumando de $2J$ exactamente. Véase `Mini.estimate`. Además $q\ge4$ y $p+q+w\ge16$. En efecto, $y>d/2+w$ y $y<2rq$. Si $p+q+w\le15$, se tendría
$$
 q(d+q-y)\le(15-q)(2rq-y),\qquad d/2+w<y\le d/2+p .
$$
La sustitución $4\le q\le13,\ p\le14-q$ da una contradicción (`Mini.enough`, `TriCase.enough`).

### No negatividad para los rangos pequeños

Si $h\le0$ todos los términos de (3) son no negativos. Si $h>0$ y $q\le7$, $v-we\le qh$ y $p+4w-q\ge0$, de modo que sirve (4). Si $q\ge8$ y $r\ge4$, $p+w\ge8$ por la suma si $q=8$ y por $v\le pe$ si $q\ge9$. Ahora
$$
 \delta\ge1/4+(p+w-8)(1-h).
$$
Al sustituir en (4) y usar $4(v-we)\le p+w-2$,
$$
 2J\ge (p+w-8)(1-h)+35h^2-\tfrac{23}4 h+\tfrac14\ge0 .
$$
El último cuadrático tiene mínimo positivo.

Para $r=3,\ q\ge8,\ h>0$, se mejora a $p+w\ge9$. Si $q\ge9$, se sigue de $y\ge3q+1,\ p\ge y-20$. Si $q=8$ y $p+w=8$, las dos parejas son igualdades, con $8z=w(48-y)$. Se tendría $25\le y\le27,\ 1\le w\le3$. La divisibilidad es imposible. Por (4), para $0<h\le3/4$,
$$
 2J\ge (p+w-9)(1-4h/3)+1+35h^2-28h/3\ge0.
$$
Para $h\ge3/4$, $Y\le15+(q-7)/3$ obliga $q=8$, y $v\le p/3$ da $p\ge22$. Basta usar $v-we\le8h+1$ en (4).

El paso de integridad es real. Si se permiten anchuras racionales, para $r=3$ y $(p,q,w)=(7,8,1)$ la ventana
$$
 (L,x,y,z,R)=(13/8,147/8,27,21/8,91/8)
$$
cumple las parejas con igualdad y es una entrada con $J=-29/128$. El ejemplo refuta la no negatividad local bajo esa relajación. No es una palabra deficitaria del problema.

## 4. Una reserva angular para $4\le r\le8$

Usamos $V(A,B)=32[K-aA-bB]_+$ con
$$
 (a,b,K)=
 \begin{cases}
 (1,4,8r-3)&4\le r\le5,\\
 (3/2,3,18r-55)&6\le r\le8.
 \end{cases}
$$
Como $eR=15-5e+we-Y-Z$, necesitamos
$$
 6J\ge4(1+e)\bigl(Ke-a(15-5e+we-Y-Z)-bZ\bigr).
$$
La no negatividad anterior permite tomar la parte positiva. Pongamos
$$
 B=45-15e,\quad U=15/2+25e/2,\quad C=6+3e+4(1+e)a,\quad
 F=\begin{cases}1&r\le5,\\ (2+e)^2&r\ge6,\end{cases}
$$
$$
 D=4(1+e)(3+a(15-4e)-Ke)+15e-F,\qquad P=p+w-1 .
$$
Al restar el objetivo de tres veces (5) queda una cantidad al menos
$$
 3P+9q-CY+Bh+D-45. \tag{6}
$$
En efecto, el resto que se descarta es
$$
 (w-1)((12+4ae)(1+e)-3)+(4(1+e)(b-a)-9-12e-9h)Z+F\ge0 .
$$
Para comprobarlo se toma $Z=0$ o $Z=w(1-h)$ según el signo de su coeficiente. En el segundo caso se completa el cuadrado con $h-2/3$ o con $h-(1-e)/3$ (`Mini.mix`).

La expresión (6) se minimiza en la intersección de dos rectas al relajar $P\ge15-q$ y $Pe\ge Y-15/2+5e/2$. A $q$ fijo, para $Y\le U-eq$ se usa la primera y la pendiente es $B/q-C\le0$. Para $Y\ge U-eq$ se usa la segunda y la pendiente es $3/e+B/q-C\ge0$. Aquí $0\le B\le4C$ y $Ce\le3$. Al sustituir la intersección y multiplicar por $q>0$ basta
$$
 (6+Ce)q^2+(D-CU-B(1+e))q+BU\ge0.
$$
El resto $4(6+Ce)BU-(D-CU-B(1+e))^2$ es positivo. En el orden $r=4,\ldots,8$ se obtiene $68591/1024,\ 376544/625,\ 1018151/576,\ 1915511/2401,\ 1792175/16384$. Son sustituciones de constantes en una misma desigualdad. `Mini.settings` comprueba las cinco en Lean, `Mini.envelope` y `Mini.toll` demuestran el argumento para todo $q$.

## 5. Las otras reservas de entrada

### $r=3$

Ponemos $V(A,B)=[200-4A-48B]_+$. Tras sustituir $R=40+w-y-z$ y $e=1/3$, (5) reduce el pago sin la parte positiva a
$$
 q(54p+162q-1480+292w)+(240-46q)y+(20q-18y)z\ge0 . \tag{7}
$$
El factor de escala positivo aplicado a la diferencia entre la cota inferior de $2J$ y $2\rho(200-4R-48z)$ es $54q$. Para (7) usamos
$$
 (18y-20q)z\le108qw,
$$
pues si el coeficiente es positivo basta multiplicar $qz\le w(6q-y)$ y completar el cuadrado en $9y-32q$. Para $q=4,5$ basta entonces $p+w\ge16-q$ y $y\ge22$. Cuando $q\ge6$, usando $y\le p+20\le P+20$ y $P=p+w-1\ge15-q$, el lado izquierdo de (7) es al menos
$$
 154q^2-2336q+8400+130q(w-1).
$$
Es no negativo para $q\ge10$ y también para $6\le q\le9$ si $w\ge2$. En lo restante $w=1,\ z\le3$. Para verificar (7) basta sustituir $6\le q\le9,\ 1\le z\le3$ en las restricciones lineales
$$
 p\ge15-q,\qquad22\le y\le\min(6q-qz,p+20).
$$
Las únicas posibilidades de fallo bajo esas restricciones serían $q=7,p=8,y\ge25$, $q=8,p=7,z=2,y\ge26$ o $q=9,p=6,y=26$. La primera contradice $7(47-y)\le9(42-y)$, la segunda $8z=48-y$ y la tercera $9(49-y)\le7(54-y)$. Así `TriCase.outer` y `TriCase.ramp` prueban el pago. La parte positiva está autorizada por la no negatividad de la sección 3.

### $r\ge9$

Aquí sirve la reserva simétrica
$$
 V(A,B)=6(r-1)[15r-17-2(A+B)]_+ .
$$
Demostramos $J\ge\max(0,(p-7)/4)$. Es suficiente porque $15r-17-2(R+z)\le2(p-7)$ se sigue del corte no marcado y de $w\ge1$. La normalización aporta el factor $1-e^2\le1$.

La sección 3 ya prueba $J\ge0$ para $r\ge4$. Para $p\ge8$, además de (4) usaremos
$$
 M=(3q/2+2w)h^2-2(v-we)h,\qquad
 J\ge M+\max(p/2-X(1+h)/2,\ 3p/8-X/2).
$$
La primera cota usa $pg^2/2+X(g-h)=p/2-X^2/(2p)-Xh$ y $X/p\le1-h$. La segunda es la tangente a $pg^2/2$ en $g=1/2$. Siempre $X+Y\le15+(q-6)e$.

* Para $h\le0$, $q\ge8$ y $M\ge0$. Si $h\ge-1/2$, $\delta\ge p-7$ y basta (4). Si $h<-1/2$, $M\ge3q/8,\ X\le15+q/9$ y basta la primera cota.
* Para $h>0,\ q\le5$, $X\le8,\ h\ge2/5,\ M\ge-h^2+14h/3$ y se usa la segunda cota.
* Para $h>0,\ q=6$, $h\ge2/9$, $\delta\ge(p-5)(1-h)-3-e$ y $M\ge-h^2+8h/3$. Por (4), $J\ge p/2-5/2-14/9+(10/9)h+3h^2/2\ge(p-7)/4$.
* Para $h>0,\ q=7$, $\delta\ge(p-6)(1-h)-1-2e$, $M\ge-3h^2/2+2h/3$. Así $J\ge p/2-3-11/18+h/18+3h^2/2$.
* Para $h>0,\ q\ge8$, $X\le65/9-8h$ y $M\ge14h^2-2(p-1)h/9$. En la primera cota el coeficiente de $p$ tras restar $(p-7)/4$ es al menos $1/4-2/9>0$. Evaluando en $p=8$ basta $5/36-7h/6+18h^2\ge0$.

Los módulos `PentaPrice` y `PentaMargin` contienen una prueba independiente de la no negatividad junto con esta estimación.

## 6. Dos marcas en el rango ilimitado

Para $A\ge B$ tomamos
$$
\begin{aligned}
 F_r(U)&=\min(36U,32U+r,24U+6r,16U+14r,6U+29r,39r),\\
 T_r&=\begin{cases}75r-240 &9\le r\le11,\\75r-254&r\ge12,\end{cases}\\
 G(A,B)&=\min(F_r(A)-F_r(B),[T_r-8A-32B]_+),\\
 \Phi(A,B)&=\min(32(A-B)+rG(A,B),V(A,B)).
\end{aligned}
$$
Se extienden por antisimetría $G$ y $\Phi$. Se conservan las marcas y la curva de la nota XXII. La pendiente del plano que recorta la curva permite ahora que el propio plano pague en algunos pasos con pérdida.

Denotemos $s=x+z,\ H_0=2rq-y=s+(2q-15)r+5-q$. Por (2), $qs\le(p+w)H_0$ y $y>d/2+\max(p,w)$. Se deducen $q\ge4$ y
$$
 m\le5\Rightarrow q\ge5,\quad m\le3\Rightarrow q\ge6,\quad
 m\le1\Rightarrow q\ge7,\quad m\le0\Rightarrow q\ge8 .
$$
Para $m\le0$ se tiene
$$
 (q-p-w)x\le p((2q-15)r+5-q),\qquad
 (q-p-w)z\le w((2q-15)r+5-q). \tag{8}
$$
Se usa también $qx\le(14-q)(x+L+(2q-15)r+q-9)$ como en la nota XXII. Al sustituir $8\le q\le13$ resultan
$$
 s\le7r-17,\quad x\le6r-12,\quad4x-12L\le15r-7,\quad
 2\le\beta,\quad 2\alpha\le7\beta
$$
y las versiones reflejadas (`Penta.basic`).

En un corte ordenado $A\ge B$ del paso se tiene $A+B\le7r-19$, $A\le6r-12$ y $4A-12B\le15r-7$. Por ello la reserva $V$ no recorta la cara. Si el plano de $G$ no es positivo basta $6(r-1)(r+21)\ge32(6r-12)$. Cuando es positivo y $r\ge12$, $12(A+B)+G\le90r-261-8B$ y
$$
 V-32(A-B)-rG\ge r(69+8B)-20A+44B+102\ge0
$$
por $4A-12B\le15r-7,\ B\ge1$. Para $9\le r\le11$ se sustituye $T_r=75r-240$ en la misma resta. En $r=11$ se usa que $4A-12B$ es múltiplo de cuatro (`Penta.clear`).

### Paso con pérdida

Si $k=-m>0$, de (8) se sigue, por el argumento de pendientes de la nota XXII,
$$
 F_r(x)-F_r(R)+F_r(z)-F_r(L)\ge96k.
$$
Esta deducción solo utiliza $r>0$ una vez probadas (8) y $q\ge8$ y se verifica de nuevo en `Penta.paid`. Para $x>L$ obtenemos esta disyunción (`Penta.geometry`).

1. $2x\le3r-4$.
2. $L\le r$ y $8x+\max(-4,8L-6r)+\min(39r,16x+14r)\le T_r$.
3. $8x+32L+96k\le T_r$ y $96k\le32\beta-8\alpha$.

Para comprobarla, si $k\ge3$ basta $x\le r$. Si $k=1,2$, sustituir $p+w=15-q-k$, $8\le q\le12,\ 1\le p\le5$ en (8) y $L=z-\beta$. En las dos primeras alternativas $8x+32L+F_r(x)-F_r(L)\le T_r$ por la fórmula de $F_r$ y $L<x$. Así $G(x,L)$ paga su diferencia de curva. En la tercera, si la curva queda recortada, el plano aporta al menos $96k$ de partida y disminuye en $32\beta-8\alpha\ge96k$. Como $G(z,R)\ge-[T_r-8R-32z]_+$, el pago conjunto es al menos $96k$. Si $x\le L$ se tiene siempre $G(x,L)\ge F_r(x)-F_r(L)$. Al combinar la disyunción con su reflejo obtenemos, sin cargar dos veces ninguna pérdida,
$$
 G(x,L)+G(z,R)\ge96k .
$$
La parte lineal de $\Phi$ varía en $32(m+15-3q)=96(5-q)+32m$, lo que completa el pago.

### Pasos de suma al menos quince

Para $m=0$, $8\alpha\le32\beta$ y la cota reflejada garantizan que la parte añadida no aumenta. Para $m\ge1$ las cotas inferiores de $q$ y $p,w\ge1$ dan
$$
 [R-x]_++[L-z]_+\le2m,\quad 8\alpha-32\beta\le84m,
 \quad [2(p-w)]_+\le14m,\quad 8[2(p-w)]_+\le16(9m+5-q).
$$
En el sector positivo, la cara crece a lo sumo $32(m+15-3q)+84rm$ y la reserva a lo sumo $6(r-1)[2(p-w)]_+$. Ambos incrementos son como máximo $96c$. Se pasa al mínimo, se refleja en el sector negativo y, para el cruce ascendente, se aplica $|\Phi|\le(36r+32)|A-B|$. El cruce descendente es inmediato pues $c\ge0$. Esto prueba `Penta.mainStep`.

## 7. Dos marcas en los rangos pequeños

Para $3\le r\le8$ y $A\ge B$ tomamos
$$
 \Phi(A,B)=\min\{32(A-B)+rG(A,B), V(A,B)\},
$$
extendida por antisimetría, con la reserva de las secciones 4 y 5 y
$$
 G(A,B)=\begin{cases}
 0 & 3\le r\le6,\\
 \min(14(A-B),[90r-406-8A-28B]_+)&7\le r\le8.
 \end{cases}
$$
De nuevo se extiende $G$ por antisimetría. Es importante conservar el orden de los argumentos en $V$.

Esta parte de la prueba tiene varios casos de aritmética entera. Indicamos expresamente la reducción utilizada para que sean reproducibles. Para $p,q,w,r$ fijados se elimina $y$ con (2). En particular, las dos restricciones no triviales de pareja se convierten en
$$
 (q-p)x-pz\le p((2q-15)r+5-q),\quad
 (q-w)z-wx\le w((2q-15)r+5-q).
$$
Las anchuras quedan como variables enteras con desigualdades lineales, entre ellas $x\ge1+\alpha,\ z\ge1+\beta$. Los mínimos, el signo del corte y las partes positivas se separan en sus regiones lineales. Los módulos emplean `omega` y `grind` para estas implicaciones, sin enumerar ciclos ni invocar una tabla de anchuras.

* **$4\le r\le8,\ m\le0$.** Las desigualdades $8\le q\le13$, $1\le p,w\le6$ bastan para reducir los parámetros. Cuando $x\ge L$ la cara $32(x-L)+rG(x,L)$ está por debajo de $V(x,L)$ (`Mini.room`). En el otro orden el mínimo previo al cambio de signo solo mejora la cota inferior. Así
$$
 \Phi(x,L)\ge32(x-L)+rG(x,L)
$$
y análogamente para $\Phi(z,R)$. Para $m=0$ se usa $8\alpha\le28\beta$ y la cota reflejada. Si $m<0$, las dos restricciones lineales fuerzan $r\ge7,\ 8\le q\le10,\ 2\le p,w\le4$ (`Mini.rare`). Bajo esas restricciones, sustituyendo $L=z-\beta,\ R=x-\alpha$ en las caras se obtiene $32(\alpha+\beta)+r(G(x,L)+G(z,R))\ge-96c$ (`Mini.red`).
* **$4\le r\le8,\ m\ge1,\ c<0$.** Por $q\le13+m$, necesariamente $m\le2,\ 10\le q\le15,\ p,w\le6$. Aquí se aplican directamente las caras y las reservas, probando $\Phi(x,L)+\Phi(z,R)\ge-96c$ con las dos desigualdades lineales anteriores (`Mini.hard`). No se elimina este caso por el signo de $m$. Por ejemplo, para $r=4$ y $(p,q,w)=(3,10,3)$, $x=z=8$, $L=R=1$ y $y=49$, se tiene $m=1$ y $c=-1$.
* **$4\le r\le8,\ m\ge1,\ c\ge0$.** Se usa $[R-x]_++[L-z]_+\le2m$ y $8\alpha-28\beta\le84m$. El incremento de la parte angular de la reserva se acota por $32[a\alpha-b\beta]_+\le96c$. Para esta última desigualdad se usan las cotas de $q$ de la sección 6 y la exclusión de $(p,q,w)=(8,7,1)$ en $r\le5$ por (2) y la marca inicial. A continuación se compara el incremento de cada cara y se usan las dos orientaciones como en la sección 6 (`Mini.comp`, `Mini.up`).
* **$r=3$.** Si $c<0$, $8\le q\le16,\ p,w\le7$. Con las mismas dos restricciones lineales se obtiene la desigualdad usando la reserva $[200-4A-48B]_+$ (`TriCase.hard`). Para $c\ge0$ se sustituye la fórmula del potencial en los cuatro órdenes posibles de los cortes y se emplean las cotas inferiores de $q$ según $m$ (`TriCase.mainStep`).

Las demostraciones completas de estas implicaciones locales son los archivos `MiniBounds`, `MiniRed`, `MiniTent`, `MiniUp` y `TriBounds`. Las restricciones lineales de parejas no se sustituyen por puntos muestreados de sus regiones.

## 8. Rango dos

El lema de descarga anterior `Discharge.external` implica que, para una palabra deficitaria con contactos completos, debe existir una terna con $p+w\le q,\ y>rq$ y
$$
 x-rp+y-rq+z-rw>0 .
$$
En $r=2$ se tiene $d=25$. Las parejas dan $s=x+z\le4q-y$, luego $25+q\le4q$ y $q\ge9$. Por la desigualdad estricta $2(p+w)\le24-q$, así que $p+w\le7$. Además $s\ge2q+2-p-w$ y $s\le24-q$, que obligan a $q=9$. Finalmente $9s\le7(36-y)=7(s+2)$ fuerza $s\le7$, mientras $s\ge13$. Esta contradicción es `SmallFive.base`. En `LowFive.lean` se combina con la descarga y en `FirstFive.lean` se reúnen todos los rangos.

## 9. Qué se ha comprobado

Se verifican las hipótesis de contacto, los pagos de uno y dos cortes, el reparto de cada arista y la conclusión sobre el periodo, con la vía separada de descarga para $r=2$. La equivalencia con grafos queda citada, fuera de esta compilación. Los casos de parámetros pequeños se comprueban formalmente por aritmética y la sección 4 incluye cinco sustituciones exactas de constantes. La demostración del quinto multiplicador no depende de los datos de la clasificación v30 ni de certificados por palabra.

El paquete contiene 65 módulos fuente, 34 de esta ampliación, y el archivo de consultas `Audit27.lean`. Las 132 consultas sobre los teoremas de esos 34 módulos solo declaran `propext`, `Classical.choice` y `Quot.sound`. Se incluyen las notas XII, XIII y XXII como antecedentes. Sus referencias a los nombres de sus respectivos paquetes son históricas. Para reproducir el presente teorema se usan los archivos de este paquete y las órdenes siguientes con Lean 4.37.1 y Python 3.

```sh
sha256sum -c SHA256SUMS
sh reproduce27.sh
```

El guion recompila en una carpeta temporal y compara las consultas y los ejemplos con las salidas guardadas. Los ejemplos de `controls27.py` son independientes de Lean e incluyen la relajación racional, una ventana que supera la antigua reserva y las constantes de la sección 4.

**Límite.** Esto cierra $1\le t\le5$ en el modelo escalar. No demuestra el resto de los casos positivos de la clasificación ni las familias negativas. En particular, la reducción de las excursiones de $t=9$ de la nota XXI sigue necesitando una desigualdad para las mezclas que sobreviven.
