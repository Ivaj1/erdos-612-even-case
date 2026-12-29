# Erdős 612(ii) · El séptimo multiplicador y los cambios de dirección

**Ivaj · Nota XXV.** Investigación y redacción asistidas por IA. Se parte de la equivalencia anterior de Ivaj y del reparto cíclico de las notas XII, XIII, XXIII y XXIV. Las pendientes se eligieron con ayuda de experimentos de optimización. Todo el argumento que sigue se comprueba por álgebra racional e inecuaciones enteras a partir de las fórmulas explícitas.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 25`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 25 --export nota-25` y entre en `nota-25`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Teorema

Sean $t=7,\ r\ge1000,\ d=21r-7$ y $a_i,u_i$ enteros positivos de periodo común $n>0$. Entonces
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le 2r
 \quad(\forall i)
 \quad\Longrightarrow\quad
 \boxed{\sum_{i=0}^{n-1}a_i\ge7rn}.
$$
La palabra constante $a_i=7r$ alcanza la cota. El teorema `E612.Seven.mean` usa las hipótesis anteriores. `E612.Seven.seven` obtiene el mismo resultado partiendo de los contactos enteros, con $k_i=\lceil a_i/u_i\rceil\le2r$ y $a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i$. Escribimos $[b]_+=\max(0,b)$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 2. Tres direcciones y dos límites

Se marca $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. En una ventana $L,x,y,z,R$, escribimos $p,q,w$ para los excesos de $x,y,z$ y
$$
 \alpha=q-w,\quad \beta=q-p,\quad m=p+q+w-21,\quad c=rm+7-q .
$$
Los dos cortes extremos son $(x,L),(R,z)$ y se tiene
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad L=z-\beta,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y). \tag{1}
$$

Sea $F(0)=0$ y sea $F$ lineal a trozos con los siguientes puntos de cambio, en orden creciente y en unidades de $r$,
$$
 1/8,\ 1/2,\ 3/5,\ 3/4,\ 1,\ 9/7,\ 3/2,\ 9/4,\ 5/2,\ 3,\ 15/4 .
$$
Las doce pendientes, multiplicadas por mil, son
$$
 400,\ 340,\ 314,\ 262,\ 227,\ 197,\ 167,\ 130,\ 108,\ 63,\ 11,\ 0.
$$
En particular $F$ es creciente en sentido débil y cóncava. Para $A\ge B$ se pone
$$
\begin{aligned}
 I &=\min\left(\max\left(A+5B,\frac{26A+73B-27r}{20}\right),\, A+3B+2r\right),\\
 G &=\left[\min\left(\max\left(\frac{13.44r-I}{16},\frac{15.60r-I}{21}\right),\frac{14.58r-I}{17}\right)\right]_+,\\
 H &=21r-32-2(A+B),\qquad V=\max(0,H/22,H/20-r/144),\\
 Z &=\min(F(A)-F(B),G),\\
 P(A,B)&=\min\left(\frac{A-B}{3}+(r-1/3) Z,\ (r-4)V\right).
\end{aligned} \tag{2}
$$
Los decimales son racionales exactos. Extendemos $P$ por antisimetría. En Lean, `curve` es $140000 F$, `direction` es $20 I$, `roof` es $DG/3$, `bank` es $DV$ y `tent` es $DP$ con $D=471240000$.

**Ley de paso.** Cuando los dos cortes están marcados,
$$
 P(R,z)-P(x,L)\le c. \tag{3}
$$
La parte lineal varía en $(m+21-3q)/3$. Por ello, en la primera cara de (2) basta que el incremento de $Z$ sea a lo sumo $m$, usando su prolongación antisimétrica. El límite $(r-4)V$ actúa cerca del borde y permite pagar la entrada a una zona marcada.

## 3. Geometría y pasos con $m\le0$

Escribimos $s=x+z,\ W=2rq-y=s+(2q-21)r+7-q$. Por las marcas y (1), $y>d/2+\max(p,w),\ W>0,\ qs\le(p+w)W$. De aquí se obtiene
$$
 q\ge6,\quad m\le6\Longrightarrow q\ge8,\quad
 m\le2\Longrightarrow q\ge9,\quad m\le0\Longrightarrow q\ge11 .
$$
En efecto, sustitúyase $p+w\le21+m-q$ en $qs\le(p+w)W$ para excluir sucesivamente $q=6,7$, después $8$, y finalmente $9,10$. Para $m\le0$ la eliminación de $z$ o de $x$ en (1) da
$$
 (q-p-w)x\le p((2q-21)r+7-q),\quad
 (q-p-w)z\le w((2q-21)r+7-q). \tag{4}
$$
Además $(q-p)x\le p((2q-21)r+7-p+L)$. Las tres desigualdades y sus reflejadas, con $11\le q\le19$ y $p+w\le21-q$, implican
$$
 s\le10r,\quad x\le9r,\quad 2x\le9(r+L)\ \text{o}\ x\le6r+2L,\quad \beta\ge2.
$$
Por consiguiente, al ordenar cualquiera de los cortes con $A\ge B$, se tiene
$$
 A+B\le10r,\quad A\le9r,\quad 2A\le9(r+B)\ \text{o}\ A\le6r+2B.
$$
En esta región $G\le V$ y $1000G+(A-B)/3\le996V$. Son dos desigualdades lineales por trozos, `Seven.cover`. Se comprueban sustituyendo (2) y separando los dos semiplanos de la disyunción. En cada uno se elige sucesivamente cuál de los tres planos define $I$, cuál da $G$ y cuál da $V$, imponiendo las comparaciones respectivas. Así, para $r\ge1000$,
$$
 (A-B)/3+(r-1/3) Z\le (r-4)V .
$$
La prueba usa $Z\le G$ y $G\ge0$. El segundo límite de (2) queda inactivo.

### Pérdidas

Si $m<0$, (1) y (4) con $p+w\le20-q$ implican
$$
 4x\le21r,\quad s\le6r,\quad
 7x\le30r+6L+6\ \text{o}\ 5x\le21r+7L.
$$
Al ordenar cada corte se conservan estas cotas con $x,L,s$ reemplazados por $A,B,A+B$. En esa región
$$
 F(A)-F(B)\le G. \tag{5}
$$
La verificación lineal `Seven.slope` utiliza las doce expresiones afines cuyo mínimo da $F$. También se puede fijar $B$, tomar el mayor $A$ permitido pues $G$ decrece con $A$, y subdividir en los puntos de cambio de las funciones afines. Así no se recorta la curva.

Sea $\lambda(u)$ la pendiente de $F$ por la izquierda. Por concavidad,
$$
 F(x)-F(R)+F(z)-F(L)\ge \alpha\lambda(x)+\beta\lambda(z)\ge -m .
$$
Para verificar la segunda desigualdad basta poner $E=2q-21,\ K=21-p-q-w,\ T=q-p-w=E+K$, y evaluar las pendientes a la izquierda en $rpE/T,rwE/T$, que son cotas superiores por (4). Es una disyunción aritmética pequeña con $11\le q\le18,\ 1\le p,w\le8,\ p+w\le20-q$. `Seven.paid` hace el cálculo sobre las diferencias mismas. Esto da (3), también al cruzar la diagonal, porque la diferencia $F(A)-F(B)$ ya es antisimétrica.

### Pasos neutros

Para $m=0$, $F(R)-F(z)\le F(x)-F(L)$. La razón de las tres direcciones en (2) es que $I$ debe aumentar o permanecer fijo. Si $4\alpha\le11\beta$, los tres planos individuales lo hacen. En caso contrario quedan dos posibilidades de `Seven.basic`.

* Si $\alpha\le3\beta$ y $2x\le9(r+L)$, el plano $A+5B$ domina al plano de denominador 20 en el inicio y continúa dominándolo. El tercer plano crece o se mantiene fijo.
* Para $(p,q,w)=(9,11,1)$ se tiene $2x\le9(r+L)$ y $z\le r$. El valor de $I$ es $A+5B$ en los dos cortes y no cambia, ya que $\alpha=10,\ \beta=2$.

En consecuencia $G$ no aumenta. Por reflexión se controla el sector opuesto. El único cruce de signo posible es de positivo a negativo, donde $Z$ no aumenta. Esto prueba (3) para $m=0$.

## 4. Pasos con $m\ge1$

Trabajamos primero sin cambiar de sector. Salvo $(12,9,1)$ y su reflejado, las cotas inferiores de $q$ implican
$$
 2([R-x]_++[L-z]_+)\le5m .
$$
La pendiente máxima de $F$ es $2/5$, por lo que la diferencia de curvas aumenta a lo sumo $m$. Para $(12,9,1)$, (1) y las marcas dan $2z\ge r$, $L=z+3$, $R=x-8$. A la derecha de $r/2$ la pendiente es a lo sumo $314/1000$, suficiente porque $3\cdot314<1000$. Se usa la reflexión para $(1,9,12)$.

Excluyendo por un momento $(12,9,1)$ y $(11,9,2)$, los tres planos de $I$ bajan a lo sumo $16m$, pues
$$
 20\alpha-100\beta,\quad 26\alpha-73\beta,\quad 20\alpha-60\beta\ \le320m.
$$
Para $(11,9,2)$ se tiene $z\ge r$ por (1) y la primera marca. En el final $I=R+3z+2r$, y en el inicio $I\le x+3L+2r$, suficiente para la misma conclusión. Las pendientes de $G$ en $I$ tienen módulo a lo sumo $1/16$. Por tanto $G$ aumenta a lo sumo $m$ en todos estos pasos.

El límite exterior cumple siempre
$$
 (r-4)\big(V(R,z)-V(x,L)\big)\le c.
$$
En efecto, $V$ aumenta a lo sumo $[p-w]_+/10$, lo que basta cuando $q\le11$ y $p-w\le10m$. Si $q\ge12$ se usan $p-w\le9m$ y $q\le19+m$. Solo queda el exceso $(12,9,1)$ con $p-w=11$. Las marcas y (1) dan
$$
 4(R+z)+6\ge39r,\quad 4(x+L)\ge39r,\quad x\ge L,\quad V(x,L)\le G(x,L).
$$
Para la última cota basta sustituir $I\le x+3L+2r$ y usar $9x\le12W,\ 9z\le W$ en (2). El término $H/20-r/144$ no supera $H/22$ en ninguno de estos dos cortes. Por ello $V$ aumenta a lo sumo $11/11=1$. Si en el inicio $G$ recorta la diferencia de curvas, la primera cara de (2) vale al menos $(r-4)V$. Se usa entonces el pago exterior. Si no la recorta, ya se dispone del control por la curva. Así se resuelve también la excepción que quedaba para $G$.

Estas cotas se transmiten a los mínimos de (2). El sector negativo se trata por reflexión. Para el cruce de negativo a positivo se usa
$$
 |P(A,B)|\le (1/3+(r-1/3)2/5)|A-B|
$$
junto con $(R-z)-(x-L)=m+21-3q$ y $(2/5)(m+21-3q)\le m$. En el cruce opuesto basta $c\ge0$. Esto completa (3) en `Seven.mainStep`.

## 5. Entradas y suma cíclica

Póngase $e=1/r,\ X=ex,\ Y=ey,\ Z_0=ez,\ g=1-X/p,\ h=Y/q-1,\ b=1-Z_0/w,\ v=Y-21/2+7e/2$. Para una entrada solo $(R,z)$ está marcado. Se tiene
$$
 we\le v\le pe,\quad q\ge6,\quad -1\le h\le\min(g,b)\le1,\quad X+Y\le21+(q-8)e .
$$
En la notación de las notas anteriores, el coste de entrada es
$$
 J=pg^2/2+(X+v)(g-h)+M+2w(1+e+h)(b-h),\quad
 M=(3q/2+2w)h^2-2(v-we)h.
$$
Se verifica
$$
 J\ge M+\max(0,7p/32-X/4,ph^2/2).
$$
La cota central es la tangente de $pg^2/2$ en $g=1/4$. Para la última se usa $p(g^2-h^2)/2+X(g-h)=p(g-h)(2-g+h)/2\ge0$.

De aquí resulta $J\ge\max(0,(p-13)/5)$.

* Si $h\le-1/2$, $M\ge3q/8$ y basta $X\le21+q/1000$ con $q\ge6$.
* Si $h>-1/2$ entonces $q\le2Y$, por lo que $X\le21-(1-2e)Y\le10.53$. Para $h\le0$ usamos $M\ge0$. Para $h>0$ y $p\ge13$ basta $M\ge-2pe$ con la cota tangente.
* Si $h>0$ y $p<13$, de $Y\le10.5+pe$ se deduce $q\le10$ por integridad. Entonces $h\ge4e$ y $ph^2/2\ge2peh$, suficiente para compensar $M$.

Como $H(R,z)\le2(p-13)$, se deduce
$$
 2(1+e)e(r-4)V(R,z)\le (1-3e-4e^2)[H(R,z)]_+/10\le J .
$$
El pago de salida es el reflejado.

Para detallar la contabilidad, sean $T(x,p;y)=pg^2+(2(X+Y)-21+7e)g$, $U(x,p)=2(1+e)(p-X)$ y $E(x,y)=T(x,p;y)+T(y,q;x)$. Entonces $U(x,p)=T(x,p;L)+T(x,p;y)$ y $E(x,y)\ge0$ en cortes sin marca. Las parejas garantizan esta última desigualdad. Dos marcas no pueden distar uno o dos índices.

Asignamos $2(1+e)eP$ a los cortes marcados y cero al resto. Con dos marcas extremas, (3) se paga con $U(x,p)+U(y,q)+U(z,w)$. En una entrada se usa $J=E(x,y)/2+T(y,q;z)+U(z,w)$ y en una salida su reflejo. Con dos cortes extremos sin marca no se gasta nada. Cada corte marcado entrega sus dos términos una vez. Un vecino entrega su coste una vez y los restantes entregan como máximo dos mitades. Al sumar en un periodo se cancelan todos los precios y
$$
 0\le\sum_i E(a_i,a_{i+1})=2(1+e)(3-e)\left(\sum_i a_i-7rn\right).
$$
El argumento de reparto, la cancelación y el paso desde los contactos están en `SevenLedger`, `SevenCycle` y `SevenFinal`. No hay restricciones sobre el orden de los pasos o la longitud de las cadenas.

## 6. Alcance y reproducción

La prueba cubre $t=7$ desde $r=1000$. No se afirma que este umbral sea necesario. El argumento incluye disyunciones aritméticas sobre excesos pequeños y comparaciones entre expresiones afines. No consulta la clasificación computacional ni un inventario de certificados. Tampoco presupone monotonía respecto a $t$.

La reproducción usa Lean 4.37.1 y Python 3. Hay dos módulos auxiliares anteriores, doce módulos nuevos y 52 consultas sobre axiomas de los teoremas nuevos. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. Extraer el paquete y ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce29.sh
```

El programa de reproducción recompila en una carpeta temporal y compara los resultados. Los ejemplos exactos son controles independientes. Por ejemplo, para $r=1000$ las palabras de contactos
$$
 (90,100,20804,100,90,20993,20993),\quad
 (798,7100,13104,800,7090,20993,20993)
$$
contienen respectivamente las ternas $(1,11,1)$ y $(9,11,1)$, ambas con igualdad en (3). El programa incluye también el paso $(12,9,1)$.
