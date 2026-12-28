# Erdős 612(ii) · Un potencial explícito con dos pendientes en el lado menor

**Ivaj · Decimoquinta nota analítica · Borrador para revisión.** Investigación y verificación asistidas por IA. Se emplean la reducción previa de Ivaj y el reparto de las notas anteriores.

## Enunciado

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $t=9,\ r\ge500,\ d=27r-9$. Sea $a$ una palabra periódica de longitud $n\ge1$, de enteros positivos. Escribimos $u_i=a_{i-1}+a_i+a_{i+1}-d>0$. Para $k_i=\lceil a_i/u_i\rceil$ exigimos $k_i\le2r$ y los contactos
$$a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.$$
Los dos términos se cuentan por separado aun si sus índices coinciden módulo $n$. El corte en $i$ se marca si $(A,B)=(a_{i+1},a_i)$ cumple
$$ A+B+9<14r,\qquad A+B+\max(A,B)<27r-9.$$
En un paso de $i$ a $i+3$ con ambas marcas, usamos las anchuras $(L,x,y,z,R)=(a_i,\ldots,a_{i+4})$ y los excesos $(p,q,w)=(u_{i+1},u_{i+2},u_{i+3})$.

**Teorema.** Si en cada uno de estos pasos
$$p+q+w\le28\quad\Longrightarrow\quad \min(p,w)\ge3,$$
entonces $\sum_{i=0}^{n-1} a_i\ge9rn$. Por tanto, un contraejemplo exige un mismo paso con dos marcas, suma a lo sumo 28 y un lateral igual a 1 o 2. La condición del teorema solo se comprueba cuando hay dos marcas a distancia tres. Se admiten mezclas arbitrarias, huecos de cualquier longitud y sumas de 29 en adelante sin restricción lateral.

En Lean, `E612.Flank.suffices3` y `forced` dan las dos formulaciones. La hipótesis sobre los laterales no es automática. El resultado es parcial.

## La función y el coste

Pónganse $K=3r-1,\ m=p+q+w-27,\ \alpha=q-w,\ \beta=q-p,\ v=\alpha+\beta=3(q-9)-m$. Entonces $R=x-\alpha,\ z=L+\beta$ y $c=rm+9-q$ satisface $3c=Km-v$. Buscamos
$$\Phi(R,z)-\Phi(x,L)\le132000c=44000(Km-v).\tag{1}$$
Para $A\ge B$, sean
$$
\begin{aligned}
T(B)&=\max(10120r-2750B,7480r-1650B),\\
H(A,B)&=11[1165r-62A-171B]_+,\\
Z(A,B)&=\min(3500(A-B),[T(B)]_+,H(A,B)),\\
U(A,B)&=\min\{539[28r-48-2A-2B]_+,\\
&\qquad561[27r-39-2A-B]_+,561[27r-39-A-2B]_+\},\\
F(A,B)&=44000(A-B)+4KZ(A,B),\\
\Phi(A,B)&=\min(F(A,B),4KU(A,B)).
\end{aligned}
$$
Se prolonga por $\Phi(A,B)=-\Phi(B,A)$ para $A<B$. Las dos pendientes de $T$ cambian en $B=12r/5$. El término $44000(A-B)$ paga exactamente la corrección $-44000v$ del cambio de estado. Para $A\ge B$,
$$0\le\Phi(A,B)\le(44000+14000K)(A-B).$$
Si $M=\min(28r-18-2A-2B,27r-9-A-B-\max(A,B))$, entonces
$$|\Phi(A,B)|\le11000r[M-30]_+$$
porque $4K\cdot561\le11000r$. Esto cabe en ambas reservas de `Mixed`.

## Pasos de suma a lo sumo 27

En esta sección $p,w\ge3$. Las dos desigualdades de pareja de los contactos dan, para $J=2rq-y=x+z+(2q-27)r+9-q$,
$$0\le J,\qquad qx\le pJ,\qquad qz\le wJ,\qquad q(x+z)\le(p+w)J.$$
Por `Seams.minimum_cap`, $14\le q\le21+m$. Con $s=27+m-q$ se puede sustituir $p+w$ por $s$ y cada lateral por $s-3$ en estas cotas. Para ambos cortes y en ambas orientaciones se deduce
$$A\le10r,\quad 36A-73B\le180r+300,\quad40A-120B\le200r+300,\quad A+B\le13r-15.$$
Son las desigualdades lineales de `E612.Flank.region` al fijar $14\le q\le21$. Para $A\ge B$ implican $U\ge Z+40000$ comparando cada término de $U$ con $H+40000$ en el sector. Dado que $4K\cdot40000\ge44000\cdot10r$, queda $\Phi=F$. Si $m=0$, las tres entradas del mínimo de $Z$ decrecen en sentido amplio, pues $v\ge0,\ \beta>0$ y $62\alpha\le171\beta$. Si se cruza la diagonal, el cambio de signo del término $Z$ también es favorable.

Para $m=-k<0$, las mismas cotas refinadas, junto con la cota de centro de `Seams.peak`, dan
$$62A-79B\le245r,\qquad62A+21B\le485r,\qquad3(A+B)\le25r.$$
Así, en la orientación $A\ge B$ se tiene $T(B)>0$, $H\ge T$ y basta $Z=\min(3500(A-B),T(B))$. Se necesita una caída de al menos $11000k$. La parte lineal cae $3500v\ge11000k$ porque $k\le7$ y $q\ge14$. Si está activa al comienzo, eso basta. Si no, usamos las siguientes implicaciones de las parejas.

* Para $k\ge3$ ya se tiene $3500(x-L)\le T(L)$ mediante $p+w\le24-q,\ p\le21-q,\ 14\le q\le18$.
* Para $k=2$, si $3500(x-L)>T(L)$, entonces $\beta\ge8$ y $5z\le12r$. La pendiente de magnitud 2750 paga $22000$.
* Para $k=1$ se tiene $\beta\ge7$, o bien $\beta\ge5$ y $5z\le12r$. Basta $7\cdot1650$ o $5\cdot2750$.

Las deducciones se dan en `E612.Flank.linear`, `deep` y `once` con desigualdades enteras. En la segunda se separan $14\le q\le19$ y, en los casos intermedios, $3\le p\le22-q$ usando también $qz\le wJ$. Estas divisiones simbólicas no usan una lista de rangos o de ventanas. Si el paso atraviesa la diagonal, las dos distancias a ella son a lo sumo $v\le40$. En ese intervalo domina la rama lineal del mínimo puesto que para $A\ge B$ se tiene $T(B)\ge605r$. La inversión del paso intercambia los dos lados y conserva el coste. Así termina (1) para $m\le0$.

## Pasos de suma al menos 28

En este caso $q\ge7$. Para $m=1$ se tiene $q\ge12$ y se usa $p,w\ge3$. Para $m=2,3$ se tiene $q\ge11$ sin hipótesis lateral, pues $7\le q\le10$ es incompatible con $q(x+z)\le(30-q)J$ y $x+z\le14r+q-11$. En adelante basta $p,w\ge1$. Las entradas de $Z$ aumentan a lo sumo
$$-3500v,\qquad\max(0,-2750\beta,-1650\beta),\qquad11[62\alpha-171\beta]_+,$$
respectivamente. Cada cota es a lo sumo $11000m$. El aumento de $U$ está acotado por
$$D_*=\max(0,1078(p-w),561(q-2w+p),561(2p-w-q)).$$
Se cumplen $D_*\le11000m$ y $11000v\le1499(11000m-D_*)$ por las cotas anteriores y $p+q+w=27+m$. Al ser $K\ge1499$, tanto $F$ como $4KU$ satisfacen (1), luego también su mínimo en el mismo sector. Para el cruce de negativo a positivo se aplica la cota por $(44000+14000K)|A-B|$ y $-3500v\le11000m$. En sentido inverso basta $c\ge0$. Las comparaciones lineales y su multiplicación por $K$ se separan en `E612.Flank.upCost` y `finish`.

## Cierre cíclico y control del alcance

El precio $f=-\Phi/11000$ cumple `Charges.limit` y $f(x,L)-f(R,z)\le12c$. El montaje previo `Ledger.pay` aplica la transferencia en los pasos de dos marcas y las reservas en los de una marca. `Ledger.cover` suma los cuatro posibles cargos sobre cada arista y comprueba que no exceden su valor. `Cycle.all` rota las sumas sin suponer que $3$ divide a $n$. El precio se cancela entre principio y fin. La suma de los dos medios cargos por vértice es $2(1+1/r)(u_i-a_i/r)$, cuya suma sobre el periodo es
$$2(1+1/r)(3-1/r)\bigg(\sum_i a_i-9rn\bigg)\ge0.$$
`ThirdClose` conecta los contactos originales con esa suma. Las pruebas de los empalmes y la vuelta completa están incluidas.

Para $r=500$, la palabra
$$ (363,6300,6843,360,6289,13491,13491)$$
satisface todos los contactos. Su primer paso marcado tiene $(p,q,w)=(15,12,1)$, exceso de suma $m=1$ y margen en (1), lado derecho menos lado izquierdo, de $-18489900$. La palabra tiene superávit global $15637$. Esto refuta extender **esta función** a todos los pasos. En cambio $(89,100,13305,100,89,13491,13491)$ da igualdad con $(3,14,3)$. Son controles enteros auxiliares en `controls16.py`.

Permanece abierta aquí la eliminación de los laterales 1 y 2 en las sumas hasta 28 y la extensión de este razonamiento a $16\le r<500$. La quinta nota daba otro método híbrido general desde 700. No se emplea su triangulación. Tampoco se infiere monotonía en $t$.

## Reproducción

Con Lean 4.37.1, Python 3 y un entorno de shell POSIX, ejecutar desde el directorio descomprimido

```sh
sha256sum -c SHA256SUMS
sh reproduce16.sh
```

Se recompilan en un directorio temporal once módulos previos y seis nuevos, más `Audit16.lean`. Las 26 consultas de axiomas de los lemas nuevos devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. Se cotejan además las salidas de los controles independientes. No se lanza la compilación de la equivalencia de grafos.
