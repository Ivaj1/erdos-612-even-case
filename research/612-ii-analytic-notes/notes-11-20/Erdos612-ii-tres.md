# Erdős 612(ii) · El tercer multiplicador en todos los rangos

**Ivaj · Duodécima nota analítica · Borrador para revisión.** Investigación, redacción y verificación asistidas por IA. Se usan la reducción escalar de Ivaj y los lemas de descarga y de suma de las notas sexta a octava. La construcción siguiente elimina la restricción de rango del argumento anterior para tres.

## Teorema

Sea $r\ge2$ entero y $t\in\{1,2,3\}$. Toda palabra cíclica de anchuras enteras positivas $a_i$, de periodo $n>0$, que satisface
$$
 d=t(3r-1),\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le 2r,
 \qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i
$$
cumple $\sum_i a_i\ge rtn$. Aquí $[x]_+=\max(0,x)$. La palabra constante $a_i=rt$ da igualdad. Para $t=3$, $r\ge4$ bastan en lugar de los contactos las desigualdades de parejas
$$ qx+py\le 2rpq\tag{1} $$
para anchuras vecinas $x,y$ con excesos $p,q$. En efecto, si $p\le q$ se suman las desigualdades $x\le k_x p$ y $x+y\le k_xp+(2r-k_x)q$ con pesos $q-p$ y $p$. Si $p>q$ se cambia la orientación.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Se obtiene así la cota de diámetro en esos multiplicadores. Las pruebas para uno y dos se importan de `Twos.small`. El resultado nuevo es `E612.Triad.three`, incorporado a `E612.Triad.atMostThree`. La prueba usa un potencial explícito y desigualdades elementales, sin calcular precios a partir de una tabla. La nota deja abierta la clasificación analítica completa, incluido el multiplicador nueve.

## 1. Qué se transporta entre cortes

En adelante $t=3$, $d=9r-3$. Supongamos primero $r\ge4$. Se marca un corte $(A,B)=(a_{i+1},a_i)$ cuando $2(A+B)<d$. Dos marcas no pueden distar uno o dos porque entonces alguna terna de anchuras sumaría menos que $d$. Para $A\ge B$ ponemos
$$
\begin{aligned}
 R_0(A,B)&=r[9r-15-2(A+B)]_+,\\
 W(A,B)&=4(A-B)+r[4r-8-A-2B]_+,\\
 \Phi(A,B)&=\min\{(3r+4)(A-B),W(A,B),R_0(A,B)\}.
\end{aligned}
$$
Extendemos $\Phi$ por antisimetría. En particular $|\Phi|\le R_0$. En cinco capas $L,x,y,z,R$ los excesos centrales $p,q,w$ dan
$$
 x+y+z=d+q,\quad R=x-a,\quad L=z-b,\qquad
 a=q-w,\quad b=q-p,\quad m=p+q+w-9.
$$
La variación de la diferencia al ir de $(x,L)$ a $(R,z)$ es $-v$, con $v=a+b=3(q-3)-m$. Si los dos cortes están marcados, demostraremos
$$
 \Phi(R,z)-\Phi(x,L)\le12(rm+3-q).\tag{2}
$$

### Pasos con $m\le0$

Sea $H=2rq-y=x+z+(2q-9)r+3-q$. Por (1), $qx\le pH$ y $qz\le wH$. Así $H>0$. La marca izquierda implica $y>d/2+p$, luego $q\ge3$. Si $q=3$ o $4$ se contradicen $q(x+z)\le (9-q)H$ y $x+z<d/2+q-p$. Por tanto $5\le q\le7$. En este intervalo la primera de esas desigualdades da $x+z\le4r-8$ al sustituir $H$. Si $m<0$ se tiene $q=5$ o $6$ y se pueden usar a la vez
$$
 q(x+z)\le(8-q)H,\qquad q\max(x,z)\le (7-q)H.
$$
Resulta $\max(x,z)\le r-2$. Como $a,b>0$, en ambos cortes están activas las ramas de pendiente $3r+4$. Para verlo, al ordenar $A\ge B$ se tiene $4A-B\le4r-8$ y $9r-15-2(A+B)\ge4(A-B)$. El margen en (2) es exactamente $9r(q+m-3)-4m$, pues $q+m\ge3$.

Si $m=0$, entonces $a,b\ge2$ y $a\le2b,\ b\le2a$. Ambos cortes cumplen $A+B\le4r-10$. En esta zona $W\le R_0$ para $A\ge B$. Si $4r-8-A-2B\ge0$, la diferencia de argumentos de los corchetes vale $5r-7-A\ge r+4$. En caso contrario el argumento de la reserva es al menos $r+5$. Basta $4(A-B)\le16r-48\le r(r+4)$. Ahora $\Phi-4(A-B)$ no crece en el paso. En el semiplano positivo es el mínimo de $3r(A-B)$ y $r[4r-8-A-2B]_+$, ambos no crecientes. En el negativo se refleja el paso y se invierte el tiempo. En un cruce pasa de un valor no negativo a uno no positivo. Esto da (2) porque $-4v=12(3-q)$.

### Pasos con $m\ge1$

Para la orientación positiva los incrementos de las tres expresiones antes de tomar el mínimo están acotados por
$$
 -(3r+4)v,\qquad -4v+r[2p-q-w]_+,\qquad 2r[p-w]_+.
$$
El paso reflejado cubre la otra orientación. Si la diferencia pasa de negativa a positiva se usa la primera cota para toda la variación. Para el cruce inverso basta que $rm+3-q\ge0$.

He aquí detalles de las cotas. Se tiene $q\ge3$, $q\le m+7$, $[2p-q-w]_+\le2m+6$ y $2[p-w]_+\le2m+8$. Para la primera rama basta $v\ge-m$. Para la segunda basta $r(12m-[2p-q-w]_+)\ge4m$. Para la tercera y la no negatividad del coste basta
$$ r(12m-2[p-w]_+)\ge12(q-3). $$
Si $p>w$ se puede usar $p-w\le m+7-q$, con $q\le m+6$. Si $p\le w$ basta $rm\ge q-3$. De aquí salen ambas cotas para $r\ge5$ o $m\ge2$. Para $r=4,\ m=1$, $q\ge7,\ w=1$ es imposible por $qz\le wH$, $z\ge1+q-p$ y la primera marca. Esto excluye también $q=8$. El caso restante que requiere cuidado es $(p,q,w)=(3,6,1)$. Entonces $z\ge4$, $6z\le H=x+z+9$ y $R+z=x+z-5\ge10$. De ello se obtiene la cota directa $R_0(R,z)\le4$ frente a un coste de 12. Esto prueba (2). Véanse `ThreeCosts`, `ThreeRise` y `ThreeCalm`.

## 2. Entrada y salida

Escribamos $e=1/r$, $X=x/r$, $Y=y/r$, $Z=z/r$, $g=1-X/p$, $h=Y/q-1$, $B=1-Z/w$ y $\nu=Y-9/2+3e/2$. Para una arista de $x$ hacia $y$ se asigna a $x$ la contribución
$$
 H_{xy}=pg^2+(2X+2Y-9+3e)g .
$$
Sea $E_{xy}=H_{xy}+H_{yx}$ y $U_x=2(1+e)(p-X)$. Por la identidad de las ternas $H_{xL}+H_{xy}=U_x$. Las aristas sin marca tienen $E_{xy}\ge0$, por (1) y $g-h\ge0$.

Supongamos que solo está marcada la salida $(R,z)$ y pongamos $\rho=(1+e)e/6$. El presupuesto que utilizaremos es
$$
\begin{aligned}
 J&=E_{xy}/2+H_{yz}+U_z\\
  &=pg^2/2+(X+\nu)(g-h)+(3q/2+2w)h^2-2(\nu-we)h+2w(1+e+h)(B-h).
\end{aligned}
$$
La última igualdad es algebraica. Se tiene
$$
 we<\nu\le pe,\quad -1\le h\le\min(g,B)\le1,\quad
 X+Y\le9+(q-4)e,\quad Y\le9+(q-5)e,\quad X+2\nu\le Y+(q-1)e .
$$
Además, $9r-15-2(R+z)=2y-d-2w-12\le 2(p-7)$. Se probará
$$
 J\ge 0,\qquad J\ge 5(p-7)/12\ \text{si }p\ge8.
$$
Esto implica $J\ge\rho R_0(R,z)$ porque $(1+e)/3\le5/12$. La entrada opuesta se obtiene por reflexión.

* Si $h\le0$ se tiene $q\ge5$. Para la segunda desigualdad basta $pg^2/2+3qh^2/2$. Usando $(5g-3)^2,(5h+1)^2\ge0$ resulta la cota inferior $21p/50+27q/50-3(X+Y)/5$, que alcanza $5(p-7)/12$.
* Si $h>0$ y $q\le4$, entonces $\nu\le qh$ y $4w\ge q$. Basta $pg^2/2$, y si $p\ge8$ se usa $(5g-3)^2\ge0$ junto con $X\le9-Y\le 9/2+3e/2$.
* Si $h>0$ y $q\ge5$, la integridad da $y\ge rq+1$, $X\le4$ y $2p\ge r+5$, así que $p\ge5$. Para $p=5$ se tiene $h\le3/40$, $g\ge1/5$ y $\nu-we\le1$. Basta $1/10+19h^2/2-2h\ge0$ en este intervalo. Para $6\le p\le7$, $g\ge1/3$ y $\nu-we\le3/2$, así que basta $1/3+19h^2/2-3h\ge0$.
* En el mismo caso con $p\ge8$, $pg^2/2+Xg=p/2-X^2/(2p)\ge p/2-1$. El resto cuesta a lo sumo
$$
 (q+(q-3)e)h-(q/2+2)h^2\le51/20.
$$
En efecto, se descartan $\nu(g-h)$ y el último sumando de $J$, y se usa $X+2\nu\le Y+(q-1)e$. Si $q\le6$ el coste queda acotado por $27h/4-5h^2$. Para $q\ge7$ se usa $qh\le5/2-3(q-7)/4$, $h\le1$ y $h-11h^2/2\le1/22$. Se concluye porque $p/2-1-51/20\ge5(p-7)/12$.

Estas son las identidades y cotas de `ThreeSquare`, `ThreeValue`, `ThreeShape` y `ThreeEdge`.

## 3. Empalme en un ciclo arbitrario

En el corte $i$ ponemos $P_i=-\rho\Phi(a_{i+1},a_i)$ si hay marca y cero en caso contrario. Para pagar $P_i-P_{i+3}$ se toman las siguientes contribuciones de las aristas consecutivas $Lx,xy,yz,zR$.

* Dos marcas consumen $H_{xL}, E_{xy}, E_{yz}, H_{zR}$. Su suma es $U_x+U_y+U_z=12\rho(rm+3-q)$ y (2) basta.
* Solo marca final consume $0, E_{xy}/2, E_{yz}, H_{zR}$. Su suma es $J$, suficiente por la sección 2.
* Solo marca inicial consume $H_{xL}, E_{xy}, E_{yz}/2,0$ por simetría.
* Sin marcas el coste es cero.

Una arista marcada da exactamente sus dos contribuciones orientadas. Para una arista sin marca, las marcas a distancia uno pueden consumirla entera. Entonces la separación entre marcas y la regla de dos marcas impiden cualquier otro cobro. Cuando no hay tal marca, las dos situadas a distancia dos pueden consumir como máximo media arista cada una. El remanente es no negativo. Se cuentan posiciones con multiplicidad cíclica, incluso en periodos cortos. Sumando y telescopando se obtiene
$$
 0\le \sum E_{xy}=\sum U_x=2(1+e)(3-e)\left(\sum a_i-3rn\right).
$$
La verificación de toda la suma se encuentra en `ThreeLedger` y `ThreeCycle`.

## 4. Rangos dos y tres

Para $r=2,3$ usamos el lema anterior `Discharge.external`, incluido en el paquete. En sus hipótesis de contactos completos se tiene
$$
 (3r-1)(3rn-\sum a_i)\le
 \sum_{y>rq,\ p+w\le q}(x+y+z-r(p+q+w)).
$$
Se ha descartado un crédito no negativo tras dividir por un factor estrictamente positivo. Mostraremos que cada sumando es no positivo.

Póngase $s=x+z$, $P=p+w$, $H=2rq-y$. Por las parejas $qs\le PH\le qH$, luego $s\le H$ y $q\ge5$. Las dos capas externas tienen anchura positiva, así que $s\ge2q+2-P$. Por $y\ge rq+1$ se deduce $(r+1)q\le9r-6+P$. Un cargo positivo exigiría $q-3>r(P+q-9)$. Para $r=2$ queda únicamente $q=5$ y $P\le4$, imposible porque $H=s$. Para $r=3$ quedan $q=5,\ P\le4$ o $q=6,\ P\le3$. En el primero $5s\le4(s+1)$ contradice $s\ge8$. En el segundo $6s\le3(s+6)$ contradice $s\ge11$. Véanse `ThreeShort` y `ThreeComplete`.

## 5. Reproducción

Desde la carpeta descomprimida, con Lean 4.37.1, Python 3 y una terminal POSIX, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce13.sh
```

Se compilan veinte módulos con `Std` y las fuentes adjuntas. `ThreeTools` reúne solamente los lemas de aritmética racional y sumas que se usan de `Endpoint` y `Cycle` de notas anteriores. No se debe importar simultáneamente con esos originales. `Audit13.lean` imprime las firmas principales y consulta los axiomas de 46 teoremas, que usan solo `propext`, `Classical.choice` y `Quot.sound`. No se recompila la reducción de grafos. Las familias de control de `controls13.py` comprueban las condiciones, los pagos y las rotaciones con aritmética racional, incluidos pasos de sumas 7, 8 y 9. La prueba general es independiente de los ejemplos.

El uso de $9=3t$, el umbral entero $q\ge5$ y el límite $x,z\le r-2$ para sumas menores que nueve son específicos de este multiplicador. En particular no se deduce monotonía en $t$ ni se resuelve el caso de $t=10,\ r=12$.
