# Erdős 612(ii) · El cuarto multiplicador en todos los rangos

**Ivaj · Decimotercera nota analítica · Borrador para revisión.** Investigación, redacción y verificación asistidas por IA. Se mantienen la reducción escalar, el lema de descarga de las notas anteriores de Ivaj y el reparto de aristas de la duodécima nota, incluida en el archivo. El cambio principal es que se trunca por separado la contribución de cada anchura en los pasos con pérdida.

## Resultado

Bajo las condiciones escalares de la nota duodécima, para todo entero $r\ge2$ y $t=4$ se tiene $\sum_i a_i\ge4rn$. En consecuencia
$$
\boxed{\quad r\ge2,\quad1\le t\le4\quad\Longrightarrow\quad\sum_i a_i\ge rtn.\quad}
$$
El teorema `E612.Quartet.joined` comprende los cuatro multiplicadores y todos los periodos positivos, sin hipótesis sobre qué empalmes aparecen. Para $r\ge5,\ t=4$ bastan las parejas. En los tres rangos restantes la demostración aprovecha los contactos completos.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Recordemos las condiciones. Las anchuras enteras positivas son periódicas de periodo $n>0$ y para $d=t(3r-1)$ se tiene
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\quad k_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Aquí $[x]_+=\max(0,x)$. En una ventana $L,x,y,z,R$ con excesos $p,q,w$ en las tres capas centrales se sigue $qx+py\le2rpq$ y $qz+wy\le2rqw$.

## 1. Fórmula de transporte para $r\ge5$

Ponemos $d=12r-4$ y marcamos $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. Sean
$$
 c=\min(r-1,2r-8),\qquad
 G=\begin{cases}
 0&r=5,\\
 3r&6\le r\le8,\\
 6r-10&r\ge9.
 \end{cases}
$$
Para $A\ge B$ se elige el potencial
$$
\begin{aligned}
 V(A,B)&=c[12r-18-2(A+B)]_+,\\
 Z(A,B)&=\min\{3(A-B),[4r-6-3B]_+,[G-A-2B]_+\},\\
 \Phi(A,B)&=\min\{4(A-B)+rZ(A,B),V(A,B)\}.
\end{aligned}
$$
Se extiende $\Phi$ por antisimetría. Así $|\Phi|\le V$. Definimos
$$
 m=p+q+w-12,\quad a=q-w,\quad b=q-p,\quad v=a+b=3(q-4)-m.
$$
Entonces $R=x-a$, $L=z-b$. Si ambas parejas de corte $(x,L),(R,z)$ están marcadas, probaremos
$$
 \Phi(R,z)-\Phi(x,L)\le12(rm+4-q).\tag{1}
$$

### Geometría

Pongamos $s=x+z$, $H=2rq-y=s+(2q-12)r+4-q$. Se tiene
$$
 0<H,\quad qx\le pH,\quad qz\le wH,\quad s<6r-2+q-\max(p,w),
 \quad x\ge1+q-w,\quad z\ge1+q-p.
$$
En particular $y>6r-2+\max(p,w)$ y $q\ge4$. Para $m\le1$, $q=4$ queda excluido por $qs\le9H$. Si $m\le0$, los valores $q=5,6$ quedan excluidos por $qs\le(12-q)H$. Para $m\le0$ se tiene, con $P=12+m-q$,
$$
 s\le\frac{P((2q-12)r+4-q)}{q-P},\qquad
 \max(x,z)\le\frac{(P-1)((2q-12)r+4-q)}{q-P}.
$$
Usando $7\le q\le10+m$ resultan las siguientes cotas, formalizadas en `QuadBounds.small`.

* Si $m\le0$, entonces $s\le5r-8$ y $\max(x,z)\le4r-6$.
* Si $m\le-1$, entonces $3s\le8r-12$ y $\max(x,z)\le2r-3$.
* Si $m\le-2$, entonces $3\max(x,z)\le4r-6$.

Para $m\le0$ se mejora la primera cota lateral a 10 si $r=5$ y a 17 si $r=6$. Para $q\ge8$ basta usar la cota de $s$ y la anchura mínima del otro lado. Para $q=7$ y $w\ge2$ se usa $p\le3$. Para $q=7$ y $w=1$ se usa $z\ge4,\ 7z\le H$ junto con $7x\le4H$. Se intercambian los lados para acotar $z$.

### Pérdidas y pasos de suma doce

Si $m\le0$, ambas parejas cumplen $A+B\le5r-11$ y en ellas el recorte por $V$ es innecesario. Para $r\ge9$, si el último corchete de $Z$ es positivo, basta
$$
 (r-1)(6r-8-A)-(6r-10-A-2B)-4(A-B)\ge (r-9)(2r-4).
$$
Se usó $A\le4r-6,\ B\ge1$. Cuando se anula el corchete basta $(r-1)(2r+4)\ge4(A-B)$. Para $r=5$ se tiene $Z=0$ y $A\le10$. Para $6\le r\le8$ basta sustituir $G=3r$ y las cotas anteriores en $4(A-B)+r[3r-A-2B]_+\le V$. Véase `QuadTent.clear`.

Cuando $m=0$, $a,b\ge3$ y $a\le2b,\ b\le2a$. En particular los tres términos de $Z$ no crecen mientras la diferencia sea positiva. Si se cruza el cero se utiliza el signo de $\Phi-4(A-B)$ en cada extremo. En el semiplano negativo se refleja. Se obtiene (1) porque $-4v=12(4-q)$.

Cuando $m<0$ y $r\ge9$ se da una simplificación. En ambos cortes
$$
 \Phi(A,B)=4(A-B)+r\big(C(A)-C(B)\big),\qquad C(u)=\min(3u,4r-6).\tag{2}
$$
Para verlo se ordenan las anchuras. La menor cumple $3B\le4r-6$, y $A-B\le2r-4$ hace que el último corchete de $Z$ sea al menos el segundo. La caída de la parte truncada es
$$
 C(x)-C(R)+C(z)-C(L)\ge -12m.
$$
Si $m\le-2$ los cuatro argumentos están por debajo del truncamiento, y $3v\ge-12m$. Para $m=-1$ al menos una de $x,z$ no supera el umbral, por la cota de $s$. En ese lado se ganan como mínimo $3\min(a,b)\ge12$ unidades. El otro término es no negativo.

Para $r\le8$ y $m<0$ se fuerzan $q=7,\ p=w=2$ y $6\le x,z\le (4r-6)/3$. En efecto, $7\le q\le9$ y si $p=1$ o $w=1$, la cota individual $qx\le H$ o $qz\le H$ contradice los mínimos impuestos por $R,L$. Por tanto $r\ge6$ y el paso cruza de diferencia positiva a negativa. La suma $Z(x,L)+Z(z,R)$ es al menos 12 por sustitución de esas cotas en los tres términos. Esto completa (1) para $m\le0$.

### Superávits

Para $m\ge1$ se usa la cota
$$
 c[2(p-w)]_+\le12(rm+4-q).
$$
Si $r\ge7$ basta $[2(p-w)]_+\le12m$ y $6[2(p-w)]_++12(q-4)\le84m$. Se siguen de $p+w=12+m-q$, $q\ge4$ y $q\ge5$ si $m=1$. Para $r=5,6$ se sustituye $c=2r-8$ en la cota. Si $m=1$ se usa además que $q\le8$ o $q=9,\ p=w$. Esta restricción se obtiene de las parejas y $x\ge1+q-w,\ z\ge1+q-p$ con $p+w=13-q\le4$ para $q\ge9$.

El incremento de la reserva no supera el miembro izquierdo. Para la otra rama los incrementos de los tres términos de $Z$ están acotados por $-3v$, $[3(p-q)]_+$ y $[2p-q-w]_+$, todos a lo sumo $8m$. Basta $-4v+8rm\le12(rm+4-q)$. Si se pasa de diferencia negativa a positiva se usa $\Phi(A,B)\le(3r+4)(A-B)$ en la orientación positiva y la cota reflejada al inicio. El cruce contrario cuesta a lo sumo cero. Por reflexión se cubre también el semiplano negativo. Esto termina (1), en `QuadDown` y `QuadUp`.

## 2. Reserva entre tramos y cierre cíclico

Usamos la misma identidad de la duodécima nota, con $e=1/r$, $X=x/r,\ Y=y/r,\ Z'=z/r$, $g=1-X/p,\ h=Y/q-1,\ B=1-Z'/w$ y $\nu=Y-6+2e$. Escribimos
$$
 H_{xy}=pg^2+(2X+2Y-12+4e)g,\qquad E_{xy}=H_{xy}+H_{yx},\qquad U_x=2(1+e)(p-X).
$$
Las parejas sin marca cumplen $E_{xy}\ge0$ y $H_{xL}+H_{xy}=U_x$. Si solo está marcada la salida, la cantidad asignada es
$$
 J=E_{xy}/2+H_{yz}+U_z
 = pg^2/2+(X+\nu)(g-h)+(3q/2+2w)h^2-2(\nu-we)h+2w(1+e+h)(B-h).
$$
Se tiene
$$
 -1\le h\le\min(g,B)\le1,\quad we<\nu\le pe,\quad
 X+Y\le12+(q-5)e,\quad Y\le12+(q-6)e.
$$
El factor que convierte el potencial en pago es $\rho=(1+e)e/6$. Como $12r-18-2(R+z)\le2(p-8)$ y $\rho c\le1/6$, basta
$$
 J\ge0,\qquad J\ge(p-8)/3\quad\text{si }p\ge9.\tag{3}
$$

* Si $h\le0$ se tiene $q\ge6$ y cada sumando es no negativo. Se usa $pg^2/2+X(g-h)\ge p/2-X(1+h)/2$. Para $h\ge-4/5$ tenemos $X\le31/5-6h$ y $X(1+h)\le31/5$. Para $h<-4/5$ tenemos $X\le12+q/5$, $1+h<1/5$ y el término $3qh^2/2$ compensa la parte lineal en $q$.
* Si $h>0,\ q\le5$, entonces $\nu-we\le qh-1/2$, de donde $J\ge pg^2/2$. Además $X\le31/5$ y se utiliza la tangente $pg^2/2\ge (6751/20000)p-43X/100$ obtenida de $(100g-43)^2\ge0$.
* Si $h>0,\ q=6$, entonces $X\le31/5-6h$ y $(3q/2+2w)h^2-2(\nu-we)h\ge-h^2-2eh$. Para $p\ge9$ la tangente anterior paga esta pérdida. Si $w\ge2$ basta la no negatividad inmediata en la fórmula original. Cuando $w=1$ se tiene $X+Z'=6+2e-6h$ y $X+Z'\le(p+1)(1-h)$, luego $p\ge6$. Si $h\ge e$, basta $pg^2/2\ge3h^2$. Para $0<h<e$ y $Z'\ge7/10$ se tiene $g\ge h+1/20$ y basta $3(h+1/20)^2\ge h^2+2eh$. Si $Z'<7/10$, el último sumando de $J$ supera $1/5$, que cubre $h^2+2eh\le3/25$.
* Si $h>0,\ q\ge7$, la integridad de $y$ da $p\ge(q-6)r+3\ge5q-27$. Se aplican $pg^2/2\ge21p/50-3X/5$ y $X\le11-4q/5-qh$. Resulta
$$
 J-(p-8)/3\ge
 13p/150+12q/25-59/15-(7q/5-58/5)h-(q/2-2)h^2.
$$
Para $q=7$ basta $0<h\le1$. Para $q\ge8$, $Y\le12+(q-6)e$ da $h\le11/20$ y $q\le13$. Los dos últimos términos cuestan a lo sumo $(67q-508)11/800$. Sustituyendo $p\ge5q-27$ se obtiene (3).

Los argumentos están en `QuadPrice`, `QuadShape` y `QuadEdge`. La asignación de aristas es exactamente la de la sección 3 de la nota duodécima con el nuevo potencial. El pago es la diferencia de $-\rho\Phi$ entre cortes a distancia tres, poniendo cero en los cortes sin marca. Las dos marcas usan las dos aristas interiores y las contribuciones interiores de las dos extremas. Una sola usa $J$ o su reflejo. Ninguna consume nada si faltan ambas. El lema `QuadLedger.cover` descarta cualquier uso doble, incluidas las uniones a través del fin de periodo. Por `QuadCycle` resulta
$$
 0\le\sum E_{xy}=2(1+e)(3-e)\left(\sum a_i-4rn\right).
$$

## 3. Rangos $2\le r\le4$

Como en la sección 4 de la duodécima nota, `Discharge.external` reduce estos rangos a excluir cargos positivos para $y>rq,\ P=p+w\le q$. En tal caso $s=x+z$ satisface
$$
 2q+2-P\le s,\quad qs\le PH\le qH,\quad
 (r+1)q\le12r-7+P,\quad q-4>r(P+q-12).
$$
La última desigualdad expresa precisamente un cargo positivo. Como $s\le H$ se tiene $q\ge7$.

Para $r=2$ se fuerza $q=7,\ P\le6$, mientras $H=s+1$ obliga a $s\le6$. Para $r=3$ se tiene $q=7$ u 8 y $P\le5$. Con 7 se obtiene $s\le15/2$. Con 8 las cotas dan $s=13,\ P=5,\ H=21$, imposible por $8x\le21p,\ 8z\le21w$ con $p,w$ enteros positivos de suma cinco.

Para $r=4$, $q\in\{7,8,9\}$. Con 8 o 9, $P\le4$, y $s\le12$ o $s\le76/5$ respectivamente. Con 7 se tiene $P\le5,\ s\le12,\ H\le17$. En el lado de exceso menor, digamos $p\le2$, se tendría $3+p\le x\le17p/7$, imposible. Esto concluye la prueba en `QuadShort` y `QuadComplete`.

## 4. Reproducción y alcance

Con Lean 4.37.1, Python 3 y una terminal POSIX, desde la carpeta descomprimida, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce14.sh
```

Se incluyen las fuentes y el texto de la nota duodécima. Se compilan 31 módulos en total. Las 42 consultas de `Audit14.lean` y las 46 de `Audit13.lean` solo usan `propext`, `Classical.choice` y `Quot.sound`. Los controles racionales independientes de `controls14.py` incluyen pasos con pérdidas de una, dos y tres unidades, sus reflejos, rotaciones y el periodo constante. El argumento general usa desigualdades simbólicas. Los desgloses cortos en valores enteros provienen de los límites demostrados de $q$ o $r$ y no requieren datos de certificados.

La clasificación analítica para todos los multiplicadores sigue abierta en este trabajo. No se infiere monotonía en $t$. En particular, (2) funciona porque en todo paso de pérdida una de las dos anchuras conserva suficiente margen sin truncar. En el multiplicador nueve se necesita justificar de nuevo ese margen y la compatibilidad de la reserva con las ternas de suma 27 y 28.
