# Erdős 612(ii) · Una fórmula para $t=5$ desde $r=27$

**Ivaj · Nota XXII.** Investigación, redacción y verificación asistidas por IA. Se emplean la reducción escalar previa de Ivaj y el reparto de aristas de las notas XII y XIII. El potencial, la estimación en los extremos y su aplicación al quinto multiplicador se desarrollan aquí.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 22`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 22 --export nota-22` y entre en `nota-22`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Enunciado y ámbito

Para todo entero $r\ge27$ y cualquier palabra cíclica de periodo $n>0$ que cumpla las condiciones de contacto de $t=5$,
$$
 \boxed{\sum_{i=0}^{n-1} a_i\ge5rn.}
$$
El teorema formal es `E612.Quint.five`. La prueba intermedia `mean` solo exige las restricciones de parejas. La conclusión no presupone una cota sobre el periodo ni una forma de concatenar los pasos. El número 27 es un umbral suficiente de esta construcción. Esta nota no establece que sea óptimo ni cubre por sí sola $2\le r<27$. Tampoco resuelve el resto de la clasificación.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Aquí $d=15r-5$. Las anchuras $a_i$ y los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d$ son enteros positivos de periodo $n$. Con $k_i=\lceil a_i/u_i\rceil$ y $[s]_+=\max(0,s)$, los contactos son
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se sigue $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ por la reducción anterior, incluida como `HalfCore.fromChecks`.

## 1. Dos cortes marcados

Se marca el corte $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. Escribimos $L,x,y,z,R$ para cinco anchuras consecutivas y $p,q,w$ para los excesos de $x,y,z$. Se cumple
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad L=z-\beta,\quad
 \alpha=q-w,\quad\beta=q-p,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y).
$$
Sean $m=p+q+w-15$ y $v=\alpha+\beta=3(q-5)-m$. Para ambos cortes $(x,L),(R,z)$ marcados construiremos una función tal que
$$
 \Phi(R,z)-\Phi(x,L)\le96(rm+5-q).\tag{1}
$$
La parte lineal $32(A-B)$ ya da la variación $-32v=96(5-q)+32m$. La otra parte debe pagar la pérdida proporcional a $-m$ para $m<0$ y no puede crecer si $m=0$.

Definimos
$$
 F(U)=\min(36U,32U+r,24U+6r,16U+14r,6U+29r,39r),
$$
y para $A\ge B$,
$$
\begin{aligned}
 Z(A,B)&=\min(F(A)-F(B),[63r-8A-28B]_+),\\
 V(A,B)&=6(r-1)[15r-25-2(A+B)]_+,\\
 \Phi(A,B)&=\min(32(A-B)+rZ(A,B),V(A,B)).
\end{aligned}
$$
Extendemos $\Phi$ por antisimetría y usamos la misma fórmula de $V$ en ambos órdenes. Las pendientes decrecientes de $F$ reflejan los intervalos donde caben los dos laterales de una terna deficitaria. Por ejemplo, en el control $r=103$, $(p,q,w)=(4,8,2)$, $(x,z)=(200,100)$, la curva más simple $\min(36U,16U+15r,43r)$ solo aporta 64 de las 96 unidades exigidas a $F$. El nuevo tramo de pendiente 24 da exactamente 96. El control se realiza dentro de una palabra con todos los contactos.

### Geometría

Pongamos $s=x+z$, $H=2rq-y=s+(2q-15)r+5-q$. Se tiene $H>0$, $qs\le(p+w)H$ y $y>d/2+\max(p,w)$. Así $q\ge4$. Al sustituir en $qs\le(p+w)H$ la cota $p+w\le15+m-q$ y usar las marcas, se obtiene
$$
 m\le5\Rightarrow q\ge5,\qquad m\le3\Rightarrow q\ge6,\qquad
 m\le1\Rightarrow q\ge7,\qquad m\le0\Rightarrow q\ge8 .
$$
Para $m\le0$, se deduce
$$
 (q-p-w)x\le p((2q-15)r+5-q),\qquad
 (q-p-w)z\le w((2q-15)r+5-q).\tag{2}
$$
También $qx\le(14-q)(x+L+(2q-15)r+q-9)$ pues $p\le14-q$ y $H=x+L+(2q-15)r+5-p$. Para justificar esta última comparación, la función $P\mapsto P(x+L+(2q-15)r+5-P)$ es creciente hasta $14-q$ bajo nuestras hipótesis. Sustituyendo $8\le q\le13$ resultan
$$
 s\le7r-21,\quad x\le6r,\quad 4x-12L\le15r,\quad
 2\le\beta,\quad2\alpha\le7\beta
$$
y las cotas reflejadas. Véanse `low`, `caps` y `basic`.

Por tanto, en cada corte ordenado $A\ge B$ de uno de estos pasos, la reserva $V$ está por encima de $32(A-B)+rZ$. Si el último corchete de $Z$ es positivo, entonces $12(A+B)+Z\le78r-4B$. Al restar la cara de $V$ se obtiene al menos
$$
 r(12r-240+4B)-20A+44B+150
 \ \ge\ r(12r-315)+(4r-16)B+150\ge0.
$$
Si el corchete se anula basta $6(r-1)(r+17)\ge192r$. Como $R<x$ y $L<z$, las mismas cotas del lado correspondiente valen al ordenar los cortes.

### Pérdida

Para $k=-m>0$ se tiene $1\le k\le5$. Las siguientes implicaciones son la forma simbólica de (2) en `atMost`. Para comprobarlas se puede sustituir $p+w=15-k-q$ y $8\le q\le13-k$ en $x/r\le p(2q-15)/(q-p-w)$ y su reflejo. No se recorre ningún rango de $r$.

* Siempre $x\le3r$ y, o bien $4x\le7r$, o bien $4x+8z\le21r$.
* Si $k=1$ y $x>3r/2$, o bien $x,z\le5r/3$ con $q\ge10$, o bien se cumple alguna de $(z\le5r/8,\beta\ge3)$, $(z\le r,\beta\ge4)$, $(z\le3r/2,\beta\ge6)$.
* Si $k=2$ y $x>3r/2$, entonces $z\le5r/8,\ \beta\ge6$. Para $k=2,q=8$ se tiene $x\le r$ o $z\le5r/8$.
* Para $k\ge3$ se cumple $x\le r$, para $k\ge4$ se cumple $x\le5r/8$, y para $k=5$ se cumple $x\le r/4$.

Si $A\ge B$ en un corte de este paso, se tiene $A\le3r$ y $4A\le7r$ o $4A+8B\le21r$. De aquí $F(A)-F(B)\le[63r-8A-28B]_+$. En efecto, para $B\ge5r/3$ la diferencia es cero. En los otros intervalos se sustituye $F(A)\le39r$ y el tramo de $F(B)$ correspondiente. Por ejemplo, para $3r/2\le B<5r/3$ basta $8A+22B\le53r$, que se sigue de cualquiera de las dos alternativas. Así $\Phi(x,L)=32(x-L)+r(F(x)-F(L))$, incluso en orden inverso.

La pérdida de $F$ al retroceder desde $x$ hasta $R$ está acotada inferiormente por $\alpha$ veces la pendiente por la izquierda en $x$, e igualmente en $z$ con $\beta$. Las pendientes son $36,32,24,16,6,0$, con quiebres en $r/4,5r/8,r,3r/2,5r/3$. De las implicaciones anteriores resulta
$$
 F(x)-F(R)+F(z)-F(L)\ge96k.\tag{3}
$$
En detalle, para $k=1$ y ambos laterales hasta $3r/2$ basta $16v$. Si se supera ese límite basta $6v$ con $q\ge10$ o el pago de $\beta$ a la pendiente indicada, y simétricamente. Para $k=2$ basta $16v$ si $q\ge9$ y ambos laterales están hasta $3r/2$. Cuando uno supera ese nivel basta $32\beta$ o su reflejo. Si $q=8$ y ambos están hasta $3r/2$, $v=11$ y al menos uno aporta pendiente 24 o mayor con desplazamiento de al menos dos. Para $k=3,4,5$ sirven $24v,32v,36v$, respectivamente. Las desigualdades (3) y $-32v=96(5-q)-32k$ dan (1).

### Pago nulo y pago positivo

Si $m=0$, los dos términos del mínimo de $Z$ decrecen débilmente al pasar de $(x,L)$ a $(R,z)$ en el sector positivo, pues $8\alpha\le28\beta$. En el sector negativo se refleja el paso y en el cruce el signo solo puede disminuir. Basta pues la parte lineal.

Si $m\ge1$, las cotas inferiores de $q$ y $p,w\ge1$ dan
$$
 [R-x]_++[L-z]_+\le2m,\qquad 8\alpha-28\beta\le84m,\qquad
 [2(p-w)]_+\le14m,\quad26[2(p-w)]_+\le16(27m+5-q).
$$
La pendiente máxima 36 muestra que $Z$ aumenta a lo sumo $84m$ en el sector positivo. La cara crece pues a lo sumo $32(m+15-3q)+84rm\le96(rm+5-q)$. El incremento de $V$ también es admisible por las dos últimas desigualdades y $r\ge27$. Se pasa al mínimo y se refleja para el sector negativo. En el cruce que aumenta el signo, se usa $|\Phi(A,B)|\le(36r+32)|A-B|$ junto con $(R-z)-(x-L)=m+15-3q\le2m$. El otro cruce es inmediato porque $rm+5-q\ge0$. Esto completa (1), formalizada en `mainStep`.

## 2. Una marca y la reserva de extremos

Escribimos $e=1/r$, $X=ex,\ Y=ey,\ Z_0=ez$, $g=1-X/p$, $h=Y/q-1$, $B_0=1-Z_0/w$, $v_0=Y-15/2+5e/2$. La contribución de $x$ hacia un vecino $y$ y la suma de las dos contribuciones de $x$ son
$$
 H(x,p;y)=pg^2+(2(X+Y)-15+5e)g,\qquad U(x,p)=2(1+e)(p-X).
$$
La segunda identidad se deduce de $L+x+y=d+p$. El coste de la arista es $E(x,y)=H(x,p;y)+H(y,q;x)$, omitiendo los excesos en la notación. Cuando el corte no está marcado, la arista es no negativa porque $g-h\ge0$ por la pareja.

Supongamos ahora que $(x,L)$ no está marcado y $(R,z)$ sí. Tenemos
$$
 we\le v_0\le pe,\qquad -1\le h\le\min(g,B_0)\le1,
 \qquad X+Y\le15+(q-6)e.
$$
Tras sustituir $Z_0=w(1-B_0)$, la parte disponible para la entrada es
$$
\begin{aligned}
 J&=\tfrac12 E(x,y)+H(y,q;z)+U(z,w)\\
 &=\tfrac12pg^2+(X+v_0)(g-h)+(3q/2+2w)h^2
       -2(v_0-we)h+2w(1+e+h)(B_0-h).
\end{aligned}
$$
Demostramos $J\ge\max(0,(p-11)/4)$. La prueba exacta con números racionales es `E612.Quint.bound` en `QuintPrice.lean`.

1. Si $h\le0$, todos los sumandos son no negativos. Para $h\ge-1/2$ se tiene $q\ge8$ y $X\le71/10-8h$, de modo que $X(1+h)\le8$. Para obtener directamente el margen $p/2-4$ se utiliza la identidad exacta
$$
  pg^2/2+X(g-h)=p/2-X^2/(2p)-Xh\ \ge\ p/2-X(1+h)/2,
$$
por $X/p\le1-h$. Si $h<-1/2$, $X\le15+q/27$ y $(3q/2)h^2\ge3q/8$, lo que vuelve a dar $J\ge p/2-4$.
2. Si $h>0$ y $q\le6$, $v_0-we\le qh-1$. Por $h\le1$, $(3q/2+2w)h^2-2(v_0-we)h\ge0$. Para $p\ge11$ usamos también $pg^2/2\ge3p/8-X/2$ y $X\le15/2$.
3. Si $h>0,\ q\ge7,\ p\ge11$, se tiene $X\le8+e-7h$. Aplicamos la misma tangente y $2(v_0-we)h\le2peh\le 2(p-11)/27+22h/27$. Así $J\ge(p-11)/4$.
4. Si $h>0,\ p<11$, para $h\ge4e$ basta $pg^2/2\ge ph^2/2\ge2peh$. Para $h<4e$ queda cubierto $q\le6$. Si $q=7$ usamos $v_0-we\le7h-1/3$, por lo que basta $2h/3-3h^2/2\ge0$. El caso $q\ge8$ contradice $v_0\le pe$.

Con $\rho=(1+e)e/48$, la falta de marca de la izquierda implica $15r-25-2(R+z)\le2(p-11)$. Obtenemos
$$
 \rho V(R,z)=\tfrac{1-e^2}{8}[15r-25-2(R+z)]_+\le J.
$$
La salida se deduce invirtiendo el orden. Los dos extremos se tratan con la misma reserva.

## 3. Cierre sobre el ciclo

Asignamos $\rho\Phi$ al corte marcado y cero al resto. En cada ventana se acota el valor del corte final menos el inicial con el siguiente reparto.

* Si se marcan los dos cortes, se usan $H(x,p;L)$ y $H(z,w;R)$ más $E(x,y)$ y $E(y,z)$. La suma es $U(x,p)+U(y,q)+U(z,w)=96\rho(rm+5-q)$ y se aplica (1).
* Si solo se marca el final, se usa $J$, o sea, la mitad de $E(x,y)$, todo $E(y,z)$ y $H(z,w;R)$. Si se marca solo el inicio, se usa la misma regla reflejada.
* Si no hay marcas en los extremos, no se asigna coste.

Una marca excluye las dos posiciones siguientes por las identidades de las ternas y la positividad. En una arista marcada las dos contribuciones se toman una vez cada una. En una arista sin marca y adyacente a una marca se consume su coste entero una sola vez. Si la marca más próxima dista dos posiciones, se consume como máximo una mitad por cada lado. El coste sobrante de cualquier arista sin marca es no negativo. La comprobación conjunta `cover` incluye periodos cortos porque trabaja con la palabra desenrollada. Sumando, el potencial se cancela por la rotación de tres índices y
$$
 0\le\sum_i E(a_i,a_{i+1})=\sum_i U(a_i,u_i)
   =2(1+e)(3-e)\left(\sum_i a_i-5rn\right).
$$
Esto prueba el resultado para cualquier mezcla. En `QuintLedger` la variable de precio se define con signo opuesto, de modo que se resta el precio final al inicial.

## 4. Alcance y reproducción

La prueba nueva va desde las condiciones escalares de contactos hasta el cierre periódico. La equivalencia con el problema de grafos se importa como resultado matemático previo. El archivo no recompila el desarrollo global. El paquete contiene dos módulos auxiliares de notas previas y diez módulos `Quint`. Las 42 consultas de axiomas de `Audit23.lean` indican únicamente `propext`, `Classical.choice` y `Quot.sound`. Los ejemplos de Python no son hipótesis de los teoremas.

Una limitación concreta del diseño aparece para $r=24$ en la ventana $(1,91,268,5,83)$ con $(p,q,w)=(5,9,1)$. Las parejas se satisfacen, ambas marcas están presentes y el valor de la cara en $(91,1)$ rebasa $V$ en 186. Por tanto, la prueba de que la reserva no interviene en pasos neutros exige una modificación para bajar el rango. Esto no contradice el enunciado buscado en esos rangos.

Para reproducir, descomprimir y ejecutar desde la carpeta extraída, con Lean 4.37.1 y Python 3 disponibles.

```sh
sha256sum -c SHA256SUMS
sh reproduce23.sh
```

El guion recompila los doce módulos en un directorio temporal, consulta los axiomas y compara la salida con `audit23.txt`. Después compara los ejemplos con `examples23.txt`. Solo se usan las bibliotecas estándar.
