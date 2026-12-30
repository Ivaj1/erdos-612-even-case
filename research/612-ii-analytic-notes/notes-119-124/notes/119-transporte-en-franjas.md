# Erdős 612(ii) · Transporte en dos franjas y cruces en nueve

**Ivaj · Nota CXIX.** Asistencia de IA en investigación matemática, exploración, programación, verificación y exposición. Se retoman las notas CXVII y CXVIII. Los teoremas sobre palabras de las secciones 1 a 6 se comprueban en Lean sin datos de clasificación.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Dos familias de ciclos de longitud libre

Sean $t=9,\ r\ge16,\ d=27r-9$. Definimos
$$
 D=r-6,\quad T=2r-1,\quad M=r+4,\quad A=M+\lfloor T/6\rfloor,\quad
 k_0=\left\lfloor (r+24)/64\right\rfloor .
$$
Sea $a$ una palabra cíclica admisible de periodo $N>0$. Se obtiene
$$
                  \sum_{i=0}^{N-1}a_i\ge9rN
$$
en cualquiera de las situaciones siguientes.

1. En alguna progresión de paso tres todas las anchuras son a lo sumo $A$. Basta comprobar $N+1$ términos a partir de un inicio. Se permite que todas las ventanas de cuatro posiciones carezcan de una anchura $\le D$. Por ejemplo, se puede repetir $(x,b,27r+4-x-b)$ con $x=r+\lfloor r/4\rfloor$ y $b=\lfloor(27r+4-x)/2\rfloor$. Los excesos son 13 y todos los conteos son a lo sumo $r$.
2. Toda ventana de $3k_0$ capas contiene una anchura $\le D$. El origen de los tramos y su clase módulo tres pueden cambiar libremente. En particular un déficit exige un intervalo de $3k_0$ anchuras consecutivas $\ge r-5$.

Son `Fern.repeated`, `intervals` y `desert`. Para $16\le r<40$ la segunda hipótesis es imposible porque $k_0=0$. En el resto del dominio la regla de longitud no mejora la longitud cuatro de CXVII hasta $r=104$. En $r=104$ la ventana tiene seis capas y en $r=488$ tiene veinticuatro. CXVIII daba una desigualdad de densidad. Aquí la restricción sobre la mayor separación es distinta. La sección 6 da además una regla de concatenación que permite tramos arbitrariamente largos en las tres clases de longitud. La sección 7 muestra un límite real de esta regla.

**Alcance.** Se cubren clases de palabras en todos estos rangos. La prueba general puramente analítica sigue abierta. No se usan certificados de v30 ni la verificación finita de C.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Para la palabra se exige $1\le a_i\le 2d,\ u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $k_i=\lceil a_i/u_i\rceil\le 2r$ y
$$
          a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Los vecinos se cuentan con multiplicidad. De estas condiciones se deducen $a_i\le2r u_i$ y $a_i u_{i+1}+a_{i+1}u_i\le2r u_i u_{i+1}$ por `Ash.pair`. Estas últimas condiciones, la identidad de ternas y la positividad son suficientes para la parte nueva. `Fern.setup` hace el enlace desde `Ivy.Input`.

## 2. Una cuenta que permite atravesar la frontera $M$

En cinco anchuras $x,a,b,y,z$ escribimos $u,p,q,v$ para los excesos de las cuatro primeras. Sean
$$
 h=M-x,\quad g=M-y,\quad h-g=q-p,\quad z=a+v-q,\quad
 a+b=13T+q+g.
$$
Una rotación ancha tiene $x,y\le A$. Ahora $h,g$ pueden ser negativos, con $-T\le6h,6g$ y $h,g\le r+3$. La función de CXVII es $\phi(a,h)=[a-h]_+^2-a^2$. Definimos
$$
 C(h,u)=32T(u-1){\bf1}_{h\le0},\qquad
 P(h,a,u)=121Ta-8\phi(a,h)+15Th-C(h,u).
$$
En toda rotación ancha se tiene
$$
 \boxed{P(h,a,u)\le360T(q-9)+P(g,z,v).}                         \tag{1}
$$
El término $C$ transporta parte del exceso disponible desde una llegada hasta la salida siguiente. Se cobra y devuelve exactamente una vez.

### La identidad y la reserva disponible

Pongamos $\mathcal S=(T+1)pq-aq-bp\ge0$. Al quitar el truncamiento, el incremento de $\phi$ es
$$
 (g^2-2zg)-(h^2-2ah)
 =2Tp(q-13)-2vg-(h-g)^2-2\mathcal S .
$$
El truncamiento añade a lo sumo $2T(v-1)$. En efecto, con $c=[h-a]_+,\ e=[g-z]_+$ tenemos $c\le T$ y $c-e\le v-1$ por $g-z=h-a+p-v$. Luego $c^2-e^2\le2c(c-e)\le2T(v-1)$. En particular la estimación sirve si se cruza $h=0$ en cualquiera de los dos sentidos.

Al introducir la identidad en la ganancia del lado derecho de (1) menos el izquierdo, se obtiene la cota inferior
$$
 T\big((14-p)(16(q-14)+1)+70(v-1)\big)+C(h,u).                   \tag{2}
$$
En la expansión previa al descuento de $v$ aparece $3T+16vg\ge-3T(v-1)$. La truncación y la reserva usan a lo sumo $16T(v-1)$ y $32T(v-1)$. Quedan $121-3-16-32=70$. Son `wedge`, `contact` y `compare`.

### El cuadrante $p,q\le13$

Las dos formas de la pareja interior son
$$
 a(q-p)\le p(T(q-13)-g),\qquad b(p-q)\le q(T(p-13)-h).
$$
Si $p,q\le12$, el lado derecho es negativo en ambas, imposible. Si $p=q=13$, las parejas dan $h=g\le0$ y $u+v\ge3$. De hecho, $u=v=1$ implicaría $a,b\le13(2r-x)$ y $a+b=26r+h$, incompatible con $x=r+4-h$. Esto basta para (2).

Si $p=13$ y $j=13-q\ge1$, la segunda pareja da $h\le0$. La primera, junto a $(r+4-h)p+ua\le2rup$, da
$$
            (r+4)j\le u(j-g).
$$
Se sigue $2u\ge j+3$. En caso contrario $12(r+4)j\le(j+2)(6j+2r-1)$, imposible para $1\le j\le12$ y $r\ge16$ por $(r-16)(j-1)\ge0$ y $(12-j)(j-1)\ge0$. Así $32(u-1)\ge16j+15$, lo necesario en (2).

Si $q=13$ y $j=13-p\ge1$, se tiene $g\le0$ y, usando también la pareja exterior derecha, $(r+4)j\le v(-g)$. De aquí $v\ge3j$, suficiente en (2). Véanse `below`, `corner`, `edgeLeft`, `edgeRight` y `shortPay`.

### El cuadrante alto

Si $p\ge q\ge14$, al pasar de $h$ a $g$ se reduce $\phi$ en sentido amplio. A $h$ fijo el aumento de $\phi$ al pasar de $a$ a $z$ no supera $2(q-1)T+T(v-1)$. Para $h\ge0$ sirve `Ivy.horizontal` y para $h<0$ se usa la expresión completa. Se obtiene (1).

Si $q\ge p\ge15$, al restar el incremento sin truncamiento de $28T(q-13)$ se obtiene
$$
 2(14T(p-13)-(p-1)h)+2(b-1)(h-g)+2(v-1)g+(h-g)(2T-h-g).
$$
El primer término es al menos $2T(13p-181)$, los términos segundo y cuarto son no negativos y el tercero es al menos $-T(v-1)/3$. Con el descuento de truncamiento y reserva basta en (1). Las demás regiones ya tienen $(14-p)(16(q-14)+1)\ge0$ o están en el cuadrante bajo. Son `backRate`, `frontRate` y `rotate`.

## 3. Recorte y acumulación

Escribimos
$$
 K=132rT,\qquad Z(x)=K+360T(9r-x),\qquad
 V(x,a,u)=\min(Z(x),\max(K,P(M-x,a,u))).
$$
(1) sigue valiendo para $V$ en lugar de $P$. Para $x\le A$ tenemos
$$
 T(118a-6r-32(u-1))\le P(M-x,a,u)\le T(131a+15(r+3)).
$$
Si $q<9$, entonces $b\le16r$, $a+b=13T+q+g$ y $z=a+v-q$. La cota inferior en $z$ paga el mínimo de entrada $K$ aun después de sumar $360T(q-9)$. Si $q\ge9$ basta el mínimo de salida. Para el techo de salida se usa
$$
               360T(q-9)+Z(y)=Z(x)+360T(p-9).
$$
Si $p<9$, $a\le16r$ y la cota superior de $P$ y el mínimo $K$ caben bajo el lado derecho. Si $p\ge9$ basta el techo de entrada. Junto con (1) son las cuatro comparaciones de `bound`, `liftFloor`, `lowerRoof` y `clip`.

Sea $L_{i+1}-L_i=360T(a_{i+1}-9r)$ y $B_i=L_i+V(a_i,a_{i+1},u_i)$. En tres capas $L_{i+3}-L_i=360T(u_{i+2}-9)$, así que $B_{i+3}\ge B_i$ cuando ambas anchuras de inicio y fin están en la franja ancha. Esto prueba ya la primera regla de la sección 1 por tres vueltas. Los dos recortes evitan el adelanto de dos posiciones de CXVII.

## 4. Qué cruces se pagan entre marcas

Una marca inicial tiene anchura $\le D$. Se conservan todas las marcas diminutas, las que satisfacen $10x\le7r-60$. De las demás marcas se conservan sólo aquellas sin vecina diminuta. Este será el conjunto de **marcas seleccionadas**. Toda marca inicial dista a lo sumo uno de alguna seleccionada. No puede haber tres marcas iniciales consecutivas.

Consideremos dos marcas seleccionadas sucesivas de índices $i,j$, anchuras $x,y$ y distancia $3k+1$. Sean $a=a_{i+1}$, $z=a_{j-1}$, $f=a_{j+1}$, $h=M-x$, $g=M-y$. En las primeras $3k$ capas después de $i$ ponemos
$$
 S=\sum_{l=0}^{k-1}(u_{i+3l+2}-1),\qquad d_0=360(S-8k),\qquad
 R(s)=121s+10[s-r]_+.
$$
En esta nota $d_0$ mide un incremento y $d$ conserva su significado de grado. Es suficiente que exista $s$ con
$$
 s\ge\max(0,a-y,z-x),\quad d_0\ge0,\quad
 165s\le d_0+11r+400,\quad 2R(s)\le d_0+24r+760.                   \tag{3}
$$
Entonces $B_i\le B_j$. Se puede elegir el mínimo $s$ de la primera condición. Retener las diferencias reales en lugar de la cota $S$ será importante en la sección 7.

**Prueba.** Tenemos $10\le h,g\le r+3$ y $f\ge25r-16+h+g-s$. No hay descuento $C$ en las marcas. Por $a\le y+s$, la fórmula de $\phi$ y $16h\le10T$,
$$
 \begin{aligned}
 P(h,a,u_i)/T &\le121y+33h+R(s),\\
 P(g,f,u_j)/T-360(9r-y)&\ge145r-496+121h-34g-R(s).
 \end{aligned}                                                     \tag{4}
$$
En la primera se usa $16a\le18T+16[s-r]_+$. Para la segunda, $8(2f-g)\ge190T-16[s-r]_+$ y $16g\le10T$. Así el paso del valor bruto al valor bruto queda pagado porque
$$
 -980+88h+87g\ge770.
$$

Cuando $k>0$, o bien $x$ es diminuta o bien $a>D$. De lo contrario, la marca siguiente sería seleccionada, pues $x$ no sería diminuta y una tercera marca consecutiva es imposible. De igual forma, o bien $y$ es diminuta o bien $z>D$. En particular en el primer extremo se tiene $10h\ge3r+100$ o $g\le9+s$. En el segundo se tiene $10g\ge3r+100$ o $h\le9+s$. Estas alternativas y (3) dan
$$
 132r\le d_0+145r-496+121h-34g-R(s),\quad
 121y+33h+R(s)\le d_0+132r.
$$
Se ha usado $R(s)\le131s$. Esto cubre respectivamente el mínimo de entrada contra el precio bruto de salida y el precio bruto de entrada contra el techo de salida. El mínimo contra el techo se cubre por $d_0\ge0$. En distancia uno tomamos $s=0$. Cuando en el primer extremo $x$ no es diminuta, su vecina $y$ tampoco puede serlo, de modo que $10g\le3r+100$. Lo mismo al invertir. Las dos desigualdades anteriores siguen siendo ciertas, directamente con $s=d_0=0$.

Finalmente $L_j-L_i=T(d_0-360(9r-y))$. Son `lead`, `land`, `cross`, `startLast`, `single` y `jump`.

**Regla de longitud.** Si $64k\le r+24$ sirve $s=S$. En efecto, las identidades de tres capas dan $a-y\le S$ y $z-x\le S$. Si $2S\le r$, en cada una de las $k$ ternas las dos anchuras distintas del centro suman a lo sumo $x+y+2S\le3r$. Para verlo, se acota la anchura izquierda remontando desde $y$, y la derecha avanzando desde $x$, con la suma de los excesos centrales menos uno como presupuesto en cada dirección. Así la anchura central de exceso $q$ es al menos $24r-9+q$ y a lo sumo $2rq$, lo que implica $q\ge13$. Por tanto $S\ge12k$ o bien $2S\ge r$. Sustituir cualquiera de estas dos cotas en (3) con $64k\le r+24$ basta. Véanse `track`, `lowFuel` e `inside`.

## 5. Los otros dos residuos

### Distancia $3k$

Se permite cualquier $k$ si todas las anchuras $a_{i+3l}$, $0\le l\le k$, son a lo sumo $A$. También basta $64k\le r+24$ sin esa condición. En efecto, escribamos $S$ como antes. Toda anchura en esa progresión es a lo sumo $x+S$. Si se sale de la franja, $x+S>M+T/6$. Sean $a=a_{i+1}, f=a_{j+1}$. Entonces $a-f\le S$ y
$$
 131S+240[y-x]_+\le360(S-8k),\qquad
 360(y-x)\le360(S-8k).
$$
Estas son desigualdades lineales a partir de $1\le x,y\le r-6$, $x+S>M+T/6$, $64k\le r+24$.

Al acotar el valor de entrada se puede sustituir $a$ por $\min(a,27r)$, porque a partir de $27r$ el precio bruto supera el techo. Con $a$ ya limitado y $h=M-x,g=M-y$, se tiene
$$
 P(h,a,u_i)-P(g,f,u_j)\le T(131S+240[h-g]_+).
$$
Se aplica $\phi(f,g)-\phi(a,g)\le2Sg$, $\phi(a,g)-\phi(a,h)\le2a[h-g]_+$ y $16a\le225T$. La segunda comparación lineal paga la diferencia de techos. Como el mínimo es constante se concluye $B_i\le B_j$. Son `trim`, `along`, `sameShift`, `readyPrice` y `same`.

### Distancia $3k+2$

Sea $p=\sum_{l=0}^k u_{i+1+3l}$. Se admite todo tramo con $p\ge9(k+1)$ y también cualquiera con $64k\le r+24$. En efecto,
$$
       L_j-L_i=360T(9r-x+p-9(k+1)).
$$
El techo de entrada y el mínimo de salida bastan si $p\ge9(k+1)$. En otro caso, con $a=a_{i+1}, f=a_{j+1}$, se tiene
$$
                    x+a\le16r+f+p.
$$
En la primera posición de esa suma con exceso $\le8$, la anchura es a lo sumo $16r$. La anchura inmediatamente anterior no supera $f$ más los excesos de la suma desde esa posición. Para remontar hasta $x+a$ se gastan los excesos anteriores, una sola vez. En detalle, al avanzar tres, la primera anchura baja a lo sumo $u_{i+1}$ y la suma de las dos primeras cambia en $u_{i+3}-u_{i+1}$. Se itera esta relación hasta la posición escogida.

Si $f\ge4r$, el valor de salida es al menos $484rT$ y basta compararlo con el techo de entrada. Si $f<4r$, se usa $k+1\le p<9(k+1)$ y la entrada bruta a lo sumo $T(131a+15(r+3))$ contra la salida mínima $132rT$. Las dos comprobaciones lineales se hacen con $64k\le r+24$ en `acrossTwo`, `eastSide` y `double`.

## 6. Una vuelta

Si hay alguna marca seleccionada, basta que cada par consecutivo en la vuelta satisfaga la regla de su residuo. Se incluyen todas las sucesiones de tramos admitidos y no se acota su número. Las implicaciones se concatenan porque se aplica exactamente el mismo $B$ en la llegada y en la salida. La diferencia al dar una vuelta es $360T\sum_i(a_i-9r)$. Se usan `every`, `piece`, `lapCost` y `transportAll`.

Si toda ventana de $3k_0$ tiene marca inicial, las seleccionadas distan como máximo $3k_0+2$. Basta mirar la ventana desde $i+2$ y usar `nearby`. Las tres reglas de longitud se aplican. Esto concluye la prueba de la sección 1. Los índices de Lean son naturales y se escoge un origen positivo, de modo que incluso la vecina anterior de una marca tiene índice natural.

## 7. Prueba frente a la familia anterior y límite del precio

Para la primera familia tomamos $k\ge5$ y para la segunda $k\ge20$. En ambas definimos $H=r-6,\ X=H+(q-4)k,\ Z=27r-8-X-H$. Consideramos
$$
 (2d,2d,Z,H),\quad
 (X-(q-4)j,\ 27r-5-X-H,\ H+(q-4)(j+1))_{0\le j<k},\quad
 (H,Z,2d,2d).
$$
Los excesos interiores de cada terna son $4,q,4$ y los de $H$ son uno. Los dos casos siguientes se comprueban por separado.

* Para $q=15,\ r=26k$ es la familia de CXVIII. Aquella cuenta sin penalización perdía una cantidad lineal en $k$ tras normalizar. En la nueva cuenta el hueco de $3k+1$ tiene $S=14k,\ d_0=2160k$, y sirve $s=11k$ en (3). El otro hueco tiene longitud siete y lo cubre la regla de longitud. `cliff` y `cliffCycle` prueban la aplicación desde las identidades de extremos, el valor de $S$ y los datos de palabra. La admisibilidad paramétrica se razonó en CXVIII.
* Para $q=16,\ r=13k$, el valor de $S$ es $15k$. Los dos extremos de la primera travesía leen como anchura siguiente $X=25k-6$ y $Z=313k+4$. Para $k\ge20$ la cuenta del hueco es
$$
          (26k-1)(-72k-950)+160(288k+10)<0.
$$
En efecto, ninguno de los dos precios brutos se modifica con el recorte, por sustitución en $K,Z(x)$. Los dos valores de $h$ son diez. La fórmula sale de $360T(7k+H-9r)+(121T+160)(Z-X)$ y el trinomio es negativo en 20 y decreciente a partir de ahí.

Para el segundo caso justificamos en papel los contactos desde $k=20$. La anchura central es $313k+7$, por lo que el conteo de cada vecino de exceso cuatro más el del centro no supera
$$
 \lceil(25k-6)/4\rceil+\lceil(313k+7)/16\rceil\le26k
 \quad(k\ge20).
$$
Los dos vecinos de exceso cuatro entre ternas también suman a lo sumo $26k$ en conteos. $Z$ y las paredes $2d$ tienen conteo uno, y $H$ tiene conteo $13k-6$. Por tanto no hay cobros en ninguna posición. La suma de anchuras menos $9rN$ es $196r-76-(q+1)k$ en ambas familias, estrictamente positiva. Por ejemplo, en $r=260,k=20$ la primera cuenta da $-317210$, la complementaria $9443958170$ y el saldo de anchuras es $50544$. Es un impedimento para exigir el signo de todas las cuentas de este precio por separado. No es un contraejemplo al problema.

## 8. Reproducción y alcance

Desde `notes-119-124` con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX ejecutar

~~~sh
set -e
python3 verify.py --export 119 nota-119
cd nota-119
sha256sum --quiet -c SHA256SUMS
sh reproduce126.sh
~~~

Se comprueban 95 módulos de prueba, 17 nuevos en `E612.Fern`. Las 61 consultas de axiomas en `audit126.txt` dependen sólo de `propext`, `Classical.choice` y `Quot.sound`. El control de contactos y cuentas de ejemplos concretos, incluido el contraejemplo al precio, va en `controls126.py`. La demostración paramétrica del segundo ejemplo es de papel y no se usa para los teoremas positivos. Pueden consultarse las [notas CXVII y CXVIII](../../notes-117-118/README.md) para las definiciones y comparaciones. No se recompila la clasificación global.

Quedan fuera los ciclos sin estas condiciones, en particular la compensación universal de secuencias de cruces largos. El tratamiento de los casos en otros multiplicadores no se infiere por monotonía.
