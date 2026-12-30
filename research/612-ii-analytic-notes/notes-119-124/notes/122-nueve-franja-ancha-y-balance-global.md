# Erdős 612(ii) · Nueve sin capas estrechas y balance global

**Ivaj · Nota CXXII.** Con asistencia de IA en investigación, experimentación, formalización, controles y exposición. Se reutiliza la identidad de energía de LVII. La prueba nueva construye un precio y conserva las reservas de los extremos al sumarlas sobre todo el ciclo. Todos los teoremas de esta nota empiezan en las palabras escalares. No se usa el inventario de certificados de la clasificación global.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Teoremas

Escribamos $t=9$, $d=27r-9$, $r\ge320$. Sea $a$ una palabra cíclica admisible de periodo $N>0$. Una capa estrecha tiene anchura a lo sumo $r-6$. Entonces
$$
        \boxed{\min_i a_i\ge r-5 \quad\Longrightarrow\quad
               E=\sum_{i=0}^{N-1}a_i-9rN\ge0.}                       \tag{1}
$$
En la notación de CXVIII esto cubre el extremo $W=N$, donde la desigualdad $N\le360E+7200W$ deja de informar sobre el signo. En CXIX se cubría una parte de este extremo bajo la hipótesis de una progresión de paso tres de anchura limitada por arriba. Aquí no se exige esa progresión. El precio dispone de una corrección de frontera cuando la menor de dos anchuras se aproxima a $r$.

Para $t=9$ y $r\ge320$ se obtiene una condición más débil para (1). Llamemos **corte marcado** a un índice $i$ con $2(a_i+a_{i+1})<d$. Esta marca de par difiere de la marca de una sola capa de CXIX. Basta que, cada vez que estén marcados $i$ e $i+3$, las cuatro anchuras de esos cortes sean al menos $r-5$. Son `Oriel.mean`, `nine` y `allWide`. En particular, por `mixed` y CXIX, un fallo del signo en nueve desde 320 exigiría simultáneamente

* dos cortes marcados a distancia tres, con alguna capa estrecha en ellos,
* al menos $3\lfloor (r+24)/64\rfloor$ posiciones seguidas sin capa estrecha,
* que en cada progresión de paso tres se supere $r+4+\lfloor(2r-1)/6\rfloor$.

En **todas** las palabras admisibles con esos parámetros, sin condición de densidad ni de separación, la sección 6 prueba un balance
$$
                (3r-1)E\ \ge\ \sum_i b_i .                         \tag{2}
$$
Los $b_i$ retienen las reservas de frontera y las cuentas de los pasos con alguna capa estrecha. Los pasos que sólo tocan anchuras anchas en los dos cortes pueden aportar toda su cuenta o descartarse a voluntad. Un $b_i$ individual puede ser negativo en palabras admisibles. La sección 7 da una familia con pago global. La prueba de que el segundo miembro de (2) sea siempre no negativo sigue pendiente.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Las condiciones usadas son $1\le a_i\le2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se cuentan los dos vecinos con multiplicidad. Estas condiciones implican $a_i u_{i+1}+a_{i+1}u_i\le2ru_i u_{i+1}$ por `HalfCore.fromChecks`. Para (1) bastan esta condición de pareja, la ecuación de los excesos, la periodicidad y la positividad.

## 2. Un precio para dos cortes marcados

En cinco anchuras $L,x,y,z,R$ sean $p,q,w$ los excesos de $x,y,z$. Tenemos
$$
 \begin{aligned}
 &L=z+p-q,\quad R=x+w-q,\qquad x+y+z=d+q,\\
 &qx+py\le2rpq,\qquad qz+wy\le2rwq,\\
 &m=p+q+w-27,\qquad c=rm+9-q .
 \end{aligned}                                                     \tag{3}
$$
El paso lleva $(x,L)$ a $(R,z)$. Sean $[v]_+=\max(0,v)$ y $F(0)=0$. La función continua $F$ es afín por trozos. Sus once puntos de cambio, en unidades de $r/100$, son
$$
          108,\ 120,\ 140,\ 160,\ 200,\ 250,\ 300,\ 335,\ 400,\ 450,\ 500 .
$$
Las pendientes, multiplicadas por mil, son
$$
          277,\ 250,\ 223,\ 193,\ 182,\ 149,\ 125,\ 77,\ 61,\ 46,\ 20,\ 0 .
$$
Para $A\ge B$ definimos
$$
\begin{aligned}
 I&=A+\min(4B,3B+2r,2B+5r),\\
 G&=[94r/5-I]_+/18,\qquad Z=\min(F(A)-F(B),G),\\
 U&=27r/2-16-A-B,\\
 V_1&=\max(U/12,(U-3r/50)/11),\\
 V_2&=(U+2[5r/4-B]_+)/12,\qquad V=[\min(V_1,V_2)]_+,\\
 P(A,B)&=\min\left((A-B)/3+(r-1/3)Z,\ (r-6)V\right).
\end{aligned}                                                       \tag{4}
$$
Prolongamos $P$ por antisimetría. En el código $F,G,Z,V$ llevan escala $9900000$, y $P$ escala $29700000$. En la interfaz de `Harbor` se usa la función $\varphi=-P$ sin escala. El precio cumple
$$
  -\mathcal B(B,A)\le P(A,B)\le\mathcal B(A,B),\qquad
  \mathcal B(A,B)=\frac{r-1}{10}\,[27r/2-16-A-B+[B/r-2]_+]_+ .       \tag{5}
$$
Es inmediato de $V\le[U]_+/10$ y del signo de $P$ en cada semiplano. La desigualdad clave, `transfer`, es
$$
 \boxed{P(R,z)-P(x,L)\le c}                                         \tag{6}
$$
si $2(x+L),2(R+z)<d$ y $\min(L,x,z,R)\ge r-5$. La demostramos en las tres secciones siguientes. El incremento de $A-B$ es $m+27-3q$, de modo que un incremento de $Z$ de a lo sumo $m$ basta para el primer término del mínimo en (4). Ésta es la identidad de `account`.

## 3. Geometría y reservas cuando $m\le0$

En cualquier paso entre dos cortes marcados, $27r-6\le2y$ y $2rq-y>0$, luego $q\ge7$. De (3),
$$
             q(x+z)\le (p+w)(2rq-y).
$$
Si $p+q+w\le j$ y $j>2q$, se deduce
$$
      2q((27-2q)r+q-9)\le(j-2q)((4q-27)r+6).
$$
Al sustituir $7\le q\le13$ se obtiene
$$
      m\le4,\ 3,\ 2,\ 1,\ 0\quad\Longrightarrow\quad
      q\ge9,\ 10,\ 11,\ 12,\ 14
$$
respectivamente. Desde aquí, para la transferencia (6) suponemos también $\min(L,x,z,R)\ge r-5$. Así $q\le12$ implica $w\ge2$ por $qz\le w(2rq-y)$ y $z\ge r-5$. Para $p=14,q=13$ también resulta $w\ge2$, pues $w=1$ implicaría $x\ge12z+r+4$ y $x+L\ge14r-60$, contra la marca. Se usan `levels`, `wide` y `deuce`.

Si $m\le0$, sean $h=2q-27$, $J=q-p-w=h-m$. Eliminar una variable entre las parejas da
$$
 Jx\le p(hr+9-q),\qquad Jz\le w(hr+9-q).
$$
En particular $x\le pr$, $z\le wr$ y $x+L\le13r$. En realidad $p,w\ge2$. En efecto, si $w=1$, entonces $L=z+p-q\le r-6$ para $q\ge16$. Para $q=14,15$ se usa respectivamente $z\le r-5,r-2$ y se llega también a contradicción. Se refleja para $p$.

También
$$
              3x\le11(r+L)\quad\text{o}\quad x\le6r+2L .            \tag{7}
$$
Se parte de $(q-p)x\le p((2q-27)r+9-p+L)$ y $p\le25-q$. Para $q=14,15$ se separa $p\ge9$ de $p\le8$. Para $q\ge16$ basta
$$
     (2q-25)x\le(25-q)((2q-27)r+9+L).
$$
La diferencia entre el miembro izquierdo evaluado en $6r+2L$ y la derecha es
$$
 (2q^2-65q+525)r+(5q-75)L-9(25-q)\ge -3r+5L-81\ge0 .
$$
Se usó $(q-16)(2q-33)\ge0$ para $q$ entero.

**Reserva exterior.** En $A=x\ge B=L$ para $m\le0$ se cumple
$$
          (A-B)/3+(r-1/3)G\le(r-6)V .
$$
En efecto, bajo (7), $B\ge r-5$ y $A+B\le13r$ se tiene
$$
              A-B+959G\le942V .
$$
Para verificar esta última comparación sólo se necesitan desigualdades lineales. En cada alternativa de (7) se toma el mínimo que define $I$ y las ramas de los máximos y mínimos en (4), con sus respectivas condiciones lineales. `cushion` la demuestra directamente con aritmética lineal entera. De ella se sigue $G\le V$. Sumando $3(r-320)G\le3(r-320)V$ se obtiene la comparación anunciada. Así el segundo término del mínimo de $P$ no limita el precio de partida.

**Reserva interior.** Si $m<0$, ahora $p+w\le26-q$ y $p\le24-q$, de donde
$$
               4x\le27r,\qquad 3(x+L)\le25r.
$$
Basta usar $J\ge2q-26$ en las cotas de $x,z$ y los productos no negativos $(q-15)(4q-63)$ y $(q-16)(6q-91)$. En esta región, si $A=x\ge B=L$, entonces
$$
             I+18(F(A)-F(B))\le94r/5 .
$$
Para comprobarlo se puede sustituir $F(A)$ por $F(5r)=7145424r/9900000$ y usar
$$
 I\le\min(27r/4+4B,\ 25r/3+3B,\ 31r/3+2B,\ 40r/3+B).
$$
La comparación resultante es afín en $B$ entre los puntos de cambio de $F$ y de este mínimo. La verifican `load` y `stay` junto con las restricciones $r-5\le B\le25r/6$. Así tampoco actúa el límite $G$ al partir con una pérdida.

## 4. Transferencia con pérdida o saldo neutro

Para $m<0$ supóngase $p\ge w$ y úsese la reflexión para el otro orden. Sean $X=ph/J$ y $Z_0=wh/J$. Se cumple $Z_0\ge1$. En efecto, $z\ge r-5$, $Jz\le whr$ y $5J<r$ excluyen $wh\le J-1$. Denotemos por $f(v)$ la pendiente izquierda de $F$ en $vr$. La concavidad y las cotas de $x,z$ dan
$$
   F(x)-F(R)+F(z)-F(L)\ge(q-w)f(X)+(q-p)f(Z_0)\ge -m.               \tag{8}
$$
La última comparación es aritmética de los pequeños excesos, sin $r$. Para reproducirla se escribe $q=14+j$, $p=2+l$, $w=2+n$, con $j,l,n$ no negativos, $j+l+n\le8$, $n\le l$, $wh\ge J$. Sustituyendo las pendientes de la sección 2, el mínimo de mil veces el margen sobre $-m$, por $q=14,\ldots,22$, es
$$
             348,\ 0,\ 3,\ 2,\ 708,\ 1767,\ 3010,\ 4651,\ 6280 .
$$
Hay 73 ternas orientadas que satisfacen esas condiciones necesarias. `arithmetic` recorre el simplex fijo de 165 ternas antes de aplicar las dos últimas condiciones. Es una única decisión de aritmética cerrada en el núcleo de Lean, sin axiomas. `slopes`, `back` y `allRate` la enlazan con las variables no acotadas. Se hace explícito este paso finito. La demostración no contiene comprobaciones por rango, ni una enumeración de palabras o de valores del precio por corte. Tampoco se propone como demostración completamente libre de separaciones aritméticas.

Si $m=0$, $R\le x$ y $L\le z$. El incremento de $I$ es no negativo. Para $w=2$, $z\le2r$ y bastan $4(q-p)\ge q-w$. Para $w=3$ se usa $3(q-p)\ge q-w$ porque $z\le3r$. Para $w\ge4$ basta $2(q-p)\ge q-w$. Así ni $G$ ni $F(A)-F(B)$ aumentan. Es `still`.

En ambos casos el incremento de $A-B$ es negativo. Por reflexión podemos tomar $x\ge L$. Si $R\ge z$, la reserva de partida de la sección 3 permite usar (8) o el argumento de saldo neutro y aplicar `account`. Si $R<z$, las reservas se aplican también en el otro extremo por reflexión. En el caso neutro, la parte que acompaña a $(A-B)/3$ cambia de signo en el sentido favorable. En la pérdida se usa de nuevo (8). Esto cubre el cruce de la diagonal. Son `drop` y `neutral`.

## 5. Transferencia con saldo positivo

Sea $m\ge1$. Por las restricciones de la sección 3 sobre $q$ y $w$,
$$
 \begin{aligned}
 277([w-q]_++[p-q]_+)&\le1000m,\\
 x-R+\max(4(L-z),2(L-z))&\le18m.
 \end{aligned}                                                    \tag{9}
$$
Se comprueba separando $m=1,2,3,4$ y $m\ge5$ y sustituyendo $p+w=27+m-q$. Por ejemplo, en la segunda, si $p>q$ se acota $4p-3q-w=108+4m-7q-5w$ y si $p\le q$ se acota $2p-q-w$. La pendiente máxima de $F$ y las pendientes de $I$ en $B$ dan $\Delta Z\le m$ por (9). Aquí y en lo que sigue $\Delta$ delante de una función indica su valor en $(R,z)$ menos su valor en $(x,L)$.

Para $q\le15$ rigen
$$
 p-w\le11m,\qquad p-w+2[p-q]_+\le12m                               \tag{10}
$$
salvo en $(14,12,2)$ y $(13,14,1)$. De nuevo bastan los cinco intervalos de $m$ indicados arriba, $w\ge2$ para $q\le12$ y la exclusión de $(14,13,1)$. Como $\Delta U=p-w$, cada uno de los límites $V_1,V_2$ aumenta a lo sumo $m$ bajo (10).

* En $(14,12,2)$ se obtiene $4z\ge5r$ por la primera pareja y la marca del corte inicial. También $L=z+2$. Por lo tanto $V=[U]_+/12$ en ambos cortes. El aumento es a lo sumo uno.
* En $(13,14,1)$ la segunda pareja da $x\ge13z-r+5$ y $z=L+1\ge r-4$. Resulta $U(R,z)\le r/2+48\le18r/25$ y $U(x,L)\le U(R,z)$. Ahora es $V_1$ el que da $V=[U]_+/12$ en ambos cortes. De nuevo el aumento es a lo sumo uno.

En conjunto $(r-6)\Delta V\le(r-6)m\le c$ para $q\le15$. Si $q\ge16$, ambos miembros izquierdos de (10) están acotados por $10m$. Basta $\Delta V\le10m/11$, pues $q\le25+m$ y $r\ge320$.

Se obtiene (6) en el sector positivo y, por reflexión, en el negativo. Al pasar de $A-B\ge0$ a $A-B\le0$ sirve $c\ge0$. En el cruce opuesto, el precio de salida se acota por arriba y el de entrada por abajo con $(A-B)/3+(r-1/3)(F(A)-F(B))$ sin los límites de (4), y se aplica la primera desigualdad de (9). Son `inc`, `cap12`, `cap14`, `newCap`, `rise` y `ascent`. Con esto se completa la prueba de (6).

## 6. Una cuenta conjunta que no reutiliza reservas

Para cada inicio $i$ escribimos $S=(x,L)=(a_{i+1},a_i)$, $T=(R,z)=(a_{i+4},a_{i+3})$. Decimos que $S$ o $T$ está marcado según el criterio de la sección 1 para el índice correspondiente. Tomamos $p,q,w=u_{i+1},u_{i+2},u_{i+3}$, respectivamente. Para **cualquier** selección de índices $J_0$, definimos
$$
 b_i=
 \begin{cases}
 0 & \text{ningún corte marcado},\\
 \mathcal B(L,x)+P(x,L)&\text{sólo }S,\\
 \mathcal B(R,z)-P(R,z)&\text{sólo }T,\\
 0&\text{ambos, }\min(x,L,R,z)\ge r-5,\ i\notin J_0,\\
 c+P(x,L)-P(R,z)&\text{ambos, en los demás casos}.
 \end{cases}                                                      \tag{11}
$$
Los dos pagos de frontera son no negativos por (5). La cuarta línea permite omitir un superávit garantizado por (6). Se pueden conservar todos eligiendo todos los índices. No se exige el signo de cada cuenta de la última línea.

**Demostración de (2).** Se describe la contabilidad de LVII para precisar dónde se gastan los pagos. Sean $\rho=2(1+1/r)/r$ y $D_i=-\rho P(a_{i+1},a_i)$ en un corte marcado, cero en otro caso. Una capa de anchura $a$, exceso $p$ y vecina de anchura $b$ aporta a la arista con esa vecina
$$
 T(a,p;b)=p g^2+(2(a+b)-d)g/r,\qquad g=1-a/(rp).
$$
La suma de ambos lados de cada capa vale $U(a,p)=2(1+1/r)(p-a/r)$. En una arista sin marca la suma de sus dos aportes es no negativa, por la pareja y $2(a+b)\ge d$. Sumando sobre todas las aristas se obtiene $\rho(3r-1)E$.

A un paso de dos cortes marcados le corresponden los aportes interiores de las dos aristas extremas y la totalidad de las dos aristas centrales. Suman $U(x,p)+U(y,q)+U(z,w)=\rho c$, por (3). Con sólo el primer corte marcado se le asigna el aporte de $x$ en la primera arista, la arista $xy$ completa y la mitad de $yz$. Con sólo el segundo se usa la reflexión. Estas dos asignaciones alcanzan respectivamente $\rho\mathcal B(L,x)$ y $\rho\mathcal B(R,z)$ por el lema de frontera de LVII, `Harbor.spare`. Si ninguna está marcada se asigna cero.

En todos los casos $D_i-D_{i+3}+\rho b_i$ no supera la asignación. La única línea de (11) que necesita (6) es la cuarta. La separación de al menos tres entre marcas impide cobrar dos veces una arista. En concreto, en una arista marcada se toman los dos aportes por separado y no se usa nada más. En una no marcada o se asigna entera o se toman a lo sumo dos mitades. El resto es no negativo. Ésta es `Harbor.allocation`. Se suma en el periodo, se cancelan todos los $D_i$ y se divide por $\rho$. Los lemas `both`, `distribute`, `globalSum` y `universal` verifican el argumento para una cuenta general y `audited`, `balance` y `nonnegative` lo especializan a (11).

En particular (1) se recupera sin necesidad de suponer signo en cruces estrechos. Para la segunda y tercera condiciones necesarias de `mixed` se aplican `Fern.desert` y `Fern.repeated` de CXIX en la misma palabra.

## 7. Paso individual negativo y compensación en una palabra admisible

Tomemos $n=r-5$ y el periodo de nueve capas
$$
          (2d,2d,\ n-2,\ 12n,\ 14(r+5),\ n,\ 12n-13,\ 2d,2d).
$$
En el paso interior $(p,q,w)=(12,14,1)$ los conteos son $r-5,r+5,r-5$ y las demás capas tienen conteo uno. Las aristas cumplen las cotas de conteo sin necesitar cobros. Sólo hay dos cortes marcados. El inicial tiene $L=r-7$, por debajo de la franja de (6). Se obtiene
$$
             P(R,z)-P(x,L)-c=(11r-6)/12>0 .
$$
En ambos extremos el precio es $(r-6)U/12$ y $\Delta U=11$, mientras $c=-5$. La identidad es `Oriel.obstacle`. Por tanto sería falso aplicar (6) sin condición sobre las anchuras. En (11), en cambio, el paso y los dos pagos exteriores suman
$$
             \mathcal B(x,L)+\mathcal B(z,R)-5>0,
$$
ya que los dos valores de $U$ son $r/2+51$ y $r/2+62$. El superávit real es $E=175r-147$. La admisibilidad y esta cuenta paramétrica del ejemplo se justifican aquí en papel. El control de Python las contrasta en tres rangos.

En la familia de CXIX con $q=16,r=13k$, el precio de aquella nota podía perder en un hueco completo. En $k=25,r=325$, la cuenta de (11) recibe $22618306/125$ de frontera, $203566/125$ de los pasos estrechos y $1920728/125$ de los anchos si se conservan todos. Son controles exactos del ejemplo. No se usan para inferir signos en otros parámetros.

## 8. Alcance y reproducción

Se ha retirado el término de densidad de CXVIII en el caso sin capas estrechas para $r\ge320$. También se ha obtenido la desigualdad conjunta (2) para todas las mezclas desde ese rango. Queda por controlar el signo conjunto cuando pasos estrechos de (11) absorben los dos extremos y una parte de lo ganado en otras zonas. Al retener todos los índices, los términos de precio se cancelan de extremo a extremo. Para una cadena completa de cortes marcados sólo queda la suma de $c$ y las dos reservas orientadas. La desigualdad no demuestra por sí sola que esa suma tenga el signo deseado en cada ciclo. Tampoco da la clasificación de rangos inferiores ni se ha aplicado a $(12,10)$.

Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX se puede reproducir desde `notes-119-124`.

~~~sh
set -e
python3 verify.py --export 122 nota-122
cd nota-122
sha256sum --quiet -c SHA256SUMS
sh reproduce129.sh
~~~

El paquete contiene 117 módulos de prueba, 15 nuevos en `E612.Oriel`. La compilación desde fuentes en un directorio limpio comprueba 65 consultas de axiomas. `arithmetic` no depende de axiomas. Las demás usan sólo `propext`, `Classical.choice` y `Quot.sound`. `controls129.py` reproduce con racionales los márgenes de las pendientes, contactos y cuentas de los ejemplos. Los controles son independientes de la prueba en Lean. Véanse [LVII](../../notes-21-103/notes/057-siete-150.md) y [CXIX](119-transporte-en-franjas.md) para los pagos exteriores y la comparación.
