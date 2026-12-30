# Erdős 612(ii) · Perfiles sucesivos para nueve desde el rango 390

**Ivaj · Nota CXXVIII.** Con asistencia de IA en investigación, cálculo racional, programación, formalización y redacción. Se usan las notas C y CXXVI. Los nombres de lemas sin el prefijo `Glade` remiten a las fuentes de C incluidas en la colección.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultado y alcance

Sean $r\ge390$ entero, $t=9,\ d_0=27r-9$. Para toda palabra periódica de enteros positivos $a_i,u_i$ de periodo $N>0$ que satisface
$$
 a_{i-1}+a_i+a_{i+1}=d_0+u_i,\qquad
 k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i
$$
se obtiene
$$
                     \boxed{\sum_{i=0}^{N-1}a_i\ge 9rN.}
$$
Se cuentan ambas posiciones vecinas con multiplicidad. La palabra constante $a_i=9r$, $u_i=9$ da la igualdad. El argumento vale para toda longitud. Las verificaciones racionales de la sección 6 son comunes a todos los $r\ge390$. El resultado tiene una parte de cálculo externo. La prueba analítica sin esas verificaciones y el enunciado completo de Lean desde 390 siguen pendientes. C conserva el teorema formal desde 2000 y XLIII trataba desde 500 con cálculo externo.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

En particular, por `eventual_iff`, `Scalar.width_iff` y `Word.contacts`, una infracción produce una palabra con $a_i\le2d_0$ y suma estrictamente menor que $9rN$. En el paso de naturales a enteros, $(a_i-1)\mathbin{/}u_i+1$ con división entera da $k_i$. La resta de $k_i$ a $2r$ es exacta, y las otras restas truncadas de los contactos son las partes positivas indicadas. La prueba no usa la cota superior del periodo. El coeficiente $(3r-1)/(rd_0)$ equivale a $1/(9r)$. Esta conexión se hace en papel con el resultado citado.

## 2. Reservas a ambos lados de un hueco

Un corte $(A,B)=(a_{i+1},a_i)$ se marca cuando
$$
 A+B\le14r-9,\quad 2A+B\le27r-9,\quad A+2B\le27r-9 .
$$
Escribimos $D=A-B$. Entre dos marcas a distancia tres usamos la ventana
$$
 (L,x,y,z,R)=(a_i,\ldots,a_{i+4}),\quad (p,q,w)=(u_{i+1},u_{i+2},u_{i+3}),
 \quad S=(x,L),\quad T=(R,z),
$$
$$
 u=q-w=x-R,\quad v=q-p=z-L,\quad s=u+v=D_S-D_T,\quad m=p+q+w-27 .
$$
El incremento $u$ sin índice difiere del exceso $u_i$. Se tiene $x+y+z=27r-9+q$ y
$$
 qx+py\le 2rpq,\qquad qz+wy\le 2rqw .
$$
Estas parejas siguen de los contactos por `HalfCore.fromChecks`. También se mantienen el contacto de $y$ y los contactos de $x,z$ con $y$, como en `Bank.Window`. En particular, el argumento de las secciones 3 y 4 necesita la estructura entera de los contactos.

Sea $B_0$ la reserva `Beam.reserve` de C. Aumentamos esa reserva cerca del borde
$$
 T_*(A,B)=\min\left(14r-26-A-B,\ 27r-36-2A-B,\
                 \left\lfloor(27r-82-A-2B)/2\right\rfloor\right),
$$
$$
 B_1(A,B)=
 \begin{cases}
 \max(B_0,(r-1)T_*/2)&5(A+B)\ge67r+5,\\
 B_0&\text{en los demás cortes}.
 \end{cases}
$$
En lo sucesivo usamos
$$
 n=\frac{A-B-3B_1}{3r-1},\qquad j(A,B)=\lfloor n\rfloor+\lceil n\rceil .
$$
Esta etiqueta no supera la antigua, luego $j\le7$ y $j\le0$ si $A\le B$. En un corte donde se aplica el máximo, $j+T_*\le10$. En efecto, `Glade.cap` da $2(A-B)+2T_*\le10(3r-1)$, luego $2n\le10-T_*$ y se redondea como en `Port.limit`. En cualquier corte superior $A\ge B$, `Port.distance` da una de las tres desigualdades
$$
 A+B\ge14r-58+j,\quad 2A+B\ge27r-64+j,\quad A+2B\ge27r-103+2j .      \tag{1}
$$

Para pagar la mejora, consideremos la llegada de `Beam.Arrival` en que $S$ está sin marcar y $T$ marcado. Se mantienen las ecuaciones de la ventana y las parejas. Ponemos $e=1/r,\ X=x/r,\ Z=z/r,\ g=X/p,\ c=2(x+L)/r-27+9e$. Por `Beam.height`, `Beam.size` y las ecuaciones,
$$
 y\ge13r+w,\quad q\ge7,\quad 0\le c\le1+(2p-9-2w)e.
$$
Por `Beam.identity` la cantidad disponible `part 1` es
$$
 2(1+e)(m+(9-q)e)-p(1-g)^2-c(1-g).                                 \tag{2}
$$
La unidad de reserva es $\rho=2(1+e)e$. Si $5(R+z)\ge67r+5$, entonces $X+Z\ge67/5$ o $w\ge9$. Ponemos $\tau=13/q$. Las parejas dan $\tau\le2-g$ y $Z\le w(2-\tau)$, de donde $Z\tau\le w$. Para $X+Z\ge67/5$, completando cuadrados se obtiene $2q+(67/5)\tau\ge37$ y $q+(67/5)\tau\ge26$. Resulta
$$
 X(2-g)+2q+3w\ge39,\qquad X(2-g)+q+4w\ge29 .
$$
Ambas valen también si $w\ge9$. Al negar la marca en $S$, una de estas tres cotas es válida
$$
 T_*(T)\le p-w-18,\quad T_*(T)\le p+q-2w-28,\quad T_*(T)\le p+2q+2w-57 .
$$
Así $T_*(T)\le p+2q+2w-57+X(2-g)$. Sustituyendo, (2) es al menos $(1-e^2)T_*(T)=\rho(r-1)T_*(T)/2$. Se verifican estos pasos en `Glade.angle`, `outside`, `breadth`, `fee` y `gain`. Junto con `Beam.guarantee` se paga $\rho B_1(T)$. El otro extremo se trata invirtiendo las cinco posiciones.

Las marcas están separadas al menos tres posiciones por `Bridge.choice`. Si la palabra fuese deficitaria, `Hill.witness` daría una marca precedida a distancia tres por un corte sin marcar, por lo que hay marcas y al menos un hueco de longitud $k\ge4$. Para un hueco entre marcas consecutivas, sea $M=\sum_{h=1}^k(u_{i+h}-9)$. Por `Reef.costBody`
$$
 3\,\mathrm{bodySum}=\rho\big((3r-1)M+D_{i+k}-D_i\big).
$$
`Reef.manyCells` se aplica con la nueva garantía para $k\ge5$. En detalle, `pairOfEnds` usa los dos primeros arcos y la parte inicial del borde, `otherEnd` los dos últimos y la parte final. Los $k-5$ arcos interiores son no negativos en suma por `arcsZero`. Para $k=4$, `Glade.cap` da $T_*\le[27r-32-2A-B]_+$, así $B_1\le\mathrm{room}$ y se aplica directamente `Beam.across` como en `Reef.fourCells`. Por tanto
$$
 \mathrm{bodySum}\ge \rho(B_1(a_i,a_{i+1})+B_1(a_{i+k+1},a_{i+k})).
$$
Se tiene $-M\le n_{\rm salida}+n_{\rm entrada}$, donde en la salida se invierten las anchuras. `Reef.superround` da
$$
              2M+j_{\rm salida}+j_{\rm entrada}\ge0.                 \tag{3}
$$

## 3. Pago de una sucesión de marcas

Agrupamos los pasos de longitud tres entre huecos, admitiendo tramos de cero pasos. Basta demostrar
$$
             2\sum m\ge j_{\rm entrada}+j_{\rm salida}.               \tag{4}
$$
La salida usa otra vez las anchuras invertidas. Si todos los cortes tienen $D\ge0$, o todos $D\le0$, vale `Bank.clearSide` con las etiquetas antiguas, mayores o iguales a las nuevas. Sumando (3) y (4) en el ciclo, se anulan las etiquetas, y queda $\sum_i(u_i-9)=3(\sum_i a_i-9rN)\ge0$. La suma abstracta está formalizada en `Glade.cycle`.

**Corrección de la partición en la diagonal.** En un tramo con ambos signos estrictos miramos desde cada extremo hasta el primer corte con $D_T\le0$, invirtiendo orden y anchuras para mirar desde el extremo final. Si se empieza con $D\le0$ se omite ese prefijo. Tomar el primer signo estrictamente contrario permitiría solapar prefijos a lo largo de ceros. Para un paso de llegada desde $D_S>0$ hasta $D_T\le0$ se tiene $s=D_S-D_T>0$. En ese paso, sea $I$ la suma de los $m$ de los pasos **anteriores** y $j$ la etiqueta del extremo inicial. Pedimos
$$
 2I-j\ \ge\
 \begin{cases}
   -2mD_S/s,&m<0,\\
   -m,&m\ge0 .
 \end{cases}                                                         \tag{5}
$$
En la orientación inicial sean $i$ el primer índice con $D_i\le0$ y $j'$ el último con $D_{j'}\ge0$. Si $i>j'$, necesariamente $i=j'+1$, pues un índice estrictamente intermedio tendría ambos signos estrictos a la vez. En este caso los dos cruces coinciden. Al sumar (5) las fracciones del paso negativo suman uno, y para el paso no negativo se suman dos mitades. Si $i\le j'$, los prefijos son disjuntos y el tramo central puede tener longitud cero. Por `Bank.speed`, $2m\ge D_T-D_S+4$. Con (5) se obtiene $2I+2m-j\ge D_T$. Para el prefijo omitido basta $-j\ge D$. En medio sumamos la misma desigualdad de velocidad, telescópicamente. Esto prueba (4) incluyendo cambios arbitrarios de signo. Véanse `Glade.combine`, `combineHigh`, `apart`, `joint` y `jointHigh`. La [partición abstracta](../checks/Crossing.lean) formaliza el uso de los dos prefijos y de la velocidad, suponiendo las cotas extremas y la del paso compartido. En particular, no se consume dos veces una reserva de frontera.

## 4. Acceso a la banda para nueve

Suponemos que falla (5). Se permite $D_T=0$. La estimación de distancia usa sólo $D_S\le s$ en el último paso. Si $m_f<0$ y $D_T=0$, se conserva el paso completo, de fracción uno. Si $m_f\ge0$, se detiene la interpolación en su origen. En ambos casos el signo final utilizado abajo es estricto por el fallo de (5). Si todos los pasos anteriores tienen $m>0$ y el cruce tiene $m_f\ge0$, se tiene $A-B\le60 I+60+2m_f$ en el corte inicial $(A,B)$, por $s\le2m+48$. Si $j\ge2$ se requiere $A-B\ge3r-1$ mientras el fallo implica $I\le3,m_f\le6$. Si $j=1$ habría $I=m_f=0$ y por `Spire.scale`, $A+B\le13r$, incompatible con (1) y $A-B\le60$. Es `Glade.neutralOnly`.

Ahora tomamos el origen $(x,L)$ del primer paso anterior con $m\le0$, incluyendo el cruce si este es negativo y no hubo tal paso. En cada corte escribimos $\lambda=(I-j/2)/r$ usando para $I$ la suma hasta ese corte, antes del paso saliente. Usamos las cantidades de C
$$
\begin{aligned}
 B_*&=\left[\min\left(\tfrac{12}{31}(x-12L-\tfrac{18}{5}r),\
             \tfrac{12}{19}(x-6L-6r+18),\ x-\tfrac{33}{5}r-1\right)\right]_+,\\
 P_0&=[x+L-12r-1]_+,\quad \Phi=2x+13L+B_*,\\
 Z_{37}&=\Phi-\tfrac{12}{7}P_0,\qquad Z_{51}=\Phi-\tfrac57P_0,\quad
 d=(x-L)/r,\quad H=\Phi/r,\\
 K_*&=67(2x+L+[L-r]_+)+24\big(\min(14r,\max(x+14L,2x+L-13r))-14r\big).
\end{aligned}
$$
La nueva reserva da una mejora en el corte inicial. Por (1) y la condición $j+T_*\le10$ cerca del borde, `Glade.rail` prueba
$$
              K_*(A,B)\ge1809r-3886-400(7-j).
$$
Por `Spire.gain`, $K_*(A,B)\le K_*(x,L)+1675I$. Por `Spire.scale`, $x\le12r,\ x+L\le13r$. Las comparaciones de `Crag.low37` y `low51` en el primer paso con $m\le0$ son
$$
 1147K_*\le51925Z_{37}+223320r,\qquad 51K_*\le1675Z_{51}+24790r .
$$
En consecuencia, por `Glade.early` y `credit`, para $\theta\in\{37,51\}$,
$$
 37\lambda\ge2,\quad Z_\theta/r+\theta\lambda\ge c_\theta,\quad
 0.4H+37\lambda\ge h(d),                                             \tag{6}
$$
$$
 c_{37}=35.659-216/390,\qquad c_{51}=40.28-297/390,\qquad
 h(d)=39.96-216/390-2.16d.
$$

Especificamos el uso de las pruebas anteriores. C enuncia varios lemas `Crag` con la cota conjunta $2000\le r$. Aquí sólo se reutilizan los **argumentos locales** para $r\ge390$. En `CragInitial` las comparaciones de $K_*$ se deducen de `Basin.face`, el signo de $L-r$, $P_0$ y las tres caras de $B_*$. La comparación que llama al precio de `Spire` requiere $r\ge80$. Para los pasos superiores de $m\ge0$, las demostraciones `CragBase` y `CragSecond` de `g37`, `g51` y `extra` dan
$$
 \Delta Z_\theta+\theta m\ge w_\theta[s-18]_+,\qquad w_{37}=3,\ w_{51}=4.       \tag{7}
$$
En `priceSmall` con $B_*$ decreciente basta $x>6.6r+1$, $|x-R|\le34$ y $x+L\le14r-9$ para la máscara y $2R,2x\ge11r$ usados allí, junto a `Spire.price` desde 80. La parte de grandes pasos `widePay` no depende de 2000. El argumento de `extra` está en la sección 3 de C. En `CragFront` se usa `Spire.vanish` desde 80. Si $B_*>0$ en la banda, $x-12L>3.6r$ y $x-L\le8.5r$ implican $L<4.9r/11$ y $x+L<9.4r$. Luego $P_0=0$ incluso al otro extremo si $p+q+w\le30$. Esto justifica el uso de `bump`. El [control adicional](../checks/local360.py) recompila estas comparaciones locales con $r\ge360$. Los módulos originales de C mantienen sus propios enunciados.

Sea $U=17/2$. Si el camino que queda hasta el origen del cruce sale de $[0,U]$, elegimos el **último** corte con $d>U$. Antes de la primera pérdida, (7) mantiene las dos cotas de $Z_\theta$ en (6). Si hubo una pérdida, en su origen $2x\le15r$ por `Bank.size`. Después $\Delta x=w-q\le m$ por $p+2q\ge29$ de `Lake.horizontal`. Así, desde aquella pérdida hasta el último corte exterior se ha sumado más de $r$ y se recuperan ambas cotas por `Glade.reset`. Si el cruce final empieza fuera, necesariamente $m_f\ge0$, y en ambos casos el presupuesto $\lambda$ allí es positivo, contra el fallo. En otro caso el paso de retorno a la banda tiene $m\ge0$ y $s\ge r(U-d)$ en su llegada. Para el camino final dentro de la banda se dispone en su inicio de una de las dos alternativas
$$
\begin{array}{ll}
 H+\theta\lambda\ge c_\theta,\quad 0.4H+37\lambda\ge h(d)
       &\text{si no se salió},\\[2mm]
 H+\theta\lambda\ge c_\theta+w_\theta[U-d-18/390]_+
       &\text{al volver}.
\end{array}                                                         \tag{8}
$$
En ambos casos $\lambda\ge0$ al inicio. En la vuelta esto sigue de la misma cuenta del último corte exterior y el signo del paso de entrada.

Si $m_f\ge0$ cortamos antes del cruce. Si $m_f<0$ se conserva la fracción $D_S/s$ del cruce hasta la diagonal. En los pasos interpolamos afínmente $d,H,\lambda$ entre sus valores extremos, también en el último paso fraccionado. Se tiene $\Delta\lambda=m/r$ en cada paso completo. Por el fallo de (5), $\lambda_{\rm fin}<0$. Hay al menos una pérdida de longitud positiva en este camino.

## 5. Transporte por perfiles en lugar de un nivel escalar

El número 67 de CXXVII procede de una altura elegida para ocho, de las proyecciones con error $1/200$ y de los presupuestos particulares de sus extremos. La idea que se conserva es elevar una cota necesaria para un camino que no paga. La variable que se actualiza aquí es una función de toda la abscisa $d$. No hay que mantener una misma forma de las curvas de nivel.

Partimos de $K=0$. Supongamos $H\ge K(d)$ en **todo** el camino interpolado. Para un valor $\theta$ buscamos funciones lineales a trozos $M,A$ con $M(0)=A(0)=0,\ M\ge0$ y un número $C$ tales que en el inicio $H+\theta\lambda-A\ge C$ y a lo largo del camino no disminuyan
$$
           \theta\lambda-M(d),\qquad H+\theta\lambda-A(d).            \tag{9}
$$
La primera es negativa en el final. Restándola de la segunda en cada punto obtenemos
$$
                   H>C+A(d)-M(d)=K_{\rm nuevo}(d).                    \tag{10}
$$
Se sustituye $K$ por $K_{\rm nuevo}$, sin tomar una envolvente convexa. `Glade.localStep`, `deposit`, `iterate` y `transport` formalizan esta implicación bajo las condiciones de cada actualización. El razonamiento admite cambios de dirección y usa el coste de cada paso una vez en cada una de las dos desigualdades de (9).

Para la entrada, con $a=\theta/37$, basta tomar $C$ a lo sumo el mínimo, sobre $0\le d\le U$, de cada una de las funciones siguientes menos $A(d)$
$$
 \max\left(c_\theta,\ a h(d)+(1-0.4a)\max(K(d),(c_{37}-h(d))/0.6)\right),\qquad
 c_\theta+w_\theta[U-d-18/390]_+.                                    \tag{11}
$$
La primera resulta de minimizar en $H\ge K(d)$ el máximo de las dos cotas para $37\lambda$ de (8), después de multiplicar por $a$ y sumar $H$. Las pendientes respecto de $H$ son $1-a$ y $1-0.4a$, de signos opuestos o nula la primera. Véanse `Glade.toll` y `terminal`.

Escribimos $g=M'$, $f=A'$. Se usan
$$
 0\le g\le16\theta/37,\quad -4\le f\le11+16(\theta-37)/37,\quad
 -6\le f-g\le0.
$$
Para $s\le0$, `Crag.backwards` da $16(-s)\le37m$ y $\Phi_S-\Phi_T\le37m+11s$. Estas cotas cubren (9) por `Glade.backwards`. Para $s>0,\ m\ge4$ basta `Crag.widePay`, que da $37m+\Delta\Phi\ge5s$.

En los otros casos $p+q+w\le30$, $q\ge11$, $q=11$ implica $m\ge2$ y $q\le13$ implica $m\ge1$, con $0<s\le54$ por `Crag.short`. Si $B_*>0$ en un extremo, $m\ge0$ y $37m+\Delta\Phi\ge0$ por `bump`. En ese extremo $d>6.35$ y $11H\le37d-54$. Por las pendientes de $K$, a lo largo de todo ese paso
$$
       d\ge6.35-54/390,\qquad 11K(d)\le37d-54+103\cdot54/390 .
$$
En esa región pedimos $f\ge0$ por seguridad. Véanse `Glade.plane` y `shadow`.

Si $B_*$ se anula en ambos extremos, sea $Y=L/r$ al comienzo, $Y=z/r$ al final, con interpolación lineal. Así $H=2d+15Y$. Escribimos $E(p,q,w)=\max(0,p(9-p),p(9-q)-uv)$. En todo el segmento
$$
\begin{aligned}
 Y&\ge0,\quad d+2Y\le14,\quad K(d)\le2d+15Y,\\
 (q-p)d+(q-2p)Y&\le p(2q-27)+E(p,q,w)/390,\\
 -wd+(q-2w)Y&\le w(2q-27)+E(w,q,p)/390.
\end{aligned}                                                       \tag{12}
$$
Se evalúa la primera pareja en los dos extremos, como en `Glade.faces`, y la segunda por reflexión. En la proyección sobre $d$ imponemos
$$
                     sg\ge-\theta m,\qquad sf\ge2u-13v-\theta m .       \tag{13}
$$
Estos son precisamente los requisitos para (9). Se integran en cada subsegmento, por lo que no se precisa una condición de pendiente en un punto aislado. Los pasos con $s=0$ ya están cubiertos. La fracción final negativa tiene $B_*=0$ en los dos extremos por `Crag.Audit360.noBump`, que usa `Spire.vanish` y las ecuaciones de la ventana. Sólo se utiliza la proyección de la parte conservada.

## 6. Cálculo común y contradicción

`sweep135.py` toma $\theta=37$ si $K(0)<46$, y $51$ en otro caso. Elimina $Y$ en (12) comparando cada límite inferior con cada límite superior, conserva una cubierta exterior de los intervalos con unidad $10^{-5}$ y redondea las pendientes exigidas hacia arriba con esa misma unidad. Toma por separado los mayores requisitos de $g,f$ y los integra exactamente. Calcula una cota inferior para el mínimo en (11) y actualiza (10). Las ordenadas se expresan en unidades de $10^{-10}$. El programa no lee perfiles ni certificados externos.

`controls135.py` recibe las funciones propuestas y reconstruye las restricciones desde las ternas, en orden de suma total, con fracciones exactas. Verifica las intersecciones reales sin redondear, los extremos y cruces de las rectas de (11), el caso de $B_*>0$, las cotas de pendientes, la continuidad, la actualización de cada perfil y el mínimo final. Los perfiles se generan en el momento de la comprobación. Las 98 actualizaciones se reparten en 74 con $\theta=37$ y 24 con $\theta=51$. Se alcanzan como máximo 27 tramos de $K$. Se usan en total 1966 tramos de pares de pendientes después de unir los adyacentes iguales. El control recorre 73010 direcciones acumuladas antes de la última restricción dependiente de $K$. El mínimo obtenido es
$$
       \min_{0\le d\le8.5}(K_{98}(d)+5d)
           =\frac{126263885927}{2000000000}>62.5 .
$$
En el origen de cualquier pérdida se tiene $B_*=0$ y $3(x+L)\le25r$ por `Ness.leftSum`. En efecto, sumando las parejas con $p+w\le26-q$ y $q\ge14$ se usa $(q-16)(6q-91)\ge0$ para $q$ entero, como en C. De ahí
$$
 H+5d=(7x+8L)/r\le62.5 .
$$
Esto contradice (10) en la pérdida necesaria. Se obtiene (5), luego (4) y el resultado de la sección 1.

## 7. Reproducción y límites

Desde `notes-128-132`, con Lean 4.37.1, Python 3.10 o posterior sin optimización y una consola POSIX, ejecutar con un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 128 nota-128
cd nota-128
sha256sum --quiet -c SHA256SUMS
sh reproduce135.sh
python3 controls135.py
~~~

La reproducción usa un directorio limpio. Son seis módulos `Glade` y 36 consultas de axiomas que sólo registran `propext`, `Classical.choice` y `Quot.sound`. El verificador racional usa aserciones y exige ejecución sin optimización. Véanse [C](../../notes-21-103/notes/100-nueve-desde-2000.md) y [CXXVI](../../notes-125-127/notes/126-union-de-precios-por-niveles.md). Los lemas locales y la unión abstracta están comprobados en Lean. El cálculo de perfiles es externo y el ensamblaje de las ventanas, huecos y el paso a grafos se argumentan en papel. La [adenda CXXXI](131-clasificacion-360.md) mejora el umbral a 360 con cálculo finito.
