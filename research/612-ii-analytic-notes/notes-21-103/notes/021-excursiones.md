# Erdős 612(ii) · Excursiones, reserva de los flancos y cirugía de las cadenas centrales

**Ivaj · Nota XXI.** Trabajo asistido por IA. Se usan los resultados previos de Ivaj sobre la reducción escalar, los contactos y la reserva de marcas. Esta nota se ocupa de la demostración analítica. La clasificación computacional publicada en la v30 es independiente.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 21`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 21 --export nota-21` y entre en `nota-21`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultado

Para $t=9$ y $r\ge16$ obtenemos una ley de retorno para cadenas de longitud arbitraria, una reserva de extremo mayor y un precio que funciona al combinar ambos flancos. Sea $N=r-1$. Para $r\ge66$, pongamos
$$
 h_N=\min(\lfloor3N/4\rfloor,N-65),\qquad T_N=6N-h_N+12.
$$
Una palabra deficitaria exigiría **una misma cadena** que no se pagase con las reservas exteriores efectivas, ni con el nuevo precio de sus extremos rojos, ni con el potencial interior. En esa cadena habría un paso rojo con
$$
 \boxed{x<T_N,\quad z<T_N,\quad
 4x\le7N\Rightarrow q-w<6k,\quad
 4z\le7N\Rightarrow q-p<6k,}\qquad k=27-p-q-w>0. \tag{1}
$$
Si ambas premisas se cumplen se requiere además $3(q-9)<5k$. Desde $r=261$ se tiene $T_N=\lceil21N/4\rceil+12$. El criterio permite pasos positivos de tamaño arbitrario, rojos de las dos orientaciones y cualquier número de huecos. Para $16\le r<66$ siguen valiendo las condiciones de saldo y de transferencia, pero no se deduce (1) con este argumento.

Para las cadenas de suma a lo sumo 27 se da además una cirugía que preserva los contactos enteros. En un intervalo entre primeras y últimas apariciones se pueden dejar solo dos tipos con multiplicidad grande. En la zona central se obtiene la misma reducción para sumas hasta 28 si se conservan las condiciones laterales necesarias, con una limitación explícita para los contactos completos. **Falta descartar las cadenas que sobreviven.**

## 1. Marco

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $d=27r-9,\ N=r-1,\ K=3r-1$. Se consideran enteros positivos $a_i$ de periodo $n>0$, con $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ y $k_i=\lceil a_i/u_i\rceil$. Las condiciones de contacto son
$$
 k_i\le2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Los vecinos se cuentan por separado. Para un intervalo de cortes $i\to j$ se pone $J(i,j)=\sum_{i<s\le j}(u_s-9)$, desenrollando el ciclo. En una vuelta $J=3E$, con $E=\sum_{i=0}^{n-1}a_i-9rn$.

Se marca $X_i=(a_{i+1},a_i)=(A,B)$ si $A+B+9<14r$ y $A+B+\max(A,B)<d$. Dos marcas distan al menos tres. En un paso entre marcas a distancia tres se escribe
$$
 (a_i,\ldots,a_{i+4})=(B,x,y,z,R),\quad
 (u_{i+1},u_{i+2},u_{i+3})=(p,q,w),\quad m=p+q+w-27,
$$
$$
 X=(x,B),\qquad X'=(R,z)=(x-\alpha,B+\beta),\qquad
 \alpha=q-w,\quad\beta=q-p.
$$
El paso es rojo para $m<0$. Llamamos neutro al de $m=0$. Un hueco separa marcas consecutivas a distancia superior a tres. Un enlace va desde el final de un rojo hasta el comienzo del siguiente rojo, incluido el enlace de cierre. Puede ser vacío. Un intervalo tranquilo es cualquier intervalo entre marcas sin pasos rojos completos en su interior, incluidos los que tocan los extremos. Todos los enlaces son tranquilos. Usamos la banda $\max(A,B)\le8r-14,\ A+B\le10r-20$ de la nota XI, que contiene los dos cortes de cada rojo.

Las parejas necesarias son $qx\le pY,\ qz\le wY$, con
$$
 Y=x+z+(2q-27)r+9-q=2rq-y>0 .
$$
Para $m\le0$ se tiene $q\ge14$, y para $m\le1$ se tiene $q\ge12$. Si $m=-k<0$, las cotas usadas aquí son
$$
 3(x+z)\le25r-35,\qquad 2\max(x,z)\le15N .
$$
Para $14\le q\le18$ se tiene además
$$
 (2q-27+k)x\le p(2q-27)N,\qquad (2q-27+k)z\le w(2q-27)N. \tag{2}
$$
Se deducen sumando las parejas y volviendo a cada una, como en XVIII. Si $q\ge19$ basta $x+z\le(p+w)N$. Para el control de los pasos positivos con $7\le q\le12$ empleamos, en ese orden, $p+w\ge40,38,26,21,18,16$ de `Slice.lowSum`, consecuencia de las mismas parejas y la marca. Ninguna de estas cotas emplea el inventario de la v30.

## 2. Orden de las excursiones

En todo paso se tiene
$$ (x-B)-(R-z)=\alpha+\beta=3(q-9)-m. $$
Para $m\le1$ la caída es al menos ocho y para $m\le0$ al menos quince. En una cadena de $s$ pasos de suma a lo sumo 28, de los que $e$ tienen suma a lo sumo 27, la caída es al menos $8s+7e$. En particular no hay ciclos formados enteramente por estos pasos.

Dividimos los cortes en las tres regiones siguientes, en orden
$$
 A\ge 7r+16,\qquad \max(A,B)<7r+16,\qquad B\ge7r+16.
$$
La primera y la última son disjuntas por la marca. Un retroceso $z<B$ necesitaría $p>q$, lo que deja únicamente
$$
 (15,12,1),\quad (14,12,2),\quad (13,12,3),\quad (14,13,1).
$$
Sustituir cada opción en las parejas da $x\ge7r+28,\ R\ge7r+16$. Por reflexión, $R>x$ solo puede ocurrir por completo en la tercera región. En la primera $R<x$ estrictamente. La igualdad exigiría $(4,12,12)$ o $(2,13,13)$, incompatibles con $x\ge7r+16$ por las parejas y marcas. El resultado reflejado vale en la tercera región.

Así, el índice de región nunca decrece. En el centro $x$ no aumenta y $B$ no disminuye. Si los extremos de una cadena están en la región central, también lo están todos sus cortes y cada coordenada avanza en su dirección favorable al menos $2e$ en total. Los pasos que cruzan entre regiones se cuentan una sola vez.

### Regresos de la segunda coordenada

En una cadena donde todo rojo empieza con $x>7N$, los únicos rojos posibles son $(10,15,1)$ y $(9,16,1)$. En efecto, (2) fuerza $7(2q-27+k)<p(2q-27)$ para $q\le18$ y para $q\ge19$ basta $x+z\le7N$. Ambos rojos tienen $k=1$ y $\beta\ge5$. Un neutro tiene $\beta\ge2$. Para $m\ge1$, las cotas de $p+w$ cuando $q\le12$ y $p,w\ge1$ en los demás casos dan
$$ [R-x]_++[B-z]_+\le3m. $$
En particular, $3m+\beta\ge2\,{\bf1}_{m\le0}$ y $5m+\beta\ge2\,{\bf1}_{m\ge0}$. Sea $s$ el número total de pasos y $e,f$ los números con $m\le0$ y $m\ge0$, contando los neutros en ambos. Para extremos $(A,B),(C,D)$ resulta
$$
 3J+D-B\ge2e,\qquad 5J+D-B\ge2f,\qquad 4J+D-B\ge s .\tag{3}
$$
Lean demuestra (3) con $x>7N$ en todos los pasos. La extensión a exigirlo solo en los rojos se sigue del mismo cálculo. Cuando $D\le B$ se recupera al menos $s/4$. En una excursión que comienza por un ascenso de $B$, se toma el primer corte donde $B$ vuelve al nivel inicial o lo rebasa hacia abajo. Al reiniciar allí la operación, los intervalos pagados son disjuntos. Cuando no existe retorno se conserva el término de frontera. No se cobran por separado las excursiones anidadas.

### Una ley con dos pendientes hasta $2x>11N$

La función
$$
 Q(A,B)=2A+13B-[A+5B-57r/4]_+
$$
cumple
$$
 \boxed{37J\ge Q(A,B)-Q(C,D)} \tag{4}
$$
en toda cadena donde cada rojo arranca con $2x>11N$. Los pasos restantes pueden ser arbitrarios. La orientación opuesta se obtiene invirtiendo el orden y permutando las coordenadas. Por tanto si $C\le A,\ D\le B$ se gana al menos $(A-C+8(B-D))/37$. Cuando $4A+20B\le57r$ se gana al menos $(2(A-C)+13(B-D))/37$.

Para la prueba basta $2\alpha-13\beta\le37m$ y $\alpha-8\beta\le37m$, salvo cuando se conozca la rama activa. Con $m\ge0$ las únicas excepciones posibles a la primera son
$$
 (14,12,2),\quad(15,12,1),\quad(16,11,2),\quad(17,11,1).
$$
En ellas $4(R+5z)\ge57r$ por las parejas y las marcas, y basta la segunda desigualdad. Para $m<0$, (2) da $11(2q-27+k)<2p(2q-27)$ cuando $q\le18$. Para $q\ge19$ basta $p+w\ge6$. Solo requieren atención
$$
 (9,15,2),\qquad (10,15,1),\qquad (8,16,1).
$$
Se tiene entonces $4(R+5z)\le57r$ y basta la primera. Esto se comprueba directamente con las dos parejas. La suma cancela exactamente los valores de $Q$ en todos los empalmes. Las pruebas están en `SweepGate`, `SweepWing`, `SweepPath`, `SweepFace` y `SweepFinish`.

La constante del regreso por la primera rama se alcanza. Para $r=1000$, desde $(8000,500)$ se aplican $(12,14,1),(14,13,1),(14,13,1)$ y se llega a $(7963,500)$ con $J=2$. La hipótesis sobre los rojos importa. Para $r=205$ y $(x,B)=(1100,97)$, la terna $(11,14,1)$ da $R=1087,z=100$, y $Q(x,B)-Q(R,z)=-13>-37$. El mismo ejemplo funciona con $r=2u+5,\ x=11u,\ B=u-3,\ z=u$ para $u\ge6$. Las clases de las capas laterales son $u$ y la central $2r-u$. En ambos ejemplos se cierra la palabra escribiendo la segunda coordenada inicial, luego $x,y,z$ por cada paso, la primera coordenada final y dos letras $d$. En la unión las clases exteriores son uno. El programa adjunto verifica los dos casos numéricos con los contactos completos.

## 3. Reserva de entrada después de una cadena sin rojos

Recordemos la reserva física de las notas XI y XX. Definimos $K=3r-1$ y
$$
 M=\min(28r-18-2A-2B,d-2A-B,d-A-2B),\qquad
 h(A,B)=\frac{\max(r[M-30]_+,11r-12B)-4(A-B)}{4K}.
$$
Un hueco desde $X$ hasta $Y$ paga $h(X^*)+h(Y)$, donde $*$ intercambia las coordenadas. En una cadena marcada $X\to Y$ de pasos con $m\ge0$ se tiene $h(X)+J\ge B_0(Y)$ si $Y$ está en la banda de los rojos. La desigualdad reflejada utiliza $h(Y^*)+J$ y $B_0(X^*)$. El precio $B_0$ se da en (4) de XI, incluida en el paquete, y se formaliza como `Loop.feeAt` dividido por 42700.

Ponemos
$$
\begin{aligned}
 U&=(d-2A-B)/25,&V&=(14r-9-A-B)/13,\\
 V'&=(41r-27-3A-2B)/39,&
 W&=(542r-26A-169B)/793-1,\\
 W'&=W+\frac5{1037}[13B-A-r-8]_+,\\
 C&=\min(U,U\circ *,V,V',W')-21/4,\qquad
 B_1=\max(B_0,C).
\end{aligned}
$$
Se puede sustituir $B_0$ por $B_1$ en ambos extremos. La idea es hacer que la pendiente cambie al terminar el dominio de la terna neutra más eficaz.

**Demostración.** Primero $C\le h$. En efecto $C+21/4\le M/25$ y $2(A-B)\le d-M-3B$. Si $M\le30$ se usa que el máximo del numerador de $h$ es al menos $\max(0,11r-12B)$. Si $M>30$ se usa además que supera $r(M-30)$. Al sustituir y simplificar se obtiene la desigualdad, ver `covered`.

Para $m\ge1$, el aumento de cada entrada del mínimo es a lo sumo $m$, con una excepción inofensiva. Para $U,U\circ *,V'$ se comprueban
$$ 2\alpha-\beta\le25m,\quad \alpha-2\beta\le25m,\quad 3\alpha-2\beta\le39m. $$
Para $V$ se necesita $p-w\le13m$. La única excepción posible es $(15,12,1)$, pero entonces $B\le r$ por $11z\le x-3r-3$, $z=B-3$ y la marca inicial. Por tanto $V'\le V$ en el inicio y se puede usar $V'$. Para $W'$ los dos aumentos que hay que acotar son
$$ \frac{2\alpha-13\beta}{61},\qquad \frac{39(\alpha-4\beta)}{1037}. $$
Bastan los límites para $p+w$ del apartado 1. La variación de un máximo queda acotada por la mayor variación de sus dos funciones.

Si $m=0$, al inicio del paso el mínimo se realiza en $W'$. Se usa $3x-11B\le25r-11$ de `Loop.axis` y las tres alternativas de `Loop.firstZone`
$$
 \begin{array}{ll}
 x+z\le13r-65,&\max(x,z)\le12r-60,\\
 x+z\le12r-24,&\max(x,z)\le11r-22,\\
 x+z\le11r-11.&
 \end{array}
$$
Sustituyendo en las diferencias de las funciones afines, y separando los signos de $13B-x-r-8$, se obtiene $W'\le U,U\circ *,V,V'$ (lema `closed`). Siempre se tiene $2\alpha\le13\beta$. Además $\alpha\le4\beta$ excepto para $(12,14,1)$. En ese único caso, por la segunda pareja,
$$
 13z\le x+r-5=R+r+8 .
$$
En el corte final el término positivo de $W'$ se anula y $W$ no crece. Esto prueba $C(X')-C(X)\le m$ también en el caso neutro. Al sumar por los dos flancos y combinar con el precio anterior se obtiene la afirmación, sin cobrar cada neutro por separado. Lean usa la escala 4044300 en `SweepSurface` y `SweepSupport`.

## 4. Un precio interior para cualquier mezcla de ambos flancos

Para $N\ge15$ extendemos $h_N$ a $\min(\lfloor3N/4\rfloor,[N-65]_+)$. Usamos
$$
 \begin{aligned}
 c_N&=\min(38N,[48N-650]_+),\\
 f_N(v)&=\min(24v,20v+3N,c_N)+10\min(h_N,[v-6N+h_N]_+),\\
 P(A,B)&=\frac{f_N(A)-f_N(B)}{120}.
 \end{aligned}
$$
La pendiente en la primera zona paga los laterales pequeños. La última rampa paga los movimientos de la coordenada mayor. Los dos mecanismos pueden funcionar simultáneamente. Los coeficientes de $f_N$ no se ajustan por rangos de una tabla.

**Tres propiedades.**

* Para $m\ge0$ se tiene $P(X')-P(X)\le17m/20$. En efecto $f_N$ es creciente en sentido amplio, de Lipschitz a lo sumo 34. Se aplica la cota de movimiento inverso de (3), también válida para $m=0$.
* Para cualquier rojo, $P(X)\le B_0(X)$ y $-P(X')\le B_0((X')^*)$. En efecto, la cota superior que se necesita comparar en el primer extremo es
$$
 \frac{c_N+10h_N-\min(24B,20B+3N,c_N)}{120}.
$$
Si el mínimo se realiza en $c_N$ basta el precio $[\min(r+56,2r+15)/14-21/4]_+$. En los otros casos se usan también $B_0\ge(579r-428-28x-182B)/854-11/2$, $2x\le15N$, $3(x+z)\le25r-35$, $z\ge B+3$. Son desigualdades lineales al separar los mínimos, verificadas en `E612.Sweep.reserve` en `SweepRamp`. El otro extremo se obtiene por reflexión.
* En los rojos nunca aumenta $P$. Si $r\ge66$ y $x\ge T_N$ o $z\ge T_N$ se tiene además $P(X)-P(X')\ge k$.

Para probar la última afirmación basta el caso de $x\ge T_N$, pues la inversión cambia los signos de los precios e invierte los extremos. Tenemos $4x>21N$. Para $q\le18$, de (2) sale $21(2q-27+k)<4p(2q-27)$. Separando $k=1,2,\ge3$ y $q=14,\ldots,18$ se deduce lo siguiente
$$
 \begin{array}{ll}
 k=1:&(\alpha\ge12,\ x\le6N)\quad\text{o}\quad
      (\beta\ge5,\ 4z\le3N)\quad\text{o}\quad
      (\beta\ge6,\ 4z\le7N),\\
 k=2:&\alpha\ge12,\ x\le6N,\ \beta\ge6,\ 4z\le7N .
 \end{array}
$$
No hay otros valores de $k$. Para $q\ge19$ se necesita $p+w\ge6$, luego $q=19,20$. De $x+z\le7N$ en la primera pareja se deduce $p\ge6$ y queda $(6,19,1)$, que cumple la última alternativa para $k=1$. Esta deducción es `steep`. Si actúa la primera condición, la rampa final de $f_N$ aporta 120 unidades al menos porque $x\ge6N-h_N+12$. Con la segunda condición la primera pendiente da $24\beta\ge120$. Con la tercera la pendiente mínima de la parte inicial da $20\beta\ge120$. Para $k=2$ se suman los dos lados.

Un paso con saldo corregido $m+P(X)-P(X')<0$ tiene por ello las propiedades (1). Cuando $4x,4z\le7N$, se gana al menos $(\alpha+\beta)/6$ en el precio, de donde también $3(q-9)<5k$. Se mantienen todos los pasos con superávit en la suma.

## 5. Del periodo completo a una sola cadena

El resultado anterior de extracción `Spine.fromChecks` usa los contactos originales y la reserva física. Si $E<0$, obtiene una cadena marcada $X\to Y$ con al menos un rojo y
$$
 h(X)+J_{\rm total}+h(Y^*)<0 .
$$
En la formalización se usa la identidad `moment`, que convierte `debit` exactamente en $4K$ veces este saldo. La condición `Fault.joint` implica su negatividad. Esta etapa procede de las notas anteriores.

En la cadena elegida, sea $U\to V$ el tramo desde el comienzo del primer rojo hasta el final del último, con saldo $J$ y longitud $s$ en pasos. A la izquierda y la derecha solo quedan pasos no rojos. El apartado 3 da, en **esa misma cadena**,
$$
 \boxed{J+B_1(U)+B_1(V^*)<0.}\tag{5}
$$
Por el apartado 4 se deduce $J+P(U)-P(V)<0$. Al cancelar todos los empalmes, alguna terna debe tener saldo corregido negativo. Así se obtiene (1), incluso si hay varios cambios de dirección, varias series sin reserva local o largos enlaces.

La longitud de esta parte satisface
$$
 31s\le75r-124-9\left\lfloor 2\left[\frac{\min(r+56,2r+15)}{14}-\frac{21}{4}\right]_+\right\rfloor .
$$
En efecto, por `Loop.travelAll`, $31s\le5(D(U)-D(V))+9J$, con $D(A,B)=A-B$. Los extremos rojos dan $D(U)-D(V)\le15r-23$ y (5) da el entero $J\le-1-\lfloor 2[\min(r+56,2r+15)/14-21/4]_+\rfloor$. La prueba conjunta es `E612.Sweep.joint` y no exige elegir el punto inicial del periodo en un hueco.

La reserva $B_1$ es suficiente si **todas** las cadenas de primer a último rojo satisfacen la desigualdad opuesta a (5). El apartado 7 muestra el límite de esa afirmación.

## 6. Cirugía en rectángulos de anchuras

Aquí dejamos variar $t$. Escribimos $d=t(3r-1)$ y $C_q=(2q-3t)r+t-q$. Para una terna $p,q,w$ con $q\ge\max(p,w)$ se consideran las dos restricciones
$$
 (q-p)\left\lfloor\frac{x-1}{p}\right\rfloor\le B+C_q,\qquad
 (q-w)\left\lfloor\frac{z-1}{w}\right\rfloor\le R+C_q. \tag{6}
$$
Son necesarias por los contactos en $x,z$. La primera solo utiliza el corte inicial y la segunda solo el final. El primer miembro de cada una se puede expresar usando un entero $j\ge0$ con $x\le(j+1)p$ o $z\le(j+1)w$ respectivamente.

**Exactitud.** Supongamos $p+q+w\le3t<2q$ con $p,w>0$. Entonces $p+w<q$ y $C_q<(q-p-w)r$. Por `Contacts.criterion` las dos restricciones son suficientes y necesarias para los tres contactos si los laterales exteriores $B,R$ tienen clase a lo sumo $r$. Las clases de $x,z$ son incluso menores que $r$ por `Contacts.noConflict`. Por consiguiente, en una cadena completa de este tipo la condición exterior se satisface automáticamente en cada unión interior. De hecho $x+z\le(r-1)(3t-q)$, por lo que $y=d+q-x-z$ es positivo. Para $t=9$ y $r\ge16$ las dos marcas y $y\le2d$ son también automáticas (`Corridor.nine`). Estos hechos permiten conservar los empalmes exteriores al dejar fijos el primer y el último paso. Los contactos con las capas ajenas al intervalo reciben exactamente las mismas anchuras y excesos de frontera.

**Regla de intercambio.** En una cadena con $\alpha,\beta\ge0$ la primera restricción se facilita al avanzar, mientras que la segunda se facilita al retroceder. Si dos pasos consecutivos comparten $q$ y tienen $p_1\le p_2,\ w_1\ge w_2$, se pueden aplicar en orden inverso. El primero nuevo tiene más facilidad de entrada que el primero antiguo, y el último nuevo tiene más facilidad de salida que el último antiguo. Para las otras dos comprobaciones se emplea la monotonía. Así, dentro de un bloque con $q$ y $p+w$ fijos, se puede ordenar $p$ de mayor a menor.

**Regla de sustitución.** Si la cadena se escribe $lms$ y cada tipo de terna de $m$ aparece también en $l$ y en $s$, entonces se puede reemplazar $m$ por cualquier sucesión de sus tipos que tenga el mismo desplazamiento $(\sum\alpha,\sum\beta)$. Cada tipo pasa ya la primera desigualdad en el inicio de $m$ y todavía pasa la segunda en su final. Toda ordenación nueva se mueve dentro de ese rectángulo. Conservar el desplazamiento conserva los dos cortes. Los excesos centrales determinan las letras $y$ y las ecuaciones de las demás ternas se siguen de $R=x-\alpha,\ z=B+\beta$. En particular la validez exterior no cambia para la sustitución exacta. La longitud puede variar. Una variación no positiva de $\sum(p+q+w-3t)$ no aumenta el exceso total $3(\sum a_i-rtn)$ al volver a cerrar.

Para $t=9$ se puede aplicar (6) a **toda** la región central de una cadena de suma a lo sumo 28 porque los movimientos allí son monótonos. En ese caso el resultado general de la sustitución es una cadena de desigualdades (6). Al incluir sumas 28 no se garantiza que conserve las marcas y los contactos completos. La implicación que se utiliza va de la palabra física a las restricciones. Para sumas hasta 27, $q\ge14$ y vale el argumento exacto anterior, incluso fuera de la región central.

**Dos multiplicidades libres.** Sea $H$ el número de tipos distintos y $M$ una cota entera positiva de todas las componentes de movimiento, no negativas y con suma positiva en cada tipo. Se fijan las primeras y últimas apariciones. Quedan a lo sumo $2H+1$ intervalos para la regla de sustitución. En cada intervalo se minimiza el coste entre los vectores de recuentos de sus tipos con el desplazamiento dado. A igualdad de coste se elige el menor vector en orden lexicográfico. El mínimo existe, pues el número de pasos está acotado por la suma de las dos componentes del desplazamiento.

Si tres recuentos en orden son al menos $M^2$, con vectores $u,v,w$, se consideran los coeficientes
$$
 \det(v,w),\quad\det(w,u),\quad\det(u,v).
$$
Dan una relación entera de módulo a lo sumo $M^2$ por coeficiente. Cuando los dos primeros vectores son proporcionales basta usar los valores de una coordenada no nula, con signos opuestos y tercer coeficiente cero. Se elige el signo de la relación para descender en coste o, si no cambia, descender lexicográficamente. Los recuentos permanecen no negativos. La contradicción deja como máximo dos recuentos por intervalo de tamaño al menos $M^2$. Para $t=9$ basta $M=25$, incluso en las cadenas centrales de suma hasta 28. Se pueden agrupar todas las copias de un tipo. En la versión exacta se mantienen las primeras y últimas apariciones fijadas, necesarias para no cambiar los contactos con el exterior.

Este es un límite independiente del rango para cada cadena monótona, no para el número total de tales cadenas a lo largo del periodo. Las hipótesis de exactitud son igualmente válidas para $5\le t\le8$ si se cumple $p+q+w\le3t<2q$. No se deduce de ello la clasificación de esos multiplicadores.

## 7. Controles de alcance

Se usan las series de la nota XX y una variante nueva, con $r=10^6,\ H=740000$. Se parte de $((d+1-H)/2,H)$, se escriben $x,y,z$ por paso y al llegar a la diagonal se refleja la lista en orden inverso, intercambiando $p,w$. La letra inicial $H$ completa el periodo con exceso uno. Las listas de ternas y recuentos están en `controls22.py`. Dentro de una serie, en cada una de las tres aristas se comprueba una desigualdad suficiente para que las dos clases sumen a lo sumo $2r$, por ejemplo $q(x+p-1)+py\le2rpq$. Los índices de inicio y fin bastan, pues la condición es afín en el índice de la serie. En las uniones se comprueban los techos exactos. Se comprueban también las anchuras, los excesos, la diagonal y las marcas. Este control utiliza pocas series, sin generar los millones de letras.

Al primer ejemplo `big` se le aplica en el segundo la inserción de la nota XX. Para el tercero se cambian solo dos series consecutivas del primero. Los 97 899 pasos $(11,14,2)$ y los 28 511 pasos $(9,15,2)$ pasan a ser
$$
 33000\,(12,14,2),\quad 51899\,(11,14,2),\quad 40511\,(9,15,2).
$$
El desplazamiento total de estas series no cambia. Cambia dónde comienza el primer rojo. En la primera mitad se ganan 33 000 unidades de saldo antes del rojo y se pierden 12 000 más en los rojos. La variación de $E$ es por tanto $2(33000-12000)/3=14000$.

| Capas | $E$ | Pérdida roja | Saldo XI | Saldo con $B_1$ |
|---:|---:|---:|---:|---:|
| 5 013 229 | 38 422 | 652 442 | −79 143 | 1 698 |
| 5 493 241 | 6 498 456 | 652 442 | −79 143 | 1 698 |
| 5 007 229 | 52 422 | 676 442 | −82 683 | −12 375 |

Se redondea la cota del enlace al primer entero permitido por su residuo de $J$ módulo tres. En estos controles, si el primer extremo rojo es $(x,B)$, el residuo del enlace es $2(x-B)$ módulo tres. Se sigue de la identidad de las ternas o de `Spacing.congruent`. Los dos primeros saldos nuevos antes del redondeo son $45725187/26962$ y el último es $-333666813/26962$. El primer extremo cambia de $(5209206,1034828)$ a $(5365206,962828)$. **El tercer ejemplo refuta que baste siempre el cobro por $B_1$ en los extremos rojos.** Su saldo físico es positivo. Ninguno de los ejemplos refuta la cota de diámetro ni cumple simultáneamente las condiciones de fallo del teorema conjunto.

## 8. Auditoría y problema pendiente

El paquete contiene las 87 dependencias necesarias, 16 módulos nuevos y `Audit22.lean`. Las 73 consultas de axiomas de los módulos nuevos devuelven solo `propext`, `Classical.choice` y `Quot.sound` o un subconjunto. Compila con Lean 4.37.1 y `Std`. Las instrucciones, en una extracción limpia, son

```sh
sha256sum -c SHA256SUMS
sh reproduce22.sh
```

Los lemas de movimiento y retorno se formalizan para cadenas abstractas en `SweepPath` y `SweepFinish`. `E612.Sweep.joint` parte de las condiciones físicas y prueba el ensamblaje del periodo y de las dos reservas, incluida la localización del paso interior. `SweepDoor` formaliza la equivalencia de contactos y las clases de empalme. `SweepBox`, `SweepTrade` y `SweepLift` cubren el rectángulo, la sustitución, el intercambio y la extracción desde las palabras para $t=9$. `SweepMinor` prueba la relación entera y el descenso con tres recuentos grandes. El argumento de agrupar entre primeras y últimas apariciones, elegir el mínimo lexicográfico y reinsertar las letras en la palabra se ha dado en papel. Los controles de ejemplos se comprueban aparte con Python 3 y no se utilizan en los teoremas generales.

En el paso pendiente las cadenas entre extremos rojos pueden alternar regiones de movimiento monótono con pasos de suma al menos 29. La cirugía controla el interior de cada región elegible, pero el número de regiones puede crecer con $r$. Para cerrar por esta vía hay que conservar el excedente de la entrada y de la salida al recorrer esos cambios, o demostrar que la minimización del coste los elimina. La nueva desigualdad (5) por sí sola no basta. Queda abierta la demostración analítica completa para $t=9$ y la clasificación general, incluida la explicación de la excepción $(r,t)=(12,10)$.
