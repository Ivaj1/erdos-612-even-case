# Erdős 612(ii) · Reservas de los dos extremos en ocho y nueve

**Ivaj · Nota CXXIV.** Con asistencia de IA en investigación, experimentación, formalización, controles y exposición. Se utilizan la identidad de energía de [LVII](../../notes-21-103/notes/057-siete-150.md) y el reparto de aristas de [CXXII](122-nueve-franja-ancha-y-balance-global.md). La alternancia de CXXIII se sustituye aquí por dos indicadores, uno de pasado y otro de futuro. Se evita la comprobación de pendientes sobre ternas de las dos notas anteriores. El argumento usa desigualdades simbólicas y algunos casos de excesos pequeños. No requiere el inventario por rango ni el cálculo geométrico externo.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. El resultado

Sean $t\in\{8,9\}$, $r\ge16$ enteros, $d=t(3r-1)$ y $a$ una palabra escalar admisible de periodo $N>0$. Ponemos $E=\sum_{i=0}^{N-1} a_i-rtN$. Usamos $1\le a_i\le2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
La suma cuenta ambos vecinos con multiplicidad. La prueba en palabras utiliza las parejas $a_i/u_i+a_{i+1}/u_{i+1}\le2r$, implicadas por estas condiciones.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Marcamos el corte $i$ si $2(a_i+a_{i+1})<d$ y recorremos los cortes mediante la permutación $i\mapsto i+3\bmod N$. Un tramo abierto es una sucesión maximal de cortes marcados con un corte sin marcar antes y después. Una órbita enteramente marcada es cerrada. Un paso enlaza dos cortes marcados consecutivos en la permutación. En la ventana
$$
 (L,x,y,z,R)=(a_i,\ldots,a_{i+4}),\quad
 (p,q,w)=(u_{i+1},u_{i+2},u_{i+3})
$$
el paso va de $S=(x,L)$ a $T=(R,z)$. Escribimos $(A,B)^*=(B,A)$,
$$
 m=p+q+w-3t,\qquad c=rm+t-q,\qquad \theta={\bf1}_{r=16}.
$$

En cada tramo abierto que tenga pasos $m\le\theta$ guardamos el intervalo **desde el primero hasta el último, incluidos ambos**. Se conservan todos los superávits que haya entre ellos. Sea $\mathcal J$ la familia de estos intervalos, $M=|\mathcal J|$, $H=\sum_{J\in\mathcal J}\sum_{i\in J}m_i$. Para un intervalo $J$ sean $S_J$ su corte inicial y $T_J$ su corte final. Los tramos abiertos sin tales pasos y las órbitas cerradas no requieren cargos.

Se usa $\theta=1$ cuando $r=16$ para ambos multiplicadores y $\theta=0$ desde $r=17$. El precio $W$ está en la sección 3. Sea $g(A,B)=W(A,B)-(A-B)/3$. Se prueba en `Sorrel.transport` la desigualdad
$$
 \boxed{ (3r-1)E\ \ge\
     (r-1/3)H+\sum_{J\in\mathcal J}(g(S_J)+g(T_J^*)) .}              \tag{1}
$$
Vale para toda mezcla desde $r=16$. No hay una condición sobre la densidad de ventanas de cuatro capas. Los dos créditos de cada intervalo se cuentan una sola vez y pueden compensar pérdidas en otros intervalos.

Desde $r=26$ se obtiene una expresión más sencilla. Sean
$$
 C_8(r)=\frac{r^2-22r+25}{12},\qquad
 C_9(r)=\frac{\min\{3r^2-11r+566,\ 9r^2-235r+232\}}{84}.
$$
Entonces $C_t(r)>0$ y
$$
 \boxed{(3r-1)E\ge (r-1/3)H+2C_t(r)M.}                            \tag{2}
$$
En particular se tiene la cota para $H\ge0$, incluso con un número arbitrario de pérdidas y de pasos neutros en el interior. Un déficit exigiría
$$
          -H> \frac{2C_t(r)}{r-1/3}\,M .
$$
El coeficiente es asintótico a $r/14$ para nueve y a $r/6$ para ocho. Son `uniform`, `covered`, `noLoss` y `necessary`. La nota CXXIII ya permitía otro tipo de cobertura para ocho. Aquí la familia que excedía aquel presupuesto tiene $H=0$.

**Alcance.** Para $t\in\{8,9\}$, (1) vale desde $r=16$ y (2) desde $r=26$, en ambos casos para toda palabra admisible. Falta probar que el lado derecho de (1) sea siempre no negativo o aprovechar reservas adicionales cuando sea negativo. La sección 6 muestra la insuficiencia de (2) incluso en palabras admisibles con gran superávit.

## 2. Geometría de los pasos

Tenemos
$$
 L=z+p-q,\quad R=x+w-q,\quad x+y+z=3tr-t+q,\qquad
 qx+py\le2rpq,\quad qz+wy\le2rqw .
$$
Para $D(A,B)=A-B$ y $\Delta f=f(T)-f(S)$ se cumple la identidad
$$
 \Delta D=m+3t-3q,\qquad c-\Delta D/3=(r-1/3)m.                    \tag{3}
$$

Puesto que $2y\ge3tr-6$ y $2rq-y>0$, se tiene $q\ge6$ para ocho y $q\ge7$ para nueve. De la suma $q(x+z)\le(p+w)(2rq-y)$ resulta, si $p+q+w\le j$ y $j>2q$,
$$
 2q((3t-2q)r+q-t)\le(j-2q)((4q-3t)r+6).
$$
Para ocho, sustituyendo los posibles enteros inferiores en la desigualdad para $j=30,26,25,24$ y usando directamente las parejas si $j=24,q=12$, se obtiene
$$
 m\le6,2,1,0\quad\Longrightarrow\quad q\ge9,10,11,13
$$
respectivamente. Para nueve se usan $j=31,30,29,28,27$ y se obtiene
$$
 m\le4,3,2,1,0\quad\Longrightarrow\quad q\ge9,10,11,12,14 .
$$
Son `eight` y `nine`.

Estas cotas y $p,w\ge1$ dan $3\Delta D\le7m$ en los dos multiplicadores. El precio
$$
                       P_{\rm circ}=(9r+4)D/21
$$
cumple $\Delta P_{\rm circ}\le c$ por (3). Es `full`. Este precio se usa sólo en órbitas cerradas, donde no hay reservas de entrada o salida que respetar.

## 3. El precio de los flancos

Escribamos $U=3tr/2-2t+2-A-B$. En los dos multiplicadores trabajamos con
$$
  W_0(A,B)=
   \begin{cases}
       (r-3)[U]_+/12 & t=8,\\
       (r-3-\theta)[U]_+/14 & t=9 .
   \end{cases}
$$
Tomamos $W=W_0$ para ocho. Para nueve sea $\lfloor x\rfloor_{168}=\lfloor168x\rfloor/168$ y pongamos
$$
\begin{aligned}
  Z(A,B)&=(r-4)\left(\frac{U-3r/28}{13}+\frac{[U-13B]_+}{80}\right),\\
  W(A,B)&=\max(W_0(A,B),\lfloor Z(A,B)\rfloor_{168}) .
\end{aligned}                                                       \tag{4}
$$
La corrección crece cuando la segunda anchura es pequeña. El redondeo se incluye para que la fórmula coincida con la de Lean. Se conserva la orientación del corte. En la salida se emplea $-W(T^*)$.

Tenemos $0\le W(A,B)\le\mathcal B(A,B)$ con
$$
 \mathcal B(A,B)=\frac{r-1}{10}\,[U+[B/r-2]_+]_+ .
$$
Es la reserva de LVII. Basta $1/13+1/80<1/10$. En el código `depth` es $2U$, `W` está multiplicado por 168 y `delta` representa $43680 Z/(r-4)$ para anchuras positivas.

**Transferencia en $m>\theta$.** Se tiene $\Delta U=p-w$. Las cotas de la sección 2 dan $c\ge0$ y $\Delta W_0\le c$. En ocho se usan
$$
 p-w\le12m,\quad 13(p-w)\le12(16m+8-q).
$$
En nueve para $r\ge17$ bastan $p-w\le14m$ y $p-w\le17m+9-q$. Si $r=16$ se aplica $12(p-w)\le14(16m+9-q)$ para $m\ge2$. La elección de $\theta$ mantiene en el intervalo interior todos los pasos de suma 28 cuando $t=9,r=16$. En particular no se supone que su coste sea positivo. Son `ratio` y `flatStep`.

Para la corrección de nueve escribimos $\delta=43680 Z/(r-4)$ y usamos
$$
 \Delta\delta\le b=3360(p-w)+546[q-w+14(p-q)]_+ .
$$
Si $r=16$ y $m\ge2$, $12b\le43680(16m+9-q)$. Para $r\ge17$ se necesitan
$$
 \Delta\delta\le43680m,\qquad
 13\Delta\delta\le43680(17m+9-q).                                   \tag{5}
$$
Sustituyendo $p=27+m-q-w$ en $b$ y usando las cotas de la sección 2, las dos desigualdades valen directamente para $m\ge4$. Al separar $m=3,2,1$ las únicas excepciones que se han de tratar son
$$
 (19,10,1),\ (16,11,2),\ (17,11,1),\ (13,12,3),\
 (14,12,2),\ (15,12,1),\ (14,13,1).
$$
En todas ellas la primera pareja y las ecuaciones de las anchuras implican $U(T)\le13z$. Desaparece el término positivo en la llegada. Con $3360(p-w)$ en lugar de $b$, (5) vale en todas salvo $(15,12,1)$. En ésta las dos parejas dan además $2U(T)\le3r$, así que $Z(T)\le W_0(T)$. Allí basta la transferencia de $W_0$.

Multiplicando la primera cota de (5) por $r-17$ y sumando la segunda, se obtiene $\Delta Z\le c$ fuera del último caso. Al ser $168c$ entero, el redondeo de (4) respeta esta transferencia. El máximo también la respeta. Se concluye
$$
          m>\theta \quad\Longrightarrow\quad \Delta W\le c            \tag{6}
$$
por `away`, `exceptionalEnd`, `scalar`, `speed` y `shield`. Por reflexión también es válida para $-W(\cdot^*)$.

## 4. Suma cíclica

En un tramo abierto sean $A_i$ la existencia de un paso con $m\le\theta$ desde $i$ en adelante y $B_i$ su existencia estrictamente antes de $i$, sin cruzar un corte sin marca. Para un paso entre marcas, $j=i+3$, las reglas son
$$
 A_i=[m_i\le\theta]\lor A_j,\qquad B_j=B_i\lor[m_i\le\theta].
$$
El intervalo guardado consta de los pasos con $A_i\land B_j$. Se definen estos predicados por recorridos finitos. `recurrence` y `past` dan las reglas, incluso al atravesar el origen del periodo. La pertenencia a una órbita cerrada es la misma en ambos extremos del paso por `ringStep`.

Usamos un precio $P_i$ en cada corte. Vale cero sin marca y $P_{\rm circ}$ en una órbita cerrada. En los demás cortes marcados se usa
$$
 P_i=\begin{cases}
  W(S) & \neg B_i,\\
  D(S)/3 & B_i\land A_i,\\
  -W(S^*) & B_i\land\neg A_i .
 \end{cases}
$$
En un tramo sin intervalos guardados se mantiene $W$. Fuera del intervalo, cada paso entre marcas satisface $P_j-P_i\le c_i$ por (6) o por el caso cerrado. En el intervalo, (3) da exactamente
$$
 c_i-(P_j-P_i)=(r-1/3)m_i+
 {\bf1}_{\neg B_i}\,g(S)+{\bf1}_{\neg A_j}\,g(T^*).                \tag{7}
$$
El término de la izquierda de (7) incluye los dos créditos si el intervalo tiene sólo un paso. La diferencia entre el indicador de primer paso y el de último es la variación del indicador de $A\land B$ en los tramos abiertos, prolongado por cero. Al sumar, las dos cuentas son iguales a $M$ por `continuity` y `counts`.

Para comprobar los extremos, recordemos brevemente el reparto de LVII. Con $\rho=2(1+1/r)/r$, la contribución de una capa de anchura $a$ y exceso $p$ a la arista con su vecina $b$ es
$$
 p v^2+(2(a+b)-d)v/r,\qquad v=1-a/(rp).
$$
Los dos aportes de la capa suman $2(1+1/r)(p-a/r)$. Sumando todas las capas se obtiene $\rho(3r-1)E$. Una arista sin marca tiene contribución total no negativa por la desigualdad de pareja.

Si ambos cortes están marcados, se asignan al paso los aportes interiores de las dos aristas extremas y las dos aristas centrales completas. Suman $\rho c_i$. Si sólo está marcado el primero se asignan el aporte de $x$ a la arista inicial, la arista $xy$ y la mitad de $yz$. Se alcanza al menos $\rho\mathcal B(L,x)$ por `Harbor.spare`. Con sólo el último se obtiene por reflexión al menos $\rho\mathcal B(R,z)$. Sin marcas la asignación es cero. Las marcas distan al menos tres posiciones por la condición de las ternas. En efecto, a distancia uno o dos la suma de las dos parejas marcadas sería menor que $d$ y contendría tres anchuras consecutivas. En una arista marcada se emplean exactamente sus dos aportes y en otra a lo sumo una arista completa o dos mitades. `Harbor.allocation` verifica el reparto y el signo del resto.

En la entrada el precio es $W(T)\le\mathcal B(R,z)$. En la salida, $-P_i\le\mathcal B(L,x)$, también si no se guardó intervalo pues en ese caso $P_i\ge0$. Por tanto en toda posición la asignación dividida por $\rho$ cubre $P_j-P_i$ más el lado derecho de (7) si corresponde, o sólo $P_j-P_i$ en las demás. Al sumar, los precios se cancelan porque el avance de tres es una permutación. Esto prueba (1). El ensamblaje está en `SorrelAudit`, `localStep`, `award`, `stepSum`, `balance` y `transport`. La deducción de parejas desde contactos usa `HalfCore.fromChecks`.

## 5. Una constante por extremo

Sea ahora $r\ge26$. En el primer paso de cada intervalo, y también reflejando el último, $m\le0$. Sean $h_0=2q-3t>0$ y $J_0=2rq-y>0$. De $q(x+z)\le(p+w)J_0$ y $p+w\le3t-q$ resulta
$$
 h_0J_0\le q(h_0r+t-q).
$$
Usando primero la pareja de $x$ y luego las dos juntas,
$$
 x\le p\left(r-\frac{q-t}{h_0}\right),\qquad
 x+z\le(p+w)\left(r-\frac{q-t}{h_0}\right).
$$
Sea $s=x+L=x+z+p-q$. Para ocho, si $q=13$ entonces $p\le10$, $p+w\le11$ y se obtiene $x\le10r-25$, $s\le11r-31$ por integridad. Si $q\ge14$ bastan $x\le9r$, $s\le10r-5$, que implican las dos cotas anteriores.

Para nueve con $q=14$ se tienen $x\le12r-60$, $s\le13r-67$. Con $q=15$ se tienen $x\le11r-22$, $s\le12r-28$. Con $q\ge16$ bastan $x\le10r$, $s\le11r-6$, que implican las cotas de $q=15$. En todos los casos
$$
 g(x,L)\ge\frac{r-3}{\ell}(3tr/2-2t+2-s)-\frac{2x-s}{3},
 \qquad \ell=12\ \text{para ocho},\quad \ell=14\ \text{para nueve}.
$$
El lado derecho decrece por separado en $x$ y en $s$. Sustituyendo las cotas se obtiene $C_t(r)$ de (2). La positividad se ve desarrollando en $r-26$. Por `heights`, `eightBounds`, `nineBounds`, `start8`, `start9`, `floors`, `positive` y `account` se llega a `uniform`. El signo de la suma interior puede variar de un intervalo a otro.

Por ejemplo, en el control de CXIX con $t=9$, $r=325$, $q=16$ y 83 capas hay $M=1$, $H=-75$. La cota (2) da $-16877$ y la cota (1) da $1003047/7$. La palabra tiene $E=63199$. La familia de ocho de CXXIII, con un número arbitrariamente grande de pasos $(10,13,1)$, tiene $H=0$ y queda cubierta directamente por (2).

## 6. Por qué importa el orden de las dos anchuras

Damos una familia admisible con saldo negativo al sustituir $W$ por $W_0$ en (1). La corrección (4) recupera el signo en toda la familia.

Fijemos un entero $h\ge1$, $r=2000h$, $t=9$, $d=54000h-9$. Empezamos con la lista $(2d,2d,h)$ y el estado $(X,B)=(15400h,h)$. En cada paso de tipo $(p,q,w)$ ponemos $z=B+q-p$, añadimos las tres anchuras $(X,d+q-X-z,z)$ y reemplazamos $(X,B)$ por $(X+w-q,z)$. Cada fila prescribe $kh$ pasos consecutivos. Las columnas tercera y cuarta indican el estado al comienzo de la fila dividido por $h$. Las dos últimas verifican las holguras definidas debajo.

| $p,q,w$ | $k$ | $X/h$ | $B/h$ | $e_1$ | $e_2$ |
|---|---:|---:|---:|---:|---:|
| 11, 15, 1 | 95 | 15400 | 1 | 4059 | 14714 |
| 12, 14, 1 | 284 | 14070 | 381 | 60 | 21 |
| 9, 15, 1 | 31 | 10378 | 949 | 3 | 32 |
| 9, 15, 2 | 92 | 9944 | 1135 | 4281 | 7519 |
| 8, 15, 2 | 64 | 8748 | 1687 | 28 | 31 |
| 7, 16, 2 | 38 | 7916 | 2135 | 13491 | 40 |
| 7, 15, 3 | 78 | 7384 | 2477 | 71 | 60 |
| 6, 16, 3 | 21 | 6448 | 3101 | 13952 | 5404 |
| 6, 15, 4 | 85 | 6175 | 3311 | 129 | 24 |
| 4, 17, 4 | 14 | 5240 | 4076 | 4068 | 20762 |
| 5, 15, 5 | 40 | 5058 | 4258 | 580 | 6580 |

Tras $842h$ pasos se alcanza $(4658h,4658h)$. Se recorren las filas en orden inverso intercambiando $p$ y $w$, con las mismas multiplicidades. Se llega a $(h,15400h)$. Se añade $(h,2d,2d)$ y se cierra el periodo.

Verificamos la admisibilidad. En una fila con estado inicial $(X,B)$ y final $(X',B')$ se tiene $X\le pr$, $B'\le wr$ por sustitución. La primera coordenada decrece y la segunda crece. Por ello los conteos de las dos capas laterales de las ternas son como máximo $r$. Para la pareja con el centro, la condición de que la suma de los dos cocientes sea a lo sumo $2r-2$ es más exigente en el primer paso para $x$ y en el último para $z$. En efecto, al despejar los términos quedan las dos desigualdades
$$
\begin{aligned}
 p((2q-27)r+B)-(q-p)X &\ge p(p-9+2q),\\
 w((2q-27)r+X')-(q-w)B' &\ge w(w-9+2q).
\end{aligned}
$$
Los $e_i$ son las diferencias izquierda menos derecha para $h=1$. Los lados izquierdos son proporcionales a $h$ y los derechos son constantes positivas. En el reflejo se intercambian. Redondear hacia arriba los cocientes conserva la cota $2r$ para la suma de conteos. En los empalmes se juntan capas laterales de conteo a lo sumo $r$. Los dos extremos de anchura $h$ y las copias de $2d$ tienen conteo uno. Las identidades del paso dan excesos $p,q,w$ para cada terna y los exteriores son positivos. Todas las anchuras están entre $1$ y $2d$. Las sumas de conteos aseguran los contactos.

En la primera mitad $X+B$ no crece, pues $p\ge w$, y en la segunda se refleja. El máximo es $15401h<d/2$. Las capas centrales superan $d/2$ por $y=d+p-X-B$, así que las únicas marcas son los estados descritos. Todos los pasos tienen $m\le0$. En la primera mitad la suma de $m$ es $-834h$ y la de $q-9$ es $4855h$. Incluyendo las seis capas exteriores resulta
$$
 N=5052h+6,\qquad M=1,\qquad H=-1668h,\qquad E=333712h-72>0 .
$$
En los dos extremos orientados se evalúa el mismo estado $(15400h,h)$. Si $L_0$ y $L_1$ son los lados derechos de (1) con $W_0$ y con $W$ respectivamente, se tiene
$$
\begin{aligned}
 168L_0&=-3696000h^2-3234408h+1152<0,\\
 260\cdot168 L_1&\ge32597904000h^2-1030745568h+499450>0 .
\end{aligned}
$$
Las fórmulas escalares y los signos se prueban en `calibration` y `restored`. La construcción y su admisibilidad paramétrica se han demostrado aquí en papel. `controls131.py` forma independientemente las palabras con $h=1,2$ y comprueba todos los contactos y cuentas. Para $h=1$ hay 5058 capas, $L_0=-288719/7$ y $L_1=60707035/84$. El ejemplo descarta que el precio sin corrección baste por sí solo para certificar el signo.

## 7. Alcance y reproducción

La desigualdad (1) vale también para $16\le r<26$. No se ha probado allí la estimación positiva por extremo de la sección 5. Desde $r=26$ la desigualdad (2) localiza la pérdida neta necesaria en el interior de los intervalos. La cuestión abierta es cómo cubrirla en general con los dos créditos de (1), la energía restante de las aristas o una combinación de ambas. No se deduce el signo universal de los ejemplos de la sección 6. Tampoco se ha extendido la fórmula a $t=10$. Como controles independientes, las palabras de CI para diez dan $E=-1$ en los rangos $10,11,13,14,15,16$ y $E=0$ en una palabra de 122 capas para el rango 12. Esto último no excluye otros periodos deficitarios por vía analítica.

Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, desde `notes-119-124` ejecutar

~~~sh
set -e
python3 verify.py --export 124 nota-124
cd nota-124
sha256sum --quiet -c SHA256SUMS
sh reproduce131.sh
~~~

El paquete incluye 23 módulos de prueba, 14 nuevos en `E612.Sorrel`, y 57 consultas de axiomas. Dos no usan axiomas, tres usan sólo `propext` y las 52 restantes usan `propext`, `Classical.choice` y `Quot.sound`. La compilación limpia compara las consultas y la salida de los controles racionales con los archivos incluidos. No se recompila la clasificación global ni la equivalencia de grafos a palabras.
