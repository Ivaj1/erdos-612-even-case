# Erdős 612(ii) · Una terna común para las dos velocidades

**Ivaj · Nota LXXXVIII.** Asistencia de IA en investigación, experimentación, programación, formalización y exposición. Se utilizan la reducción de Ivaj a palabras y las notas LXXI, LXXIV, LXXVIII, LXXXIII, LXXXIV y LXXXVII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 88`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 88 --export nota-88` y entre en `nota-88`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

En cada intervalo de diferencias de anchura se puede escoger **una sola ventana para cada pendiente del precio**. Se escoge la que maximiza el tiempo ajustado por unidad de diferencia consumida. En su extremo es lícito comparar el precio con una pendiente mayor a la entrada o con una pendiente menor a la salida. Esta regla usa las dos velocidades de la misma terna, comprende los saltos y se conserva al concatenar intervalos. La prueba es analítica y está formalizada en Lean para cualquier número de ventanas, pendientes e intervalos.

La aplicación siguiente incluye un cálculo racional externo. Sean $t=9$, $r\ge16$, $(X,Y)$ una marca superior con $2X\le15r$, $W(X,Y)=X+G_r(Y)$ como en LXXXIII y $b$ el presupuesto doble. Pongamos $h=b/(2r)$ y $u=W(X,Y)/r$. **Se paga cualquier descenso posterior, incluida su fracción del cruce**, si
$$
\boxed{\quad h\ge\frac{1279}{4000},\qquad
u+\frac72h\ge12+\frac72\frac{1479}{4000},\qquad
u+40h\ge12+40\frac{1479}{4000}.\quad} \tag{1}
$$
La regla cubre en particular la llegada de cuatro tramos de LXXXVII para la cual fallaba el método de las dos proyecciones independientes.

La evaluación de (1) es **híbrida**. Una recurrencia fija, sin archivos numéricos de entrada ni lista por rangos, produce 942 525 comparaciones locales. El cálculo es independiente de $r$. No se presenta como prueba puramente analítica y tampoco se ha probado que todas las llegadas cumplan (1).

## 2. Contexto y coordenadas

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


Una marca $(x,L)$ tiene anchuras positivas y cumple $x+L\le14r-9$ y $x+L+\max(x,L)\le27r-9$. En una ventana de anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$ ponemos
$$
 \alpha=x-R=q-w,\quad\beta=z-L=q-p,\quad m=p+q+w-27,\quad
 x+y+z=27r-9+q.
$$
Para los pasos de la llegada se imponen los contactos de las ventanas de LXVII y las dos marcas, $(x,L)$ y $(R,z)$. El inicio es $(A,B)$ con $A\ge B$. Todo saldo parcial a partir de él, incluido el inicial cero, es a lo sumo el saldo final $H$. En `Lake.Below` el coste del camino y la cota de los saldos parciales son ambos $H$, y $N$ denota allí la suma de las partes negativas con signo cambiado. La ventana negativa disponible en el extremo no se incluye en la llegada.

Ponemos $E=2q-27$, $s=\alpha+\beta$, $D=x-L$, $v=-m$. Las parejas de una ventana dan
$$
 (q-p)x\le p(Er+9-p+L),\qquad (q-w)z\le w(Er+9-q+x).
$$
Para $m\le0$ se tiene $q\ge14$, $\alpha,\beta\ge2$ y $x\le p(r-1)$ por el contacto entero. Para $m<0$ se añaden
$$
 14\le q\le24,\qquad e=q-p-w=E+v,\quad F=Er+9-q,\qquad
 ex\le pF,\quad ez\le wF,\quad 2x\le15r. \tag{2}
$$
Toda ventana superior satisface $\alpha+m=p+2q-27\ge2$.

Una etapa toma una ventana de saldo $-v\le0$ y un camino de devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. La etapa completa tiene sus saldos parciales a lo sumo cero. La primera coordenada disminuye y la segunda aumenta. Si $k>0$, la caída de $D$ es al menos $ks/v$ por LXXI. Un descenso es una concatenación de etapas. En el cruce $R\le z$ el cargo doble es $2vD/(D+z-R)$ si $v>0$ y $v$ en otro caso. En el primer caso el denominador es $s$. Ambos lados del cruce pagan en total exactamente $2v$ en unidades dobles. Decir que un presupuesto financia el descenso significa que, para cualquier descenso de pérdida $K$ y cualquier cruce al final, el cargo doble es a lo sumo $b-2K$.


Recordemos la definición de $G_r(L)=\min_i(\rho_i L+c_i r)$. Se muestran las pendientes, las ordenadas y los puntos de cambio, en orden creciente de $L/r$,
$$
\begin{aligned}
 \rho&=(17/2,13/2,5,17/4,4,11/4,2,3/2),\\
 c&=(0,1,2,41/16,45/16,75/16,103/16,135/16),\\
 l&=(0,1/2,2/3,3/4,1,3/2,7/3,4).
\end{aligned}
$$

Para el transporte usamos las coordenadas móviles $X,Y$ de una marca divididas por $r$ y ponemos
$$
 d=X-Y,\qquad u=X+G_1(Y).
$$
A partir de aquí $d$ denota la diferencia normalizada y $u$ la segunda coordenada del transporte. Por LXXXIII y LXXXIV una etapa que pierde $k>0$ puede representarse por la fracción $k/v$ de su primera ventana seguida de un movimiento gratuito. El movimiento gratuito disminuye $d$ en sentido débil y aumenta $u$ en sentido débil. Si $k=0$ solo se usa el movimiento gratuito. El cruce negativo contribuye con su fracción hasta la diagonal. El tiempo es la pérdida cargada dividida por $r$, de modo que el presupuesto correspondiente es $b/(2r)$.

En una pieza de la pendiente $i$, empezando en $i=0$, las velocidades de un movimiento cargado son
$$
 -\dot d=a=\frac{2q-p-w}{v},\qquad \dot u=b_i=\frac{\rho_i(q-p)-(q-w)}{v}. \tag{3}
$$
Aquí $b_i$ es una velocidad y $b$ sin índice siempre es el presupuesto doble. Los saltos gratuitos ayudan a ambos sentidos. Para su aplicación a las palabras siguen siendo necesarios los límites de las notas anteriores, en particular $2x\le15r$ al inicio del descenso. Las coordenadas de la llegada de la sección 5 los satisfacen.

En esta nota usamos $a$ y $b_i$ juntos, con un único $C$. Para una ventana cargada o una parte de ella, evaluamos $i$ en el **extremo de salida**, incluso si cambia la recta activa en el interior. Si $t'$ es la duración normalizada de esa parte, $d-d'=a t'$ y
$$
 u'-u\ge b_i t'. \tag{4}
$$
En efecto, la recta que da el mínimo en la salida domina al mínimo en la entrada. En un empate puede usarse cualquiera de las rectas activas. Así se evitan cortes adicionales al cambiar de pendiente de $G_1$.

Recordemos la eliminación de $r$ de LXXXIV. En una salida cargada de coordenadas normalizadas $X,Y$, sea $e=q-p-w=2q-27+v$, $E=2q-27$, $a_p=[9-p]_+$. Se cumplen
$$
\begin{aligned}
 eX&\le pE,\qquad eY\le wE,\\
 ((q-9)(q-p)+e a_p)X-(q-9)pY&\le p(q-9+a_p)E,\\
 ((q-9)(q-w)+e a_w)Y-(q-9)wX&\le w(q-9+a_w)E .
\end{aligned} \tag{5}
$$
La segunda línea procede de sumar la pareja izquierda multiplicada por $q-9$ y la cota $ex\le p(Er+9-q)$ multiplicada por $a_p$, usando que $X$ disminuye e $Y$ aumenta. Para la última se invierte la ventana desde el extremo entero de salida. Son cotas necesarias para cualquier subsegmento de un paso cargado.

## 3. Regla del máximo en un intervalo

Sea $s$ el tiempo ya gastado, admitiendo una constante inicial. En $L\le d\le H$ escribimos $\Delta=H-L$. Sean $0=\theta_0\le\cdots\le\theta_{m-1}$, $u\ge u_0$ y supongamos al entrar
$$
 s\le B_i+\theta_i(u-u_0)\quad (0\le i<m).
$$
Fijamos $i$. Para cada subsegmento cargado con su recta de salida calculamos el número
$$
 c_i(C)=\left[\frac{1-\theta_i b_C}{a_C}\right]_+ . \tag{6}
$$
Por (4), el aumento de $s-\theta_i(u-u_0)$ es a lo sumo $c_i(C)(d-d')$. En un desplazamiento gratuito el aumento es no positivo.

Si el máximo $c$ de (6) es positivo, elijamos un subsegmento que lo realiza y sea $\nu$ su coordenada $u$ de salida. Si no hay subsegmentos de coste positivo basta $c=0$. En ambos casos
$$
 s_{\rm fin}-\theta_i(u_{\rm fin}-u_0)
 \le s_{\rm inicio}-\theta_i(u_{\rm inicio}-u_0)+c\Delta . \tag{7}
$$
Las diferencias consumidas por los segmentos cargados son no negativas y su suma no supera $\Delta$. Los saltos gratuitos pueden ocupar parte de la diferencia restante. Si $c>0$, se tiene $u_{\rm inicio}\le\nu\le u_{\rm fin}$. El testigo se conserva al unir dos tramos tomando el de mayor coeficiente y sumando las cotas con ese mismo coeficiente. Esto prueba `Stair.unionPeak` y `Stair.peak`.

Queremos precios de salida $H_i'\ge B_i$. Basta que para todo posible testigo $(c,\nu)$ de coeficiente positivo y cada $i$ se cumpla una de las dos alternativas
$$
\begin{aligned}
 B_j+(\theta_j-\theta_i)(\nu-u_0)+c\Delta &\le H_i' &&\text{para algún }j\ge i,\\
 H_j'+(\theta_j-\theta_i)(\nu-u_0)&\le H_i' &&\text{para algún }j<i .
\end{aligned} \tag{8}
$$
En la primera usamos (7) y la cota de entrada de $j$. El coeficiente de $u_{\rm inicio}$ es no negativo y podemos sustituir esa coordenada por $\nu$. Para la segunda procedemos por inducción en $i$. Al disponer ya de la cota de salida de $j$, sustituimos $u_{\rm fin}$ por $\nu$ con coeficiente no positivo. El caso $c=0$ se obtiene de (7) con $H_i'\ge B_i$. Concluimos
$$
 s_{\rm fin}\le H_i'+\theta_i(u_{\rm fin}-u_0)
 \quad\text{para todo }i .
$$
En esta demostración la cota de la pendiente menor se aplica al tramo entero. No se suma otro tiempo después de esa aplicación.

Se cortan las ventanas en las fronteras de los intervalos. Si una frontera cae dentro de un segmento cargado se divide su parámetro por la razón de las diferencias. Los dos segmentos se mantienen en el rectángulo de la misma ventana. Para los saltos gratuitos basta permitir coordenadas auxiliares con $d$ decreciente y $u$ creciente en sentido débil. Se puede completar un recorrido al extremo derecho al inicio y hasta $d=0$ al final de esta manera. La prueba formal comprende `Stair.through`, `crossing`, `transport`, `across` y `limitRoad`. Las pendientes pueden mantenerse fijas durante todo el descenso. Al cambiar de intervalo los precios de salida se convierten en los de entrada del siguiente. No se supone un orden especial de las ternas.

## 4. Una recurrencia fija y su verificación externa

Trabajamos en $0\le d\le15/2$, $u\ge u_0=12$. Para cada terna positiva con $14\le q\le24$ y $p+q+w\le26$ y cada pieza de $G_1$, formamos la región (5) con $0\le Y\le X$, las dos cotas en $d$, la cota en $u$ y $l_i\le Y\le l_{i+1}$, sin extremo superior en la última pieza. En estas regiones $u=X+\rho_iY+c_i$ es afín. Se toman los extremos cerrados en todos los cortes. La activación de cada plano equivale a ese intervalo de $Y$ porque las pendientes decrecen y las intersecciones consecutivas están ordenadas. De las 286 ternas candidatas, 59 dan alguna región no vacía, con 120 polígonos en total contando las distintas piezas.

Tomamos 2250 intervalos iguales de longitud $\Delta=1/300$, en orden decreciente de $d$. Las 25 pendientes son $\theta_i=i/200$ para $0\le i\le24$. Los valores iniciales son
$$
 B_i=\max(0,1/20-2\theta_i).
$$
En cada intervalo se recortan los polígonos por los dos cortes en $d$. Sean $L_C,U_C$ los extremos inferior y superior de $u-u_0$ en el recorte de $C$. Para las piezas no vacías se toma
$$
\begin{aligned}
 P_i(C)&= c_i(C)\Delta+
    \min_{j\ge i}\left(B_j+(\theta_j-\theta_i)U_C\right),\\
 Q_i(C)&=\min_{j<i}\left(H_j'+(\theta_j-\theta_i)L_C\right),\\
 H_i'&=\max\left(B_i,\max_C\min(P_i(C),Q_i(C))\right).
\end{aligned} \tag{9}
$$
Para $i=0$ se omite la opción $Q_i$. Sin piezas se conserva $B_i$. Por los signos, la primera opción implica la primera línea de (8) para todo el recorte y la segunda implica la otra. Se calculan las salidas en orden creciente de $i$.

En el programa se usa un redondeo hacia fuera con $S=10^{12}$. Cada precio está en unidades de $1/S$. Se sustituyen $Sc_i(C)\Delta$ y $SU_C/200$ por sus techos y $SL_C/200$ por su suelo. Los sumandos en (9) solo pueden aumentar. El término $B_i$ inicial es exacto a esa escala. Se actualiza siempre con los precios redondeados y el programa vuelve a comprobar (8) mediante búsqueda directa de los índices, independientemente de los mínimos sucesivos de la actualización.

El resultado después del último intervalo es
$$
 B_0^{\rm final}
 =\frac{369665058522}{10^{12}}
 =\frac{1479}{4000}-\frac{42470739}{500000000000}
 <\frac{1479}{4000}=:\pi. \tag{10}
$$
El término de pendiente cero acota el tiempo final. El programa comprueba también que el recorte inicial de los polígonos coincide con los vértices obtenidos intersectando pares de rectas bajo todas las restricciones. Los extremos de proyección se obtienen por linealidad en las piezas recortadas. El cálculo (9)–(10) es la parte externa de la aplicación.

## 5. Cuánto presupuesto se necesita al entrar

En $u=12$ los precios iniciales admiten $s=0$ y en $u=14$ admiten $s=1/20$. Por interpolación y monotonía, al empezar en cualquier $u\ge12$ se puede tomar
$$
 0\le s\le \min(1/20,(u-12)/40).
$$
Esto utiliza una constante inicial del reloj. Se obtiene una cota para el tiempo gastado después de la entrada restando esa constante.

Supongamos que un descenso viola su presupuesto. Por LXXXIV, añadiendo su parte del cruce cuando este tiene saldo negativo, se obtiene un recorrido del que podemos tomar un prefijo de tiempo normalizado $h$. Si el cruce no tiene saldo negativo basta el descenso solo. La diferencia inicial no supera $15/2$ y al final es no negativa.

* Si $h\ge\pi$, tomamos la parte final de ese prefijo, de longitud $\pi$. El crecimiento de $u$ es al menos $7/2$ por unidad de tiempo en todo el recorrido por LXXXIII y LXXXIV. Por la segunda condición de (1) se entra en esta parte con $u\ge12$. Tomando $s=0$ se contradice (10).
* Si $h<\pi$, ponemos $s=\pi-h$. La primera condición de (1) da $s\le1/20$ y la tercera da $12+40s\le u$. Por tanto la duración más la constante inicial alcanza de nuevo $\pi$, imposible.

Así se demuestra (1). El argumento no asigna dos veces la parte del cruce compartida por los descensos opuestos.

Para la familia de LXXXVII, $r=2000n$ con $n\ge100$, la llegada termina en $(14067n,1222n)$, $u=2401/200$ y $1480n-9\le b\le1480n-2$. Por tanto
$$
 h\ge\frac{37}{100}-\frac9{400000}>\frac{1479}{4000},\qquad u>12 .
$$
Se satisfacen las tres condiciones. El recorrido de tiempo $3704753/10^7$ de LXXXVII combina dos direcciones diferentes y por eso no puede introducirse en (6). La familia de LXXVIII con $r=1000n$, $n\ge2$ y $(X,Y)=(7005n,610n)$ también entra en (1). Aquí $u=1197/100$ y $h\ge(808n-9)/(2000n)$.

## 6. Alcance de la formalización

En Lean, `Stair.unitChart` es una proposición sin parámetro de rango. Pide una cadena de intervalos con las condiciones de `Stair.Tile` en la geometría normalizada, las dos cotas de entrada y la cota final estricta. La demostración de esta proposición emplea (9)–(10) **fuera de Lean**. Se deja como hipótesis explícita en `Stair.result`, `newFamily`, `remained` y `residual`.

El código mide el segundo eje en unidades multiplicadas por 576. En el modelo de rango uno las pendientes de las rectas del precio son $\theta_i/576$ y los términos constantes son $B_i-12\theta_i$. Los dos puntos de entrada son $6912$ y $8064$. En el rango $r$ se multiplican por $r$ ambos ejes, los términos constantes y el tiempo. Los lemas `cellScale`, `testScale`, `tileLarge`, `expand` y `universal` comprueban esa homogeneidad. `active` y `unitBound` justifican el uso del plano de salida. `fromTwo` y `covered` comprueban la interpolación y la aplicación al presupuesto. `Dune.sufficient` enlaza con las etapas y el cruce. Las condiciones enteras de `Stair.zone` son exactamente
$$
\begin{aligned}
1279r&\le2000b,\\
957177r&\le125(576W(X,Y)+1008b),\\
385776r&\le25(576W(X,Y)+11520b).
\end{aligned}
$$

Para $r\ge26$, un déficit cíclico exigiría una llegada con una ventana negativa posible y una continuación impagada que incumple tanto (1) como `Crest.ready` de LXXXV. Para $r\ge300$ se conservan también las restricciones anteriores de `Crest.residual`, entre ellas el presupuesto $33r-1000<100b<200r$, la cota de entrada de LXXVIII y las condiciones cuadráticas de LXXIX. Las dos afirmaciones son condicionales a `Stair.unitChart` en Lean. No se ha descartado el conjunto restante. Las aplicaciones cíclicas aquí indicadas no cubren $16\le r\le25$. Tampoco se deduce una extensión a otros multiplicadores.

## 7. Reproducción

Con Lean 4.37.1 y Python 3 con las aserciones habilitadas, extraer el paquete en una carpeta vacía y ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls95.py
sh reproduce95.sh
~~~

El guion permite compilar los 391 módulos locales y comparar los resultados de la auditoría y los controles. En esta revisión se recompilaron en una carpeta temporal los 14 módulos nuevos usando las otras 377 dependencias previamente compiladas, con las fuentes revisadas por huellas contra LXXXIV, LXXXV y LXXXVII. Las 45 consultas de axiomas, 40 nuevas y cinco de enlaces anteriores, solo emplean `propext`, `Classical.choice` y `Quot.sound`. La prueba de Lean no llama a Python. La recurrencia no necesita optimización ni datos de entrada. La elección de los cortes y las pendientes se guio por exploración numérica.

La clasificación computacional previa y esta contribución tienen alcances diferentes. Queda por dar una cota analítica suficiente para todas las entradas, incluido el control de los empalmes que escapen a (1), y por sustituir la evaluación de (9) si se utiliza esta vía en una prueba puramente analítica.
