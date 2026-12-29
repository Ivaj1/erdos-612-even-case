# Erdős 612(ii) · Cortes simultáneos de tiempo en un descenso

**Ivaj · Nota LXXXIV.** Asistencia de IA en investigación, exploración, formalización y redacción. Se usan la separación en el máximo de LXXI, el reparto del cruce de LXXIV, la reserva de LXXVIII y la función de ocho pendientes de LXXXIII. El argumento de los cortes retoma la idea de los dos perfiles de LXXV.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 84`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 84 --export nota-84` y entre en `nota-84`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y alcance

Para $t=9$, $r\ge16$, una marca superior $(X,Y)$ con $2X\le15r$ y $Y\ge1$, sea $b$ el presupuesto doble y $W(X,Y)=X+G_r(Y)$ la función de LXXXIII. **Todo descenso y su parte del cruce están pagados** si
$$
 \boxed{5b\ge4r,\qquad W(X,Y)+\tfrac74 b\ge\tfrac{531}{40}r.} \tag{1}
$$
La segunda constante es $95/8+7/5$. No se restringen el número de pasos, su orden, los retornos dentro de cada etapa o la posición en que acaba el recurso.

Esta prueba es **híbrida**. El transporte de cada ventana, la partición de los recorridos y la regla de propagación están formalizados. Para la aplicación concreta de (1) se comprueban fuera de Lean 900 desigualdades estrictas por aritmética racional sobre las mismas 128 regiones independientemente de $r$. No se usa un inventario por rango. La comparación externa no es una demostración puramente analítica y tampoco es una formalización completa.

**La familia de LXXVIII.** Para $r=1000n$, $n\ge2$, la llegada `Port.corner` termina en $(X,Y)=(7005n,610n)$ con $H=404n-1$. Su punto de partida es $(13088n-12,824n-1)$ y $b=2H-j\ge808n-9\ge800n$. En ese punto $W(X,Y)=1197r/100$. Por tanto se cumple (1). Esto cierra la compensación de **todos los descensos** de esa familia de llegadas. Ya se sabía que no la cubrían `Quay.tested` ni `Sound.shielded`. No se ha probado que toda llegada posible esté cubierta.

## 2. Del ciclo a una curva por segmentos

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

En una etapa de pérdida neta $k>0$ se carga la fracción $k/v$ de la primera ventana. Una fracción $\lambda$ de esta ventana baja la primera coordenada en $\alpha\lambda$, aumenta la segunda en $\beta\lambda$ y consume tiempo $v\lambda$. Por LXXXIII (3) se puede completar la etapa mediante un desplazamiento de tiempo cero en el que $W$ no disminuye, la primera coordenada no aumenta y la segunda no disminuye. Si $k=0$ basta el desplazamiento de tiempo cero. Al final se carga la fracción $D/s$ del cruce si este es negativo. Si tiene saldo no negativo se omite, pues su cargo es no positivo.

Escribimos $(\xi,\eta)$ para las coordenadas de la curva. En un movimiento de coste positivo, incluso tomando solo un subsegmento de tiempo $t'$, se cumple
$$
 W_{\rm fin}-W_{\rm inicio}\ge \tfrac72 t'. \tag{2}
$$
En efecto, para la pendiente $i$ activa en la salida de ese subsegmento se tiene $l_i r\le\eta_{\rm fin}\le z$ y se aplica (4) de LXXXIII con $m=-v$, $\lambda_i\ge7/2$. Basta comparar con la misma recta al inicio. En Lean se deduce esta cota directamente de las pruebas de cada plano con deuda inicial cero y descuento final de al menos $2016v$ en escala 576. Los lemas `Dune.tally`, `rising7` y `span` comprueban también la suma sobre un recorrido.

El tiempo es la pérdida neta cargada. `Dune.atTime` permite cortar un recorrido de tiempo $T$ en cualquier instante racional entre cero y $T$, incluso si hay que dividir una ventana. Se usa el cociente entre el tiempo que falta y $v$. Los dos segmentos se mantienen en el rectángulo de la misma ventana. Las partes de tiempo cero se asignan enteras a uno de los lados. Las reglas que siguen valen para **toda** elección de punto en una separación temporal admisible.

## 3. Eliminar el rango de las desigualdades de contacto

Normalicemos
$$
 x=\xi/r,\qquad y=\eta/r,\qquad
 u=x+G_1(y)=W(\xi,\eta)/r,\qquad d=x-y.
$$
Ahora $x,y$ son coordenadas móviles, distintas de las letras de una ventana entera. Para una terna con $v>0$ sea $e=q-p-w=E+v$, $E=2q-27$, $a_p=[9-p]_+$. En todo punto del segmento
$$
\begin{aligned}
 e x &\le pE,\qquad e y\le wE,\\
 ((q-9)(q-p)+e a_p)x-(q-9)p y &\le p(q-9+a_p)E,\\
 ((q-9)(q-w)+e a_w)y-(q-9)w x &\le w(q-9+a_w)E . \tag{3}
\end{aligned}
$$
Para la segunda línea, en las coordenadas enteras de origen $\xi_0,\eta_0$ se tiene
$$
 (q-p)\xi_0-p(Er+\eta_0)\le p a_p,\qquad
 p(q-9)\le pEr-e\xi_0 .
$$
Se multiplica la primera por $q-9$ y la segunda por $a_p$ y se combinan. Al avanzar, $\xi$ baja y $\eta$ sube, de modo que la desigualdad se conserva. La última línea usa la ventana invertida desde el extremo entero opuesto. La prueba formal es `Dune.pairSide`, `inside` y `contained`. Esta eliminación evita introducir un error uniforme en $1/r$ y vale incluso para $p\ge9$.

En el tiempo normalizado $t=t'/r$ las velocidades en la pieza $i$ son
$$
 -d'=a=\frac{2q-p-w}{v},\qquad
 u'=b_i=\frac{\rho_i(q-p)-(q-w)}{v}. \tag{4}
$$
El símbolo $b_i$ solo se usa para la velocidad, mientras que $b$ designa el presupuesto doble.

## 4. Dos comparaciones en cada intervalo de tiempo

Probaremos que ningún recorrido puede durar $2r/5$ cuando $u$ empieza al menos en $u_0=95/8$ y $d$ a lo sumo en $d_0=15/2$. Basta estudiar los puntos
$$
 u\ge u_0,\qquad 0\le d\le d_0. \tag{5}
$$
Para cada $14\le q\le24$, $p,w\ge1$ y $p+w\le26-q$, se forma la intersección de (3), (5), $y\ge0$ y $l_i\le y\le l_{i+1}$, sin cota superior en la última pieza. Aquí $u=x+\rho_i y+c_i$. Se conserva su imagen en coordenadas $(u,d)$, junto con $(a,b_i)$. Hay 286 ternas candidatas, de las que 61 dan alguna intersección no vacía, con 128 polígonos en total contando las distintas piezas. Todas las velocidades $b_i$ en ellos son positivas.

`Dune.Arc2` es algo más general que el movimiento cargado. Solo requiere la terna, la dirección, una duración no negativa y (3) con $0\le y\le x$ en los dos extremos. La convexidad conserva (3) en el segmento completo. Para partir de (5) y mantenerla basta observar que $d$ decrece y $u$ es continuo y tiene pendiente positiva en cada pieza que intersecta (5), incluido un contacto solo en el extremo inicial. Si se cruzara $u_0$ hacia abajo, la primera pieza responsable tendría pendiente negativa y tocaría (5). Esto justifica el uso de los polígonos también en la versión más general de Lean.

Se calculan funciones de una sola variable.

* Si $d\ge D$, se recorta cada polígono por esa desigualdad y se proyecta en $u$. Sea $B_D(u)$ el mínimo de 100 y de las velocidades $b_i$ de los intervalos proyectados que contienen a $u$.
* Si $u\ge U$, se recorta cada polígono por esa desigualdad y se proyecta en $d$. Sea $A_U(d)$ el mínimo de 100 y de las velocidades $a$ en los intervalos resultantes.

Los extremos aislados son irrelevantes en las integrales. La constante 100 solo garantiza una función finita y positiva en las zonas que no admiten ningún movimiento. No hace falta que sea una velocidad realizable. Definimos las primitivas
$$
 F_D(u)=\int_0^u\frac{dz}{B_D(z)},\qquad
 J_U(d)=\int_0^d\frac{dz}{A_U(z)}.
$$
Son sumas de longitudes divididas por constantes racionales.

Sea $[s,t]$ un intervalo de tiempo normalizado y supongamos $u(s)\ge U$, $d(t)\ge D$. Por monotonía estas dos cotas valen durante todo el intervalo. En un segmento cargado de la pieza $i$, el aumento de $F_D$ y la caída de $J_U$ son al menos la duración por (4). Los saltos gratuitos ayudan a las dos desigualdades. Se concluye
$$
 F_D(u(t))-F_D(u(s))\ge t-s,\qquad
 J_U(d(s))-J_U(d(t))\ge t-s.
$$
Por tanto se dispone de las dos implicaciones
$$
 \begin{aligned}
 F_D(U')-F_D(U)<t-s &\quad\Longrightarrow\quad u(t)>U',\\
 J_U(D')-J_U(D)<t-s &\quad\Longrightarrow\quad d(s)>D'. \tag{6}
 \end{aligned}
$$
La prueba no supone que las velocidades mínimas de las dos proyecciones se puedan alcanzar con la misma terna.

En Lean las cotas sobre $W$ están en escala 576 y el tiempo está sin normalizar. Las funciones a utilizar en `advanceBy` y `retreatBy` son $P(z)=rF_D(z/(576r))$ y $P(z)=rJ_U(z/r)$, respectivamente. Se extienden a argumentos negativos con pendiente positiva. Las reglas de suma, corte y propagación se demuestran en `Dune.forward`, `backward` y `predict`.

## 5. Comparación racional externa

Se toman 50 intervalos iguales de longitud $1/125$ en $[0,2/5]$. Inicialmente $U_i=95/8$ y $D_i=0$ para todos los nodos $0\le i\le50$. Se repiten nueve veces las dos operaciones siguientes.

1. De izquierda a derecha, para $i=0,\ldots,49$, poner $U_{i+1}$ igual al mayor múltiplo de $10^{-5}$ estrictamente menor que
$$
 F_{D_{i+1}}^{-1}\big(F_{D_{i+1}}(U_i)+1/125\big).
$$
2. De derecha a izquierda, para $i=49,\ldots,0$, poner $D_i$ igual al mayor múltiplo de $10^{-5}$ estrictamente menor que
$$
 J_{U_i}^{-1}\big(J_{U_i}(D_{i+1})+1/125\big).
$$

Cada actualización usa únicamente dos cotas demostradas antes. Por (6), si existiera el recorrido, $U_i$ y $D_i$ seguirían siendo cotas inferiores en cada punto admisible del corte $i$. Esta propiedad es `Dune.Mark`. El programa `controls91.py` calcula los puntos de cambio por proyección y verifica también la integral estricta directamente tras cada redondeo. La última cota en el origen es
$$
 D_0=\frac{49317}{6250}=\frac{15}{2}+\frac{1221}{3125}>\frac{15}{2},
$$
imposible. La cota puede exceder cualquier distancia realizable porque fuera de las zonas de movimiento se sigue usando la velocidad auxiliar 100. Solo se usa esta cifra para deducir una contradicción. El cálculo de los polígonos se contrasta reconstruyendo sus vértices por intersección de pares de rectas con todas las demás restricciones. Las dos construcciones producen los mismos conjuntos de vértices. No se carga ningún archivo numérico de entrada.

## 6. Pago, ensamblaje y límite

Si se violara el presupuesto doble $b$ tras algún descenso, al incluir la parte negativa del cruce cuando corresponde se obtendría un recorrido de tiempo al menos $b/2$. Considérese su prefijo de ese tiempo. Por (1) y (2), al comenzar el último tramo de longitud $2r/5$ se tiene
$$
 W\ge W(X,Y)+\tfrac72(b/2-2r/5)\ge95r/8.
$$
La diferencia de anchuras no ha aumentado y es a lo sumo $15r/2$. Se contradice la sección 5. Así se demuestra (1). En particular, el recurso que se gasta antes de alcanzar $95r/8$ se ha descontado una sola vez. No se ha asignado dos veces una misma parte del cruce.

`Dune.property` expresa que las reglas producen una contradicción a tiempo $2r/5$. El argumento de las secciones 4 y 5 con `controls91.py` es la justificación externa de esta hipótesis. Las implicaciones `Dune.covered` y `Dune.corner` la conservan explícita. `Dune.remained` demuestra, bajo esa misma hipótesis, que para $r\ge26$ un ciclo deficitario dejaría una llegada con una ventana negativa posible que incumple (1) y no paga alguna continuación. `Dune.residual` añade para $r\ge300$ las exclusiones de `Spume.residual5`, en particular $33r-1000<100b<200r$, la cota de entrada de LXXVIII y las condiciones cuadráticas de LXXIX.

Hay que descartar las llegadas restantes. En concreto, si $5b<4r$ la primera condición de (1) falla aunque se disponga de un valor muy alto de $W$. Si $5b\ge4r$, aún hay que tratar los casos con $W+7b/4<531r/40$. Los bordes de la reducción cíclica entre 16 y 25 y los restantes parámetros de la clasificación general tampoco se deducen de este argumento. Sigue pendiente sustituir la comparación externa de la sección 5 por un argumento puramente analítico si se quiere usar este criterio en una prueba de esa clase.

## 7. Reproducción

Con Lean 4.37.1 y Python 3 en el PATH, en una carpeta vacía que contenga los archivos extraídos, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls91.py
sh reproduce91.sh
~~~

El guion recompila 372 módulos, incluidos 11 nuevos, y reproduce 59 consultas de axiomas, todas con `propext`, `Classical.choice` y `Quot.sound`. Compara el resultado de Python y la auditoría con los archivos adjuntos. Las modificaciones en `BeamSlack`, `SeaWitness` y `QuayEnd` corresponden al cambio de reserva de LXXVIII. Los avisos de simplificación o de parámetros sin uso en dependencias históricas no introducen hipótesis. El archivo `audit91.txt` permite revisar el enunciado condicional exacto de las conclusiones de Lean.
