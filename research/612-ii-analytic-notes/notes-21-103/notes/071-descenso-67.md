# Erdős 612(ii) · Transporte por máximos y 67 intervalos de contacto

**Ivaj · Nota LXXI.** Asistencia de IA en investigación, programación, experimentación, comprobación y exposición. Se utilizan los lemas de las notas LXI–LXIX y se conserva la notación de sus cortes. La parte nueva no usa la tabla ni los certificados de la clasificación v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 71`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 71 --export nota-71` y entre en `nota-71`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado exacto

Para $r\ge16$, $t=9$ se da una descomposición que admite interrupciones de cualquier tipo y longitud. Hasta el primer máximo del saldo se obtienen dos desigualdades de transporte y un precio lineal por tramos. Desde ese máximo se conserva una sucesión ordenada de pérdidas netas. En ella los contactos que restringen el lado izquierdo solo pueden habilitarse y los de la derecha solo pueden dejar de estar disponibles. Se deduce un sistema de **a lo sumo 67 intervalos** para los saldos y desplazamientos del descenso, independiente del rango. La afirmación abarca el descenso entero aunque haya cualquier número de centros bajos o de cambios de signo.

`Lake.necessary` deduce estas propiedades de una hipotética palabra deficitaria. `Lake.limitOfProjection` da un ejemplo que las satisface cuando se olvida la trayectoria previa al máximo. Por tanto **todavía es insuficiente proyectar esa primera parte sobre las condiciones de extremos aquí demostradas**. La prueba analítica completa sigue abierta.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $n>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{n-1}a_i<9rn$.

## 2. Camino y cruce

Los cortes marcados $(A,B)$ son positivos y cumplen
$$
 A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d.
$$
El paso $(x,L)\to(R,z)$ viene de las cinco anchuras $L,x,y,z,R$ con excesos interiores $p,q,w$. Sean
$$
 \alpha=q-w=x-R,\qquad \beta=q-p=z-L,\qquad m=p+q+w-27,\qquad x+y+z=d+q .
$$
En `Bank.Window` se pide el contacto completo en $y$ y los dos contactos laterales contando la contribución de $y$, con las dos desigualdades de pareja $qx+py\le2rpq$, $qz+wy\le2rqw$. No se pide que las ventanas modificadas sean una palabra original.

Por LXVI y LXIX, si hay déficit hay un camino en $A\ge B$ desde $(A,B)$ hasta $(C,D)$, de saldo total $M$, y un cruce posterior desde $(C,D)$ a $(R,z)$ con $7\le q<118$, $R\le z$, $\delta=C-D\ge0$, $\eta=z-R\ge0$, $\delta+\eta>0$. El saldo $m$ del cruce queda fuera del camino. Se incumple
$$
 2M-j(A,B)\ge\min\{\delta,\max(-m,-2m-\eta)\}. \tag{1}
$$
Aquí $j(A,B)=\lfloor b\rfloor-\lfloor-b\rfloor$, $b=(A-B-3\mathcal R(A,B))/(3r-1)$ y $\mathcal R$ es la reserva (2) de LXI. Es el precio de LXIV. Se adjuntan las notas respectivas. El argumento de LXVI que reduce los cruces múltiples a (1) está incluido entre las dependencias.

## 3. Una coordenada que crece con el saldo pendiente

Usaremos la función escalonada $\lambda(x)$ de valores
$$
 10,\ 11,\ 12,\ 13,\ 16,\ 22,\ 41
$$
con cambios al superar $r,5r/3,9r/4,10r/3,11r/2,15r/2$, respectivamente. Para cada paso con $x\ge L$ se prueba
$$
 \alpha+m=p+2q-27\ge2,\qquad 10\beta-\alpha+\lambda(x)m\ge0. \tag{2}
$$

Damos el detalle de las comparaciones. Se tienen $q\ge7$ y, para $q=7,\ldots,13$, las cotas inferiores respectivas $99,38,26,21,18,16,15$ de $p+w$ por `Hill.low`. Si $q\ge14$, el primer límite es inmediato. En caso contrario, si $p\le28-2q$, por $x\ge L$ y la primera pareja,
$$
 q(x+L)\le2(28-2q)(x+L+(2q-27)r+9).
$$
Para los siete valores correspondientes esto contradice $x+L\le14r-9$.

Para $m\ge0$ el segundo límite se reduce a
$$
 270-19q-11w\le(\lambda(x)-10)m.
$$
Si el lado izquierdo es positivo, $q\le13$. Para $q=7,8$ usamos $2x>(27-2q)r+p-9$. En $9\le q\le13$ se tiene $w\le q$ y las dos parejas dan
$$ p((27-2q)r+q-9)\le(p+w-q)x .$$
Para $q=9$ resulta $x\ge9r$. Cuando $10\le q\le13$ y $cx\le dr$ con $c>0$, se obtiene $cp(27-2q)<d(p+w-q)$. Sustituyendo el extremo derecho de cada escalón se comprueba la desigualdad lineal anterior. El último escalón solo necesita las cotas de $p+w$.

Para $m<0$ se tiene $14\le q\le24$, $2x\le15r$ y
$$
 (q-p-w)x\le p((2q-27)r+9-q).
$$
Si $cx>dr$ esto implica $d(q-p-w)<cp(2q-27)$. Con $q$ fijado son desigualdades lineales en $p,w$. Los detalles de las dos comprobaciones, incluida la integridad en las fronteras, son `Lake.gains` y `Lake.losses`. En particular, el argumento local permite cualquier tamaño de los excesos laterales.

Sea $\Phi$ la primitiva continua lineal por tramos de $\lambda$ con $\Phi(0)=0$. Es decir, se suma a $10x$ la suma de las partes positivas de $x$ menos los seis cambios de pendiente, con pesos $1,1,1,3,6,19$. Para $h\ge0$ se escribe
$$
 P(x,h)=\Phi(x+h)-\Phi(x).
$$
Sea $M_i$ el saldo de los primeros $i$ pasos. Con **cualquier** techo $H$ de estos saldos, incluido el inicial $M_0=0$, ponemos $h_i=H-M_i$. Para el corte $(A_i,B_i)$ valen simultáneamente
$$
 \boxed{A_i+h_i\text{ baja al menos dos unidades por paso},\qquad
 A_i+10B_i-P(A_i,h_i)\text{ no baja}.} \tag{3}
$$
En efecto, $R\le x+m$ y $h-m\ge0$. Por convexidad,
$$
 P(R,h-m)\le P(x+m,h-m)\le P(x,h)-\lambda(x)m.
$$
El aumento de la segunda expresión de (3) es al menos la segunda cantidad de (2). Véanse `Lake.book` y `Lake.walk`, con escala entera 12. Este paso permite sumar contribuciones de signos distintos sin pagar por separado cada cambio de signo.

## 4. Elegir el máximo y agrupar las devoluciones

Tomemos $H=\max_i M_i$ y el primer corte $(X,Y)$ que lo alcanza. Desde él queda un descenso de coste neto $-K=M-H$. Aplicando (3) por separado a ambos tramos,
$$
 A+10B-P(A,H)\le X+10Y\le C+10D-P(C,K).
$$
Como $P(C,K)\ge10K$, se obtiene $10(D-Y)\ge X-C+10K$.

La partición es recursiva. Desde el máximo, si quedan pasos, se toma el primero y se corta al llegar por primera vez al máximo del resto, calculado después de ese primer paso. Se continúa con el nuevo resto. Cada etapa empieza con saldo $-v\le0$, seguido de un tramo de saldo $u$ con todos sus saldos parciales a lo sumo $u$ y $0\le u\le v$. Su pérdida neta es $k=v-u$. Este procedimiento permite $k=0$. Ninguna devolución figura en dos etapas. `Lake.splitPath` hace la partición por inducción desde el final y conserva incluso la suma de las pérdidas brutas. También se justifican todos los empalmes con el camino inicial en `Lake.descent` y `Lake.concat`.

Sean $(x,L)$ el inicio de la etapa, $(R,z)$ la llegada de su primer paso y $(U,V)$ su final. Escribamos $a=x-U$, $b=V-L$. Por (3) en el tramo de devolución,
$$
 a\ge\alpha-u,\qquad
 10b-a\ge10\beta-\alpha-P(R,u)
 \ge10\beta-\alpha-\lambda(x)u ,
$$
pues $R+u\le x$. Al usar (2) en el primer paso y (3) en la etapa entera se obtiene
$$
 \boxed{a\ge k+2,\qquad 10b\ge a+10k,\qquad b\ge k+1 .}\tag{4}
$$
También se tiene $0\le k\le v\le11$. Más precisamente,
$$
 \boxed{va\ge k\alpha,\qquad v(10b-a)\ge k(10\beta-\alpha),\qquad vb\ge k\beta .}\tag{5}
$$
La primera desigualdad usa $\alpha\ge v$ y la segunda $10\beta-\alpha\ge\lambda(x)v$. Así, cuando $v>0$, se conserva al menos la fracción $k/v$ del desplazamiento de la primera pérdida en las dos coordenadas. Las otras acciones de la etapa son arbitrarias. `Lake.order`, `Lake.ratio` y `Lake.balance` comprueban estas tres cotas.

Como ilustración, con $r=80$ desde $(110,8)$, los pasos $(5,16,1)$ y $(8,14,7)$ llevan a $(95,19)$ y $(88,25)$ con saldos $-5,+2$. De la primera pérdida quedan tres unidades. El control de las ventanas completas en el modelo auxiliar está en `controls78.py`.

## 5. Solo 66 pruebas izquierdas pueden cambiar

En el primer paso de una etapa con pérdida, sean $p,w\ge1$, $14\le q$, $p+q+w\le26$. Las dos pruebas de techo de LXVII son, con $z=L+q-p$ y $E_q=(2q-27)r+9-q$,
$$
 (q-p)\lceil x/p\rceil\le E_q+z,\qquad
 (q-w)\lceil z/w\rceil\le E_q+x. \tag{6}
$$
Una terna que cumple estas condiciones se llamará disponible en $(x,L)$. No se afirma que cualquier terna disponible pueda realizarse con todos los demás contactos.

Por (4), entre inicios de etapas $x$ baja y $L$ sube. Al probar **la misma terna** en esos inicios, la primera condición de (6) solo se facilita y la segunda solo se dificulta. La primera no depende de $w$. Hay
$$
 \sum_{q=14}^{24}(25-q)=66
$$
pares $(q,p)$ posibles. Sea $I(x,L)$ el número de estos pares que pasan la prueba izquierda. En un tramo donde $I$ es constante, toda terna disponible en un inicio posterior estaba ya disponible en el primer inicio. Basta contar los cambios de la izquierda, pues la inclusión de la derecha va en la dirección necesaria. El criterio es válido aunque haya etapas neutras intercaladas.

Una consecuencia útil es la siguiente prueba por desigualdades lineales. En el primer inicio $(x,L)$ del tramo, sean $c,s,d'$ enteros tales que
$$
 s\ge0,\quad 10c+s\ge0,\qquad
 d'(27-p-q-w)\le c(q-w)+s(q-p)
$$
para todas las ternas allí disponibles. Los coeficientes pueden ser racionales si se eliminan denominadores. Si $(U,V)$ es el corte final del tramo y $k$ su pérdida neta,
$$
 \boxed{d'k\le c(x-U)+s(V-L).} \tag{7}
$$
En una etapa con $v>0$ se suman las dos primeras desigualdades de (5) con pesos $10c+s$ y $s$, respectivamente. Para $v=0$ se usa (4). Después se suman las etapas. No hace falta identificar ni cobrar las acciones internas de las devoluciones.

`Lake.Plot` contiene los intervalos, con el nivel $I$ estrictamente creciente entre sus inicios. `Lake.plot` y `Lake.count` demuestran que bastan $67-I(X,Y)$ intervalos, cada uno con sus desplazamientos, saldo, restricciones de orden y todas las cotas (7). La cota es sobre el número de intervalos de esta descripción necesaria. No limita la longitud de la palabra ni permite intercambiar pasos arbitrarios en ella.

## 6. Pérdida bruta frente a pérdida neta

Sean $T$ el peaje `Hill.toll` de LXII y $f=\min(r-4,3r-78)$. Si falla (1) y $r\ge26$, entonces
$$
 \boxed{T(A,B)\le25H,\qquad 25(K+[-m]_+)>f.} \tag{8}
$$
Hasta el primer paso de saldo no positivo, el saldo acumulado es no decreciente y cada paso reduce $T$ en a lo sumo 25 veces su saldo. Al llegar a ese paso el peaje es cero. Se puede usar también el cruce si es el primero de saldo no positivo. Si todos los pasos y el cruce son positivos, se pagaría (1) por `Bank.fastStart`. Esto da el primer límite. Si fallara el segundo, $T(A,B)\le25(M-[-m]_+)+f$ y `Bank.coverStart` daría $j(A,B)\le2(M-[-m]_+)$, suficiente para (1).

Antes se disponía de la segunda desigualdad con la suma de las pérdidas brutas del camino en lugar de $K$. Ahora no cuenta ninguna unidad que haya sido devuelta al llegar al máximo o después. Se mantienen además las condiciones de LXVI, incluidas las de `Bank.carry` en los dos tramos. Véanse `Lake.noRefund`, `Lake.Front`, `Lake.Back` y `Lake.Case`.

## 7. Coste adicional de las transiciones exteriores

Hay dos mejoras independientes de (3). La primera usa
$$
 G(x)=\min(23r,[4x-22r]_+),\quad
 \lambda_2(x)=13\lambda(x)+84[2x>11r]-84[2x>15r].
$$
Con $\Phi_2$ la primitiva de $\lambda_2$, a lo largo del camino es no decreciente
$$
 13(A_i+10B_i)+\tfrac74 G(A_i)
       -\Phi_2(A_i+h_i)+\Phi_2(A_i).
$$
En el tramo $11r<2x\le15r$ se tiene $20\alpha\le130\beta+370m$. En $2x>15r$ se cumple $20\alpha\le130\beta+533m$ o $4R\ge45r$. En este último caso la corrección $G(R)-G(x)$ es no negativa. Junto con (2) esto da el argumento de (3) con los nuevos coeficientes. Véanse `LakeOuter` y `LakeArch`.

La segunda mejora funciona sin elegir techo. Definimos
$$
 F_*(x)=-19x+19[x-4r]_++[2x-11r]_+
 -\tfrac12[2x-21r]_+-\tfrac7{20}[4x-45r]_+ .
$$
En **todo** paso entre marcas,
$$
 F_*(x)-F_*(R)\le13\beta+37m. \tag{9}
$$
La pendiente está entre $-19$ y 2, con valores sucesivos $-19,0,2,1,-2/5$. Siempre $-19\alpha\le13\beta+37m$ por las cotas de $p+w$ de la sección 3. Esto basta si $R\ge x$ o si $R<x\le4r$. Para pérdidas con $4r<x\le11r/2$ se tiene $0\le13\beta+37m$ y para $x>11r/2$ se tiene $2\alpha\le13\beta+37m$ en las pérdidas, por la cota de $x$ de la misma sección.

Si $m\ge0$, la desigualdad $2\alpha\le13\beta+37m$ solo puede fallar en
$$
 (p,q,w)=(14,12,2),(16,11,2),(15,12,1),(17,11,1).
$$
En los dos primeros casos $2R\ge21r$ y $\alpha\le13\beta+37m$. En los otros dos $4R\ge45r$ y $-2\alpha/5\le13\beta+37m$. Las cotas sobre $R=x+w-q$ se siguen de $p((27-2q)r+q-9)\le(p+w-q)x$ con $r\ge16$. Las pendientes finales pagan precisamente estos cuatro casos. La prueba formal usa `Lake.income`, que es $440F_*$.

La holgura de (9) en escala 440 es
$$
 J(A,B,C,D,M)=440(13(D-B)+37M-F_*(A)+F_*(C)).
$$
Por telescopado $J$ es aditiva al concatenar y no negativa aun con cambios de dirección. `Lake.three` prueba una separación estricta $J>22000$ en la zona
$$
\begin{gathered}
 64\le r,\qquad 45r+56\le4(A-24),\qquad A\le13r,\qquad r-2\le B-22,\\
 A+7B<21r+35,\qquad 13(r-1)<A+B-46,\qquad C<A-24,\\
 5A+16B<16(5r+7)+125.
\end{gathered}\tag{10}
$$
Aquí está el argumento. En un corte $(x,L)$ con $64\le r$, $45r+56\le4x$, $x\le13r$, $r-2\le L$, $x+7L<21r+35$ y $13(r-1)<x+L$, cualquier paso de holgura a lo sumo 22000 cumple
$$
 0\le x-R\le12,\quad 0\le L-z\le11,\quad
 J=88(120p+252q+183w-4995)\ge5544 .
$$
En efecto, $m\ge1$ por `Shore.capExact` y $4R\ge45r$ por el límite de pendiente 2 y la holgura supuesta. Se sustituye la pendiente $-2/5$. Las cotas de $p+w$ dan los límites de desplazamiento. Para $q\le12$ se excluye $w=1$ por la pareja derecha y se descarta $(14,12,2)$ por la izquierda. La cuenta lineal restante muestra que $J\le10912$ obliga a $(16,11,2)$, cuyo contacto de pareja exige $5x+16L\ge16(5r+7)$.

Si la holgura total fuera a lo sumo 22000, las holguras individuales también. Las condiciones (10) garantizan al menos tres pasos y mantienen las hipótesis anteriores en sus tres inicios. Cada uno tiene holgura a lo sumo $22000-2\cdot5544=10912$, así que los dos primeros serían $(16,11,2)$. El primero rebaja $5x+16L$ en $5\cdot9+16\cdot5=125$. La última desigualdad de (10) impide el segundo. Esta separación se puede aplicar a cualquier intervalo del camino.

## 8. Qué se pierde al olvidar la primera trayectoria

En $r=80$ hay un descenso de 17 pasos admisibles desde $(465,112)$ hasta $(262,257)$ con pérdida neta 15, seguido de un cruce $(5,16,5)$ a $(251,268)$ de saldo $-1$. Se reproducen las 18 ternas en `controls78.py` y la prueba `Lake.example80`. En todos los datos siguientes $A=995$ y $j(A,B)=7$. El cruce pide $2(H-15)-7\ge1$, es decir, $H\ge19$.

* En $(B,H)=(100,10)$ se cumplen las condiciones de extremos de `Lake.Case` con igualdad en la primera comparación de (3). Pero la igualdad exigiría que el primer paso fuera $(15,12,1)$, con $11(B-3)\le A-3r-3$, lo que falla. Véanse `Lake.must` y `Lake.falseFront`.
* En $(105,12)$ las cotas de `Lake.Case` vuelven a cumplirse. La desigualdad (9) exige $H\ge19$ para estos extremos de llegada al máximo, así que `Lake.ruledOut` descarta todos los valores que incumplirían (1).
* En $(100,18)$ se cumplen incluso las dos nuevas cotas de extremos de la sección 7. Sin embargo la holgura de (9) vale 22000 y se cumple (10). De hecho para $B=100$ y todos los valores $H$ que incumplirían (1), `Lake.saved` excluye la primera trayectoria.
* Con $(99,18)$ la holgura pasa a 27720. `Lake.limitOfProjection` verifica todas las condiciones condensadas de `Lake.Frame`, incluida la prueba de tres pasos en las dos partes y en el camino completo. **No se ha producido un camino de entrada**. La conclusión es que no se puede excluir `Frame` por sí solo.

La separación entre una condición de extremos y una trayectoria es esencial. El ejemplo contiene el descenso y el cruce en el modelo auxiliar. No da una palabra deficitaria ni muestra que el criterio del cruce sea falso para caminos reales.

## 9. Reproducción y alcance

En el paquete hay 22 módulos nuevos y 138 dependencias. Se incluyen 83 consultas de axiomas. Tres no requieren ninguno, una da solo `propext` y las otras 79 dan `propext`, `Classical.choice` y `Quot.sound`. Los controles aritméticos de ejemplos no participan en la demostración. Desde la carpeta extraída, con Lean 4.37.1 y Python 3 con las aserciones habilitadas, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce78.sh
```

El enunciado preciso `Lake.necessary` retiene, junto con `Frame`, la condición `Below` de existencia de un camino cuyo saldo no supera el máximo y `Descent` para el tramo posterior. Las cotas de los 67 intervalos no sustituyen por equivalencia estas dos condiciones. Queda por controlar la llegada efectiva al máximo conjuntamente con el descenso y el cruce. Las comparaciones racionales auxiliares de XLIII y XLIX siguen separadas. Tampoco se da en esta nota una clasificación analítica de los demás multiplicadores.
