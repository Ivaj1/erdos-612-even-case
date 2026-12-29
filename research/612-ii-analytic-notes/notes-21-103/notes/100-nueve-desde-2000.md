# Erdős 612(ii) · El multiplicador nueve desde el rango 2000

**Ivaj · Nota C.** Asistencia de IA en investigación, experimentación, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 100`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 100 --export nota-100` y entre en `nota-100`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $r\ge2000$ entero, $t=9$, $d=27r-9$. Entonces cualquier palabra admisible de periodo $N>0$ cumple
$$
 \boxed{\sum_{i=0}^{N-1}a_i\ge9rN.}
$$
La palabra constante $a_i=9r,\ u_i=9$ da la igualdad. `E612.Rill.nineWords` es un teorema sobre palabras sin premisas pendientes de precio, geometría o cobertura. Admite cualquier longitud y cualquier mezcla de pasos y cruces.

Se reduce de 10000 a 2000 el rango suficiente de la prueba de XCIX, se utiliza una sola función de desviación y se elimina la división en dos demostraciones en la zona crítica. Se combina un argumento analítico con **aritmética finita explícita en el núcleo de Lean**. Se evalúan sumas sobre ternas, siempre con los mismos intervalos independientemente del rango. No se consultan certificados de v30 ni salidas de un programa externo. La clasificación completa por medios puramente analíticos sigue abierta. XLIII trataba desde 500 mediante una prueba geométrica con cálculos externos.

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
Se pide el contacto exacto del centro $y$, los dos contactos de sus vecinos con $y$ y las dos marcas. Es la hipótesis `Bank.Window`, necesaria en la palabra. En particular $qx+py\le2rpq$ y $qz+wy\le2rqw$. En adelante $D=x-L$, $s=\alpha+\beta=2q-p-w$ y $D'=R-z=D-s$. Un paso superior parte de $D\ge0$. Se usan $p+2q\ge29$ en pasos superiores y $q\ge7$, con $p+w\ge99,38,26,21,18,16,15$ para $q=7,8,9,10,11,12,13$ respectivamente.


## 2. Pérdida constante de la entrada

Aplicamos la reducción de XCIII, secciones 2 y 3. Se mantiene la expresión
$$
 P_0=[x+L-12r-1]_+,\quad \Phi=2x+13L+B_*,\quad
 Z_{37}=\Phi-12P_0/7,\qquad Z_{51}=\Phi-5P_0/7
$$
donde
$$
 B_*=\left[\min\left(\tfrac{12}{31}(x-12L-\tfrac{18}{5}r),\
             \tfrac{12}{19}(x-6L-6r+18),\ x-\tfrac{33}{5}r-1\right)\right]_+ .
$$
En esta sección las coordenadas son enteras. En la llegada iniciada en $(A,B)$ se pone $j=\operatorname{tag}(A,B)$ y $k=7-j\ge0$. Escribimos
$$
 T=2x+L,\quad J=\min(14r,\max(x+14L,T-13r)),\qquad
 K=67(T+[L-r]_+)+24(J-14r).
$$
Afirmamos que
$$
 K(A,B)\ge1809r-6834-182k.                                         \tag{1}
$$
Por `Port.distance` basta una de las tres hipótesis
$$
 A+B\ge14r-51-k,\quad 2A+B\ge27r-57-k,\quad A+2B\ge27r-89-2k .
$$
En la primera, $T+[B-r]_+\ge2(A+B)-r$. La marca $2A+B\le27r-9$ implica $B\ge r-93-2k$ y en general $J$ puede perder valor. Damos el detalle exacto. Si $J<14r$, entonces $A+14B<14r$ y por tanto $13B<51+k$. Junto con $B\ge r-93-2k$ se obtiene $27k>13r-1260$. Así $k\ge51$ para $r\ge2000$ y $14r-J\le51+k\le2k$. La pérdida es a lo sumo $134(51+k)+48k=6834+182k$. Si $J=14r$ basta la primera parte. En la segunda hipótesis $T\ge27r-57-k$ y $J\ge14r-57-k$, y basta $91(57+k)\le6834+182k$. En la tercera $B\le A$ implica $A+B\ge(2/3)(27r-89-2k)$. Si $k\le12r-25$ esto da la primera hipótesis. Si $k>12r-25$ basta $K\ge-336r$, por positividad de las anchuras. `Crag.endCredit` verifica (1) por aritmética lineal.

Sea $I$ la suma de $m$ hasta el origen del primer paso de saldo no positivo, incluyendo como posibilidad la ventana negativa disponible en el máximo. Se escribe $b=2I-j$ para el presupuesto doble. Como en XCIII se usa
$$
 K(A,B)\le K(x,L)+1675 I,\quad
 1147K\le51925 Z_{37}+223320r,\quad 51K\le1675 Z_{51}+24790r .
$$
Con (1), $K\le67(2x+L+[L-r]_+)$ y las restricciones del primer paso se obtiene
$$
 \begin{aligned}
 37b/2&\ge2r,\\
 Z_{37}+37b/2&\ge35.659r-281,\\
 Z_{51}+51b/2&\ge40.28r-387,\\
 0.4\Phi+37b/2&\ge39.81r-2.16(x-L).
 \end{aligned}                                                      \tag{2}
$$
La última desigualdad se deduce usando $[L-r]_+\le L$, $\Phi\ge2x+13L$ y $39.96r-281\ge39.81r$. Las constantes están verificadas en `Crag.initial`.

## 3. Cuánto cuesta el último paso antes de la banda

Un paso superior con $m\ge0$ cumple
$$
 \boxed{37m+\Delta Z_{37}\ge3[s-18]_+,\qquad
        51m+\Delta Z_{51}\ge4[s-18]_+.}                              \tag{3}
$$
La no negatividad es la de XCIII, probada de nuevo en `Crag.g37` y `g51`. Para $s>18$ escribimos $n=s-18$, $v=w-1$. Entonces
$$
 \alpha=14+(n+m)/3-v,\quad\beta=4+(2n-m)/3+v,\quad
 37m-6\alpha+9\beta+72=24+4n+32m+15v.
$$
La caída de $B_*$ está acotada por el máximo de cero, $12(\alpha+12\beta)/31$, $12(\alpha+6\beta)/19$ y $\alpha$. Sustituyendo, los cuatro términos son a lo sumo
$$
 24+100n/31+m/3+132v/31 .
$$
Por otra parte, el aumento de $12P_0/7$ es a lo sumo $12[w-p]_+/7\le4n/7+24v/7$. La suma de las dos cotas no supera $24+4n+32m+15v$, ya que $100/31+4/7<4$ y $132/31+24/7<15$. Por tanto ambos precios cubren incluso $4(s-18)$ en esta región. `Crag.extra` verifica (3) con la desigualdad más débil para el primero.

Ahora sea $d=(x-L)/r,\ U=17/2,\ H=\Phi/r$ y $\lambda_\theta=\theta b/(2r)$, actualizando $b$ en $2m$ tras cada paso. Por (3) se propagan las tres primeras cotas de (2) hasta la última entrada en $0\le d\le U$. Se procede como en `Crag.cut` y `enough`. El margen restante de los saldos parciales es a lo sumo $r$ por la primera cota. Una vez alcanzado un paso negativo $x\le15r/2$, y la suma de $x$ y el margen restante no aumenta, por `Lake.book`. Si el primer corte de (2) ya inicia el tramo contenido en la banda, se mantiene
$$
 H+\lambda_{37}\ge35.51,\qquad 0.4H+\lambda_{37}\ge39.81-2.16d.       \tag{4}
$$
Si se entra desde fuera de la banda en un paso de saldo no negativo se tiene $s\ge r(U-d)$ en la llegada. Por (2) y (3),
$$
 H+\lambda_{37}\ge35.48+3(U-d),\qquad
 H+\lambda_{51}\ge40.04+4(U-d).                                     \tag{5}
$$
Basta $35.659-(281+54)/2000>35.48$ y $40.28-(387+72)/2000>40.04$. No se vuelve a restar el coste de entrada en cada cambio de dirección posterior.

## 4. Una sola función de desviación

Sea
$$
 Q(d)=\max(49-5d,\ 43-14d/5,\ 25).
$$
Tomamos el máximo $a$ de $Q(d)-H$ entre los cortes de la banda y el extremo final de XCIII. Si el cruce tiene $m\ge0$ se omite su coste no positivo. Si tiene $m<0$ se incorpora solo hasta la intersección con $d=0$ y el coste se multiplica por $\xi=(x-L)/s$. `Burr.finalChoice` y `Ness.choose` conservan la suma y el corte, que puede estar en un extremo. Para cada tramo del camino se mantiene $H\ge Q(d)-a$ en los cortes.

La zona $a<-14$ se excluye por una identidad sencilla. En un paso de saldo negativo se tiene $q\ge14$, $L<z$ y
$$
 (2q-26)(x+z)\le(26-q)((2q-27)r+9-q)
$$
por suma de las dos parejas y $p+w\le26-q$. La diferencia entre los coeficientes necesarios es
$$
 25(2q-26)-3(26-q)(2q-27)=(q-16)(6q-91)\ge0,
$$
porque $q$ es entero. Luego
$$
 \boxed{3(x+L)\le25r.}
$$
La corrección $B_*$ se anula en el origen de una pérdida. Para $d\ge0$ resulta
$$
 H+5d=\frac{7x+8L}{r}=\frac{15(x+L)-(x-L)}{2r}\le62.5.
$$
Si $a<-14$ se tendría $H+5d>63$. Ningún paso, incluido el cruce, puede tener saldo negativo. Así concluyen `Ness.leftSum`, `frozen` y `stable`. La primera desigualdad sobre $x+L$ solo necesita las hipótesis de `Hill.Step` y el signo del saldo.

Para $a\ge-14$ hay dos elecciones
$$
 (\theta,C_\theta)=(51,40.04)\quad(a\le3),\qquad (37,35.48)\quad(a\ge3).
$$
En la igualdad se admiten las dos. Como en XCVIII y XCIX exigimos las dos desigualdades
$$
 \tau+H-H'\le F(d')-F(d),\qquad \tau\le M(d)-M(d'),\qquad
 \tau=-\theta m/r,                                                   \tag{6}
$$
con la modificación fraccionaria al final. Para la entrada basta
$$
 C_\theta+F(U)-F(d)\le H+\lambda_\theta.                            \tag{7}
$$
En el máximo se requiere una cota por cada recta $c-\kappa d$ de $Q$,
$$
 c-a+\int_0^U \max(-F',M'-\kappa)\le C_\theta .                     \tag{8}
$$
La versión de Lean usa diferencias y sumas enteras. Para la recta activa en el máximo se suma (6) con el primer precio antes de él y el segundo después. Como $M$ es no decreciente, se puede reemplazar el valor final por $M(0)$. La suma de los dos incrementos hasta el máximo se acota usando (8), integrando $M'-\kappa$ antes de la abscisa del máximo y $-F'$ después. En consecuencia el coste total se acota por $\lambda_\theta$ gracias a (7). El orden temporal de los pasos puede retroceder en la abscisa tantas veces como se quiera. Las dos sumas solo se separan una vez.

## 5. Control de la entrada para todos los desplazamientos

Se imponen
$$
 -11\le F'\le G(a),\quad 0\le M'\le16,\qquad
 G(a)=\begin{cases}
 4&a\le-7,\\
 7/2&-7<a\le-1,\\
 3&a>-1 .
 \end{cases}
$$
Si $a>1$ se pide además $F'\le1$ para $d\ge5.251$. Se pide $F'\le0$ cuando
$$
 11(Q(d)-a)\le37d-54+2.5.                                          \tag{9}
$$
La entrada (5) cubre inmediatamente (7).

En (4), para $\theta=51$ tenemos
$$
 H+\lambda_{51}\ge
 (51/37)(39.81-2.16d)+(1-0.4\cdot51/37)(Q(d)-a).
$$
Para $a\le1$ se compara con $40.04+G(a)(U-d)$. Basta sustituir $a=-7,-1,1$ con las pendientes respectivas $4,7/2,3$ en $d=0,30/11,45/7,U$. El menor margen en las doce sustituciones supera $0.108$. Para $1<a\le3$, en $d\le5.251$ se usa $a=3$ y pendiente 3 en $0,30/11,5.251$. Para $d\ge5.251$ se usan conjuntamente las dos desigualdades de (4). Como funciones de $H$ las dos cotas inferiores tienen pendientes opuestas y se cruzan en $H=(2.16d-4.30)/0.6$. Por tanto
$$
 H+\lambda_{51}\ge (51/37)35.51-(14/37)(2.16d-4.30)/0.6
 \ge 40.04+(U-d).
$$

Para $\theta=37$ se usa (4) para obtener
$$
 H+\lambda_{37}\ge35.48+J(d),\qquad
 J(d)=[4.33-2.16d+0.6(Q(d)-a)]_+ .
$$
En $J>0$ la pendiente de $-J$ supera o iguala 3 antes de $45/7$ y es mayor que 1 después. Si $J=0$ se cumple (9). En efecto $11(Q-a)\le39.6d-11\cdot4.33/0.6\le37d-51.5$ para $d\le8.5$. Integrar da (7). `Ness.hinge` comprueba el cruce de $J=0$ en la malla, y `upper`, `first`, `last` y `ticket` verifican todo el empalme.

## 6. Errores de contacto y construcción de las funciones

Para $s\le0$ se conservan las cotas `Crag.backwards` con constantes 16 y 11. Para $s>0,m\ge4$ basta $37m+\Delta\Phi\ge5s$ porque $G(a)\le4$. En los pasos restantes se tiene $s\le54$ y $q\ge11$. Si hay corrección positiva $B_*$ en un extremo, se tiene $m\ge0$, $37m+\Delta\Phi\ge0$ y en ese extremo $11H\le37d-54$. En todo el segmento se cumple (9) por $92\cdot54/2000<2.5$. Queda cubierto el paso.

Sin corrección, escribimos $Y=L/r$ al principio e interpolamos las coordenadas. En todo el segmento se tiene
$$
 \begin{aligned}
 q(d+Y)&\le p(d+2Y+2q-27)+\epsilon,\\
 qY&\le w(d+2Y+2q-27)+\epsilon,\\
 2d+15Y&\ge Q(d)-a,
 \end{aligned}
 \qquad
 \epsilon=\begin{cases}0.01&m\le0,\\0.1&m>0.\end{cases}
$$
En efecto, el exceso de la primera pareja antes de normalizar es a lo sumo
$$
 E=\left[p(9-p)+[(p-q)(q-w+p)]_+\right]_+ .
$$
Se usa la pareja en el origen y se suma la parte positiva del cambio hasta el otro extremo. Si $p\le q$, el primer término es a lo sumo 20 y el segundo a lo sumo $6\cdot27$ por $q-w+p\ge-6$. Si $p>q$, el primero es negativo y el segundo a lo sumo $7\cdot28$. Si $m\le0$ se tiene $q\ge14$ y el segundo término se anula. Así $E\le200$ y en el último caso $E\le20$. La otra pareja resulta por reflexión. La última fila se sigue de la convexidad de $Q$. Para el cruce solo se impone esta fila hasta su intersección. Se obtienen las parejas de los dos extremos completos por `Crag.facets` y `Burr.facesFit`.

La fórmula de XCIX se aplica sin suponer los resultados aritméticos de aquella nota. La malla de escala $\rho=2945\cdot675ir$ tiene $\rho\ge10^9$, con $i=1$ si no se prorratea el cruce e $i=s$ en otro caso. Los nuevos extremos en cuartos son
$$
 -56,-28,-21,-10,-6,4,12,24,32,48,68,96,140 .
$$
Se usa además $[35,\infty)$ eliminando la fila del máximo y poniendo base cero como en XCIX. En cada intervalo restante $[A/4,B/4]$ se utiliza como base para la recta $(c,\kappa)$ el valor $-\min(\kappa,G(B/4))$, que respeta la cota $G(a)$ incluso en las fronteras. La petición en $5.251$ se activa para $B>4$. En la proyección de (9) los términos constantes de los numeradores de XCIX pasan a $5905000,26225000,3265000$. La tolerancia de la proyección de los pasos de saldo no positivo pasa de 20 a 100 diezmilésimas. Las alturas exigidas por las dos componentes de (6) se calculan igual que en XCIX.

`Rill.demand` verifica que la fórmula contempla todo paso con $s>0,m\le3$ sin corrección y las peticiones auxiliares. `RillCost0` a `RillCost12` evalúan `Rill.check` directamente por `decide +kernel`. En cada comparación se consideran las 1140 ternas anteriores a los descartes, y las peticiones retenidas se agrupan por niveles. Se usan doce intervalos y una semirrecta para todo el rango. El margen mínimo que informa el cálculo de contraste es $20594099/10^9$ en $[6,8]$ para la recta $(43,2.8)$. La afirmación formal que se necesita es la no negatividad del margen. El valor exacto mínimo es un diagnóstico externo.

`Rill.verified` demuestra `Ness.scalar`, `Ness.reduce` demuestra la compensación de todo camino desde la entrada y `Crag.nine` enlaza con la palabra cíclica. La nueva demostración hereda el trabajo hasta XCII y emplea versiones adaptadas de los argumentos de XCIII y XCVIII–XCIX. No invoca los resultados finales desde 10000.

## 7. Reproducción y alcance

En una carpeta independiente con Lean 4.37.1 y Python 3, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls107.py
sh reproduce107.sh
~~~

El guion permite compilar los 482 módulos en orden. Se han recompilado los 49 módulos de esta variante con las fuentes de sus 433 dependencias previas verificadas por huellas. Se aconseja compilación secuencial para los módulos que evalúan sumas. Dos evaluaciones grandes se interrumpieron al compartir memoria y se completaron por separado. De las 132 consultas de axiomas, 129 usan `propext`, `Classical.choice` y `Quot.sound`, una usa `propext` y `Quot.sound` y dos no usan axiomas. El guion de contraste es independiente del teorema.

Esta nota no hace afirmaciones nuevas para $r<2000$. Conserva la distinción entre el teorema formal sobre palabras y la equivalencia previa con grafos citada al inicio. Para bajar el rango hay que justificar nuevas cotas de entrada y nuevos márgenes en la proyección o cambiar de argumento. El cálculo finito de ternas tampoco ha sido sustituido por una desigualdad simbólica general. No se presupone monotonía entre multiplicadores.
