# Erdős 612(ii) · Giro central y déficit exacto en doce y catorce

**Ivaj · Nota CXXI.** Asistencia de IA en investigación, búsqueda experimental de los parámetros, programación, verificación y exposición. Se utilizan la reflexión de las notas XVII y LXV, el enlace de XXXII, los contactos y el redondeo triangular de CVI. Las dos fórmulas se han obtenido con ayuda de optimización lineal. Su prueba usa identidades e inecuaciones enteras y es independiente de la clasificación computacional y de la búsqueda.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultado

Para enteros $r$ y $m\ge1$, en cualquiera de los dos casos
$$
             (r\ge57,\ t=12m),\qquad (r\ge58,\ t=14m)
$$
existe una palabra admisible de periodo $N>0$ con
$$
                     \boxed{\sum_{i=0}^{N-1}a_i=rtN-m.}
$$
El signo es negativo para la cota de diámetro. Son los teoremas `Linden.sharp` y `Linden.negatives`. La prueba da una fórmula en $r$ para cada uno de los dos generadores. [LI](../../notes-21-103/notes/051-doce-500.md) cubría ambos desde $r=500$ y otros multiplicadores tienen ya resultados independientes. Los dos nuevos umbrales son suficientes. No se afirma su optimalidad.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Con $d=t(3r-1)$, las condiciones son $1\le a_i\le 2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $k_i=\lceil a_i/u_i\rceil\le 2r$ y
$$
      a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Los índices son periódicos y se cuentan ambos vecinos con multiplicidad. El déficit $\Delta=rtN-\sum_i a_i$ verifica $3\Delta=\sum_i(t-u_i)$. La definición `Linden.Exact` conserva el valor de $\Delta$ con las mismas condiciones que `Large.Counter`. El lema `turnExact` adapta la lectura de `Large.Failure.counter`.

## 2. Por qué introducir un giro central

Por ahora $m=1$. Escribamos $t=2s$, $s\in\{6,7\}$, $P=3s$, $W=P-1$. Desde un corte de anchura presente $x$ y previa $B$, un paso de tipo $(p,q,w)$ escribe
$$
       (x,y,z)=(x,d+p-x-B,B+q-p),\qquad
                   (x,B)\longmapsto(x+w-q,z).
$$
Los excesos de esas tres capas son $p,q,w$. La diferencia de coordenadas baja en $2q-p-w$. El paso contribuye $6s-p-q-w$ a $3\Delta$.

Sean $D_0$ y $G$ la suma de esas bajadas y la suma de esas contribuciones en un recorrido inicial. Insertamos entre el recorrido y su reflejo **un solo paso** de tipo $(6,Q,6)$, con
$$
       Q=4s-3,\qquad C=Q-6,\qquad F=6s-Q-12.
$$
Escribiendo $D=D_0+C$, empezamos en $(D+s,s)$. Antes del paso central se tiene $x=B+C$, así que el paso lleva $(x,B)$ a $(B,x)$. El recorrido inverso con $p,w$ intercambiados lleva al corte $(s,D+s)$. Incluso si se omiten filas enteras, el giro ensambla los dos lados. Son `Route.join`, `many` y `bend`.

Se añade una capa $s$ de exceso uno y después $k$ ternas de enlace. Con $B=D+s$ al principio, cada terna escribe
$$
              (d+1-s-B,\ B+W,\ s),\qquad B\longmapsto B+W .
$$
Los excesos de las ternas son $(P,P,1)$. Para cerrar y obtener déficit exactamente uno necesitamos
$$
   2D+3s+Wk=d+1,\qquad 2s-1+2G+F-k=3.                       \tag{1}
$$
Sin paso central, en doce se tendría $W=17$ y $k$ impar por la primera identidad con $D=D_0$. Así $3\Delta=11+2G-k$ sería par en toda esa familia. El giro con $Q=21$ tiene $F=3$ y cambia la paridad necesaria.

La segunda condición de (1) fija $k=4s-13+2G$. Al sustituir en la primera queda una sola ecuación
$$
       D_0+WG=
       \begin{cases}
          18r-123 & (s=6),\\
          21r-186 & (s=7).
       \end{cases}                                           \tag{2}
$$
Por ello se puede hacer que **todo** error de redondeo se cancele en el cierre y en el déficit a la vez.

## 3. Repeticiones explícitas

Se usan ocho filas sucesivas de paso $(p_i,q_i,w_i)$, con multiplicidades enteras $n_i$ posiblemente nulas. Sea $M=1000$. Con los datos que siguen para cada $s$ definimos sucesivamente para $j=1,\ldots,7$
$$
 \xi_j=\frac{h_j+b_j(r-R)+\sum_{\ell<j}U_{j\ell}\varepsilon_\ell}{M},
 \qquad z_j=\lfloor\xi_j+1/2\rfloor,\qquad
 \varepsilon_j=z_j-\xi_j .
$$
La matriz $U$ es triangular inferior de diagonal $M$. Los índices superiores a cada fila se rellenan con ceros. Con los vectores unitarios $e_i$ en ocho dimensiones,
$$
 \begin{aligned}
 n&=A(r)(e_1-e_2)+Yz,\\
 Mn&=MA(r)(e_1-e_2)+Y\big(h+b(r-R)+U\varepsilon\big).
 \end{aligned}                                                \tag{3}
$$

### $t=12$, $R=57$

Tomamos $A(r)=41-6r$.

~~~
  i  p  q  w      filas de Y
  1 15 19  1  0  0  0  1  1  0  0
  2 14 20  1  1  0  0 -3  0  1  0
  3 12 20  2 -2  0  0  3 -2  2  0
  4 10 21  2  1 -1  0 -1  1 -2  0
  5  9 21  3  0  1 -1  0  0  0  0
  6  8 21  4  1  0  1  2  0  0  1
  7  7 22  4 -1  0  0  0  0  0 -2
  8  6 23  4  0  0  0 -2  0  0  1

       i       h       b       filas de U
       1 -180685   -3597    1000
       2    6150     114     182    1000
       3    3824      71     -27      27    1000
       4   44020     885    -157       0       0    1000
       5  258761    5174   -1361       0       0    1970    1000
       6   13263     264    -192       0       0     535     278    1000
       7   89936    1789    -365     -27     -26     -99      26       0    1000
~~~

### $t=14$, $R=58$

Tomamos $A(r)=-62+7r$.

~~~
  i  p  q  w      filas de Y
  1 17 23  1  1  0  1  0  0  0  0
  2 17 22  2  0 -2  0  0  0  0 -1
  3 14 23  3 -1  3  1  0  0  0 -1
  4 11 24  3  1 -1 -1  0 -1  0  1
  5 10 24  4 -2  0  0 -1  1  0  0
  6  8 26  4  3  0  0  0  0  1  0
  7  8 24  6 -1 -1 -1  1  0 -3  0
  8  8 23  7 -1  1  1  0  0  2  0

       i       h       b       filas de U
       1  -44682    -918    1000
       2  -18188    -382    1228    1000
       3 -297702   -6056     675    -803    1000
       4   48291     978    1149     -21    -372    1000
       5  -40204    -835    1051     -21     -93     668    1000
       6  135735    2769    -577     -99    -493     118       0    1000
       7 -309885   -6307    -236     311     907       0       0       0    1000
~~~

La fila $c$ de coeficientes de $D_0+WG$ es $(39,42,60,81,81,81,84,87)$ en doce y $(48,45,69,114,114,120,114,111)$ en catorce. En cada caso $cY=0$. Multiplicando la primera fórmula de (3) por $c$ se obtiene (2). `pick12` y `pick14` demuestran las identidades y las cotas de error de redondeo en Lean, con denominadores comunes enteros.

## 4. Contactos en el recorrido

Para $1\le p\le q$, en la pareja de anchuras $x,y$ con excesos $p,q$ basta
$$
              qx+py+(p-1)(q-p)\le 2rpq.                     \tag{4}
$$
En efecto, si $b=\lceil x/p\rceil$ entonces $bp\le x+p-1$. Se deduce $x+y\le bp+(2r-b)q$, que permite el cobro desde $y$ en $x$. La suma de conteos es a lo sumo $2r+1$. Cuando es $2r+1$, el tope para el cobro en $y$ es mayor en $q-p$ que el tope usado. Si es menor no hay cobro. Éste es `Fir.beside` de CVI.

En un paso de la primera mitad $1\le w\le p$, $p+w\le q$. Sus laterales tienen conteos a lo sumo $r$ por las cotas de abajo. Dos laterales de pasos contiguos nunca se cobran. En el centro podrían competir dos cobros. Por `Birch.shortage`, aun satisfaciendo (4) a ambos lados, un fallo conjunto exigiría $p+w\ge q+2$. Esta es la comprobación completa de `Fir.step`, también aplicada en el giro central.

Para cada fila escribimos $(X,B)$ al empezar y $(X',B')$ al acabar. Entonces $X'=X-n_i(q-w)$ y $B'=B+n_i(q-p)$. Se utilizan las seis expresiones siguientes, una vez por fila, todas con cota inferior cero.
$$
\begin{gathered}
  n_i,\qquad rp-X,\qquad rw-B',\qquad d+p-X-B-1,\\
  p\big((2q-6s)r+2s-q+B\big)-(q-p)(X-1),\\
  w\big((2q-6s)r+2s-q+X'\big)-(q-w)(B'-1).
\end{gathered}                                                \tag{5}
$$
Las dos últimas son (4) a la izquierda en el primer paso y a la derecha en el último, pues allí $y=d+w-X'-B'$. Entre esos dos extremos la expresión izquierda aumenta y la derecha disminuye al bajar $x$ y subir $B$. Además $x+B$ no aumenta, por $w\le p$. La altura central se mantiene positiva. Los límites de anchura $2d$ se siguen de $x,z\le rp\le d$ y $y\le d+p\le2d$. Los laterales son positivos por su movimiento y los extremos. El reflejo conserva todos los contactos.

En el último corte $(x,B)$ de la primera mitad hay cuatro cotas más
$$
\begin{gathered}
 d+1-3s-2D\ge0,\qquad D+4s-1-3s^2\ge0,\\
 6r-x\ge0,\qquad 6\big((2Q-6s)r+2s-Q+B\big)-(Q-6)(x-1)\ge0 .
\end{gathered}                                                \tag{6}
$$
Las dos últimas comprueban el giro, cuya altura central es positiva por $x,B\le6r$. Los dos laterales del giro coinciden.

**Verificación uniforme.** Cada forma entera $f$ de (5) o (6) se convierte con (3) en
$$
            Mf=\alpha(r-R)+\beta+\sum_j\gamma_j\varepsilon_j .
$$
Puesto que $|2\varepsilon_j|\le1$, basta $\alpha\ge0$ y $J=2(M+\beta)-\sum_j|\gamma_j|>0$, pues entonces $f>-1$. Para comprobar las sustituciones se calcula la constante en $r=R,\varepsilon=0$, y cada coeficiente por diferencia al incrementar en uno la variable correspondiente en la fórmula afín. Los mínimos de $(\alpha,J)$ sobre las 52 expresiones son $(12,14)$ en doce y $(15,22)$ en catorce, tomando los mínimos por separado. El cálculo de esos mínimos es auxiliar. Lean prueba directamente las desigualdades para $r$ arbitrario mediante `q12_1` a `q12_9` y `q14_1` a `q14_9`. Las 52 formas provienen de las ocho filas de la fórmula y del giro. Su número es independiente de $r$.

## 5. Empalme exterior, signo y múltiplos

En (1), $k\ge0$ por (6). La suma de anchuras en cada pareja de exceso común $P$ es $d-s+P=2rP$. El cobro del vecino de la pareja cabe exactamente en la holgura del conteo. Ninguna de estas dos anchuras supera $d+1-D-2s\le(2r-s)P$ por (6) y por el avance del enlace. Así se evitan cobros contra un separador $s$ de exceso uno. En los extremos del recorrido los laterales tienen conteo a lo sumo $r$ y el separador tiene conteo $s\le r$. Esto prueba los contactos del enlace incluso en los empalmes. Intervienen `Seat.bridge` y `Linden.finish`.

El periodo de la construcción es $N=6\sum n_i+4+3k$. La primera igualdad de (1) cierra las anchuras y la segunda implica $\Delta=1$. La prueba formal conserva el déficit exacto desde la suma de excesos hasta la palabra periódica. La fórmula de longitud se deduce contando las capas escritas y se usa en el control externo de ejemplos.

Al multiplicar **todas** las anchuras y excesos por $m\ge1$ se reemplaza $t$ por $mt$. Cada cociente $a_i/u_i$ se conserva y ambos cobros se multiplican por $m$. Esto da `exactLift` y `sharp`. Para una palabra deficitaria cualquiera también vale `dilate`. Sólo se deduce propagación a múltiplos.

**Ejemplos.** En $(57,12)$ salen $n=(2,1,2,2,2,1,1,2)$ y $k=73$, con 301 capas y 68 parejas de suma de conteos $2r+1$. En $(58,14)$ salen $n=(1,4,0,3,1,1,2,0)$ y $k=81$, con 319 capas y 80 parejas de ese tipo. `controls128.py` comprueba directamente las ecuaciones cíclicas, los dos cobros simultáneos y el déficit, también después de multiplicar por 2, 3 y 7.

## 6. Reproducción y límites

Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, desde `notes-119-124` ejecutar

~~~sh
set -e
python3 verify.py --export 121 nota-121
cd nota-121
sha256sum --quiet -c SHA256SUMS
sh reproduce128.sh
~~~

Se incluyen los 45 módulos de prueba, 13 nuevos en `E612.Linden`. El guion recompila en un directorio temporal y compara las 63 consultas de axiomas y los controles exactos con las salidas adjuntas. En la auditoría, 61 respuestas usan `propext`, `Classical.choice` y `Quot.sound`. Las otras dos usan sólo `propext`. Los controles en Python no se importan en las pruebas de Lean.

La construcción amplía dos regiones de signo negativo. Siguen pendientes otros rangos y multiplicadores de la clasificación puramente analítica, entre ellos el tratamiento general de los cruces largos en nueve y en $(12,10)$. No se ha reemplazado la prueba computacional global.
