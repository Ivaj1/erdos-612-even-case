# Erdős 612(ii) · Familias negativas para todos los multiplicadores desde diez, con rango al menos 360

**Ivaj · Nota CXXX.** Con asistencia de IA en investigación, diseño de fórmulas, optimización, verificación, programación y exposición. Se parte de las construcciones por reflexión y enlace de XXXII, LI, LII y CVI.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Enunciado

Para enteros $r\ge360$ y $t\ge10$ se construye una palabra deficitaria. En once, el enunciado desde 360 es el teorema sin hipótesis adicionales `E612.Marsh.eleven`. Para los multiplicadores de doce a 57 damos una demostración uniforme por progresiones, con aritmética entera externa detallada en la sección 5. Se completa el resultado usando `Fir.ten` de CVI para diez desde 130 y `Delta.global58` de LXXXI para $t\ge58$ desde $r=3$. La combinación anterior de LIII empezaba en 500. No se utiliza monotonía.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Con $d=t(3r-1)$, la palabra buscada es de periodo positivo $N$ y cumple
$$
\begin{gathered}
 1\le a_i\le2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 k_i=\lceil a_i/u_i\rceil\le2r,\\
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,\qquad
                 \sum_i a_i<rtN .
\end{gathered}
$$
Éste es el contenido de `Large.Counter`. Al pasar a naturales, los techos dan la división del código y las partes positivas coinciden con las restas truncadas. Se usa la dirección constructiva `Word.refute` de la reducción citada. La existencia de estas palabras descarta la cota eventual de diámetro. Para once el [control adicional](../checks/AuditScope.lean) convierte el testigo entero a las operaciones naturales de contacto y de suma. Se identifica la suma por inducción sobre el periodo, y `contact_pivot` da la regla de `Word`. Este último enlace con grafos se hace en papel.

## 2. Una construcción común

Escribimos $P=\lceil 3t/2\rceil$ y $W=P-1$. En la mitad inicial se usan direcciones $(p_i,q_i,w_i)$ con multiplicidades enteras $n_i\ge1$. Sean
$$
 D=\sum_i(2q_i-p_i-w_i)n_i,\quad G=\sum_i(3t-p_i-q_i-w_i)n_i,\qquad A=d+1-3H-2D .
$$
El separador $H$ y la longitud de enlace $k$ se eligen con $A=Wk$. Desde el estado $(x,B)=(D+H,H)$ se escribe por cada paso
$$
 (x,y,z)=(x,d+p-x-B,B+q-p),\qquad
               (x,B)\longleftarrow(x+w-q,z).
$$
Las dos coordenadas finales son iguales porque la diferencia ha disminuido en $D$. Se adjunta la inversión de toda la lista escrita. Después se escribe $H$, y a partir de $b=D+H$ se escriben $k$ ternas
$$
       (d+1-H-b,b+W,H),\qquad b\longleftarrow b+W.
$$
Se cierra la palabra sobre el primer elemento gracias a $2(D+H)+Wk=d+1-H$. La longitud es $N=6\sum n_i+1+3k$.

Los excesos interiores son $p,q,w$ y los de la mitad reflejada están invertidos. El separador tiene exceso uno y el enlace usa $P,P,1$. Pedimos en cada terna de la mitad inicial
$$
 \begin{aligned}
 &1\le x\le\min(rp,2d),\qquad 1\le z\le\min(rw,2d),\qquad 1\le y\le2d,\\
 &q(x+p-1)+py\le2rpq,\qquad q(z+w-1)+wy\le2rwq .                         \tag{1}
 \end{aligned}
$$
Los recuentos laterales son a lo sumo $r$. La cota $\lceil x/p\rceil\le(x+p-1)/p$ junto a (1) permite restar este entero de $2r$ y redondear $y/q$ hacia arriba. La misma comparación sirve a la derecha. Por tanto los recuentos vecinos en la parte reflejada suman a lo sumo $2r$, incluso uniendo filas o en el centro.

En los extremos pedimos
$$
 \begin{gathered}
 1\le H\le r,\quad A\ge0,\quad
 d+1-D-2H\le(2r-H)P,\quad d-H+P\le2rP,\\
                  (2P+1-3t)A\le W(t-4+2G).                              \tag{2}
 \end{gathered}
$$
Si $k>0$, las dos anchuras de cada pareja del enlace están entre $D+H+W$ y $d+1-D-2H$ por $A=Wk$. La primera anchura de la palabra da $D+H\ge1$. En particular las dos anchuras del enlace son positivas y no superan $2d$. Cada pareja del enlace tiene anchuras de suma $d+P-H\le2rP$ y cada miembro es a lo sumo $d+1-D-2H$. Su posible cobro contra el otro miembro se cubre con $k_iP-a_i$. El recuento de cada miembro es a lo sumo $2r-H$, y el separador vecino no necesita recibir ni pagar ese cobro. En los dos empalmes con la parte reflejada bastan los recuentos laterales a lo sumo $r$. Finalmente
$$
       3\big(\sum_i a_i-rtN\big)=1-t+(2P+1-3t)k-2G\le-3 .
$$
Los lemas `Marsh.bothEnds`, `row`, `chain` y `close` verifican la interpolación en una fila, la concatenación y la conclusión desde (1) en los dos extremos de cada fila y (2), usando `Lane.series` y `Lane.close`.

## 3. Cómo se obtiene la congruencia

Las cantidades enteras $z_i$ de esta sección son parámetros de redondeo. El $z$ sin índice de la sección 2 denota una anchura.

**Once.** Usamos diecinueve direcciones, iniciadas por $(17,16,1)$. Definimos $n_2,\ldots,n_{19}=z_{19},\ldots,z_2$ en ese orden y
$$
 n_1=-1+3z_1+\sum_{i=2}^{19} [2q_i-p_i-w_i]_3 n_i ,
$$
donde $[a]_3$ es el representante de $a$ módulo tres en $\{-1,0,1\}$. Como $2q_1-p_1-w_1=14\equiv-1\pmod3$, se tiene $D\equiv1\pmod3$. Tomamos
$$
               H=(33r-10-2D)/3,\qquad k=0 .
$$
La capa central $H$ cierra la reflexión directamente. El cambio respecto del enlace largo de LII está en permitir que esta anchura crezca con $r$ y en una primera fila con $q-p=-1$. El procedimiento cubre todos los rangos desde 360 sin separar clases de $r$.

**Los demás multiplicadores.** Sea $T$ el inicial de la progresión y $t=T+4s$ para $T$ par, $t=T+6s$ para $T$ impar, con $0\le s\le K$. Tomamos las coordenadas $z_i$ en orden directo si $\eta=0$, inverso si $\eta=1$. Llamamos $C_1,\ldots,C_m$ al resultado, $C_0=0$. Las diferencias $C_i-C_{i-1}$ dan los $n_i$ salvo por el ajuste impar.

* Para $t=2a$ ponemos $L_0=d+1-3a-2D$, $H=a+(aL_0\bmod W)$ y $k=3\lfloor aL_0/W\rfloor-L_0$. Se tiene $a\le H\le a+W-1$. La igualdad de cierre se sigue de $W=3a-1$.
* Para $t$ impar se resta $H+hs$ a la primera multiplicidad. Esta dirección es $(P-1,P,1)$. Así $D=D_0-PH$ donde $D_0$ se calcula descontando sólo $hs$. Tomamos $L_0=d-2D_0$, $H=1+(L_0\bmod W)$ y $k=\lfloor L_0/W\rfloor+2H$. Se tiene $1\le H\le W$ y $A=L_0+1-H+2WH=Wk$.

Se formalizan estas identidades en `bridgeEleven`, `bridgeEven` y `bridgeOdd`. Las progresiones pares de inicios 12 y 14 cubren los pares hasta 56. Los impares 13, 15 y 17 se tratan por separado y los de inicios 19, 21 y 23 cubren los demás impares hasta 57. En estos casos las direcciones son las de LI, con nuevos recuentos y nuevas cotas.

## 4. Una regla de redondeo

Se usan enteros $L,\lambda_i,\mu_i$ y una parte triangular estrictamente inferior $U_{ij}$. La función $\lfloor x+1/2\rfloor$ redondea al entero más próximo, resolviendo el empate hacia arriba. Con $R=r-360$ evaluamos por orden de fila
$$
 \begin{aligned}
 a_i^*&=\lambda_i+\mu_i R,\qquad b_i^*=\sum_{j<i}U_{ij}e_j,\\
 v_i&=\lfloor b_i^*/L+1/2\rfloor,\qquad
 z_i=\lfloor (a_i^*+v_i)/L+1/2\rfloor,\\
 e_i&=Lz_i-a_i^*-v_i,\qquad f_i=Lv_i-b_i^*.
 \end{aligned}
$$
En particular
$$
 L^2 z_i=L(\lambda_i+\mu_i R)+\sum_{j<i}U_{ij}e_j+Le_i+f_i,\qquad
                       2|e_i|,\ 2|f_i|\le L .                            \tag{3}
$$
Los errores se vuelven a introducir en las filas posteriores para compensar su efecto en los contactos. Las constantes se eligieron con optimización lineal. La prueba usa únicamente (3), que admite ambas elecciones en los empates.

Los bloques de abajo tienen por cabecera $T,L,K,h,\eta$. Para once se usa sólo $T,L$ de la cabecera. Cada fila da $p,q,w,p',q',w',\lambda_i,\mu_i$ y las entradas no nulas $j=U_{ij}$ con índices desde uno. La dirección real es $(p+sp',q+sq',w+sw')$. Los parámetros están también en `sweep137.py`. Son los mismos en todo el intervalo $r\ge360$.

~~~
11 10000 0 0 1
17 16 1 0 0 0 383681 1057
14 18 1 0 0 0 22356 62
15 17 1 0 0 0 94978 286
17 16 1 0 0 0 54339 132 2=-10000 3=-9000
18 16 1 0 0 0 93167 263 4=-11111
15 17 1 0 0 0 94344 248
13 18 1 0 0 0 67672 200 5=-10000 6=-8007
12 18 2 0 0 0 114296 343
11 18 2 0 0 0 21848 41 7=-9000 8=-4596
10 19 2 0 0 0 30169 89 9=-10359
9 19 2 0 0 0 21549 60 8=-2989 9=-245 10=-8206
8 20 2 0 0 0 94353 261 8=-490 11=-10225
10 18 3 0 0 0 177923 508 6=351 8=717 10=-4025 11=-563 12=-10000
8 19 3 0 0 0 57254 147 1=-5000 6=2108 8=288 10=-997 13=-10000
9 18 4 0 0 0 217014 621 14=-17581
7 19 4 0 0 0 332889 901 1=-10000 6=1993 8=1925 9=-604 11=-225 12=10000
6 20 4 0 0 0 274316 763
6 19 5 0 0 0 109984 313 15=-10000 16=-5708
5 20 5 0 0 0 117611 368 14=-2419 16=-12570 18=-10000

12 1000 11 0 1
15 19 1 6 6 1 87172 254
11 20 2 4 7 1 72625 222
8 21 3 3 7 1 61084 197
7 21 4 3 7 1 49194 149 1=642
6 21 5 2 7 2 29316 94 1=879

13 1000 0 0 0
19 20 1 0 0 0 121036 357
21 19 1 0 0 0 134795 427
18 20 1 0 0 0 175290 551
16 21 1 0 0 0 179669 561 2=334 3=316
17 20 2 0 0 0 200420 618
14 21 2 0 0 0 207326 653
12 22 2 0 0 0 215930 664
13 21 3 0 0 0 222088 702
11 22 3 0 0 0 233869 718
10 23 3 0 0 0 235874 725
10 22 4 0 0 0 248546 758
9 22 5 0 0 0 262073 794
7 23 5 0 0 0 269105 813
6 24 5 0 0 0 273968 827
6 23 6 0 0 0 277427 835 5=147 6=118 7=-118 8=118 9=42 10=-42 12=118 13=42 14=-42

14 1000 10 0 0
17 22 1 6 6 1 19626 58
13 23 2 4 7 1 31622 104
9 25 3 3 7 1 49144 150
8 25 5 2 7 1 59660 154
7 25 6 2 7 2 70782 203

15 1000 0 0 1
22 23 1 0 0 0 269286 760
18 24 2 0 0 0 255613 722 1=415
15 25 2 0 0 0 246684 698 1=436 2=157
13 26 3 0 0 0 233455 663
12 26 4 0 0 0 219460 624
11 26 5 0 0 0 201440 574 1=180 2=133 3=-194
8 28 5 0 0 0 191896 564 1=59 2=236 3=-209 6=-85
9 25 8 0 0 0 170253 483 3=-437 6=-26 7=-800

17 1000 0 0 1
25 26 1 0 0 0 265226 724
21 27 2 0 0 0 244389 665 1=902
19 27 3 0 0 0 233770 638
14 29 4 0 0 0 221673 603
14 28 5 0 0 0 208710 568 1=1360 2=-97 4=48
13 28 6 0 0 0 191810 522
10 30 7 0 0 0 165084 448 1=486 2=-94 4=47 5=-145 6=-400

19 1000 6 8 0
28 29 1 9 9 0 147263 433
25 30 2 9 9 1 184650 532
26 29 3 9 9 1 186655 594
20 32 3 8 10 1 205378 601
20 31 4 7 10 1 210820 636
16 32 4 5 10 1 217561 656
15 32 6 5 10 2 234424 701
13 32 7 4 10 2 243168 732
9 36 6 3 11 2 251644 750
9 34 8 3 10 3 255042 766
10 33 9 4 10 3 261149 774

21 1000 6 12 0
31 32 1 9 9 0 164748 445
24 35 3 6 11 1 174396 525
20 37 4 7 11 1 195091 584
17 37 6 5 11 2 212204 594
15 37 7 4 11 2 225311 630
12 39 7 4 11 2 240707 673
12 36 11 3 11 3 255493 713

23 1000 5 8 0
34 35 1 9 9 0 140549 414
30 36 3 9 9 1 142554 499
24 38 4 5 11 1 159298 557
19 40 5 5 11 1 181168 593
17 39 8 4 11 2 199573 647
13 41 10 3 11 3 220809 696
~~~

## 5. Comparaciones aritméticas

Especificamos cómo comprobar las fórmulas en todo el dominio sin generar palabras.

1. Se verifica la positividad de cada dirección, $rp,rw\le2d$ y $n_i\ge1$. Dentro de una fila que se inicia en $(X,B)$, sustituimos $x=X-j(q-w)$ y $B_j=B+j(q-p)$ en (1). Todas las diferencias son afines en $j$. Basta comprobar $0,n_i-1$. Se comprueba además (2).
2. Para once sustituimos el valor de $H$ de la sección 3. Para cada otra familia tomamos los dos extremos del intervalo de $H$ de esa sección. Las expresiones son afines en $H$. En particular la corrección en la primera fila impar sólo añade una dependencia lineal en $H$, pues $P$ queda fijo al fijar $s$.
3. Al introducir (3), cada diferencia tiene la forma $\alpha+\beta s+\gamma s^2$, con coeficientes afines conjuntos en $R,e_i,f_i$. El verificador expande los polinomios y comprueba también esta afirmación de grado. Para $K=0$ basta $\alpha$. En otro caso se usan $Q(0),2\alpha+K\beta,Q(K)$ por la identidad
$$
 K^2Q(s)=(K-s)^2Q(0)+s(K-s)(2\alpha+K\beta)+s^2Q(K).
$$
4. En cada una de estas formas $a+bR+\sum_j c_j e_j+\sum_j d_j f_j$ bastan
$$
                   b\ge0,\qquad 2a\ge L\sum_j(|c_j|+|d_j|).
$$
La expansión se hace con racionales exactos, y se eliminan los denominadores multiplicando por $3L^2$. Las dos desigualdades se prueban para cada una de las 5788 formas, 11576 comparaciones enteras en total. Son operaciones sobre las nueve fórmulas, sin enumerar $r$ ni comprobar un certificado para cada par.

El verificador separado `controls137.py` evalúa las formas mediante diferencias de valores en las coordenadas unitarias. Usa $y=d+q-x-z$ y reconstruye el término intermedio para $K>0$ como
$$
         (K-1)(2\alpha+K\beta)=K^2Q(1)-(K-1)^2Q(0)-Q(K).
$$
También construye ejemplos directos y recupera sus excesos desde las anchuras. En once con $r=360$ da $H=256$, un periodo de 1867 capas y déficit dos. Con $r=390$ da $H=290$, periodo 2017 y déficit dos. Son controles auxiliares. La prueba para once está en Lean y las pruebas de las demás progresiones usan las comparaciones generales, con independencia de los ejemplos.

## 6. Reproducción y alcance

Desde `notes-128-132`, con Lean 4.37.1, Python 3.10 o posterior sin optimización y una consola POSIX con `xargs -P`, ejecutar con un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 130 nota-130
cd nota-130
sha256sum --quiet -c SHA256SUMS
sh reproduce137.sh
python3 controls137.py
~~~

Se incluyen 38 módulos, 20 nuevos en `E612.Marsh`. La compilación limpia y las 58 consultas de axiomas dan únicamente `propext`, `Classical.choice` y `Quot.sound`. Las comparaciones de once usan directamente las ecuaciones (3) en `Marsh.select` y `fees0` a `fees19`. Los lemas `part1` a `part19` y `arms` verifican todos los empalmes. El enunciado `Marsh.eleven` concluye `Large.Counter r 11` desde $r\ge360$ sin usar Python. Para las progresiones restantes, la aplicación de los parámetros a los lemas generales depende de aritmética racional externa y del argumento en papel. Véanse [CVI](../../notes-106-107/notes/106-reparto-local-y-diez-desde-130.md) y [LXXXI](../../notes-21-103/notes/081-multiplicadores-58.md).

Este resultado cierra el lado negativo desde 360 mediante fórmulas y cálculo común. La demostración puramente analítica de la clasificación completa sigue abierta.
