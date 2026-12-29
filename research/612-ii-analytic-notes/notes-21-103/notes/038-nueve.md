# Erdős 612(ii) · Nueve mediante transporte en siete direcciones exteriores

**Ivaj · Nota XXXVIII.** Investigación, cálculo, programación y exposición con asistencia de IA. Se empleó optimización numérica para el descubrimiento de las fórmulas. El argumento utiliza exclusivamente fórmulas explícitas y aritmética exacta de sus coeficientes. Las operaciones finitas y el alcance de Lean se detallan en la sección 9.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 38`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 38 --export nota-38` y entre en `nota-38`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $r\ge100000$, $d=27r-9$ y $n>0$. Consideremos dos sucesiones de enteros positivos $a_i,u_i$ de periodo común $n$, con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad
 k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Aquí $[v]_+=\max(0,v)$. Entonces
$$
 \boxed{\sum_{i=0}^{n-1}a_i\ge9rn.}
$$
La palabra constante $a_i=9r$ da igualdad. La cadena de equivalencias previa de Ivaj, citada en XXX (`Scalar.width_iff`, `list_iff` y `Word.refute`), lleva este resultado a la cota eventual de diámetro $|V|/(9r)+O_r(1)$ en grafos finitos simples conexos sin $K_{2r+1}$ de grado mínimo $27r-9$. Aquí se comienza en las condiciones escalares, usando el criterio de extracción de XXI. En particular la conclusión abarca las mezclas arbitrarias entre los pasos deficitarios, neutros y positivos.

**Alcance.** Se da una construcción común para todos estos rangos. El precio interior se genera mediante una recurrencia unidimensional por bandas. El puente de la sección 5 absorbe la pérdida de precisión de esta recurrencia cerca del borde. El argumento no usa la clasificación v30, certificados por rango, la triangulación de V ni listas precalculadas de precios. Necesita cálculos racionales finitos para varias comparaciones entre funciones lineales por tramos. Por ello es una prueba uniforme con esa parte aritmética asistida, que no satisface todavía la exigencia más fuerte de una demostración corta puramente analítica de la clasificación entera. El umbral de esta nota es suficiente. El argumento híbrido de V ya llegaba a un rango inferior con un método distinto.

## 2. Cadenas, unidades y transporte

Una ventana $L,x,y,z,R$ tiene excesos $p,q,w$ en $x,y,z$. Se pasa del corte $(x,L)$ al corte $(R,z)$. Con
$$
 m=p+q+w-27,\qquad \alpha=q-w,\qquad \beta=q-p,
$$
las igualdades y las condiciones de pareja son
$$
 R=x-\alpha,\quad z=L+\beta,\quad x+y+z=d+q,
 \qquad qx\le p(2rq-y),\qquad qz\le w(2rq-y).
$$
En efecto, para dos vecinos $i,j$, orientemos el par con $u_i\le u_j$. Si $a_j/u_j\le2r-k_i$, la suma de cocientes es a lo sumo $2r$. Si $a_j/u_j>2r-k_i$, el contacto en $i$ implica
$a_j/u_j-(2r-k_i)\le(k_i-a_i/u_i)u_i/u_j\le k_i-a_i/u_i$.

Un corte $(x,L)$ está marcado si
$$
 M(x,L)=\min(28r-18-2x-2L,\ 27r-9-2x-L,\ 27r-9-x-2L)>0 .
$$
Ponemos
$$
 \begin{aligned}
 D_x&=x-L,\qquad e=4(3r-1),\\
 H(x,L)&=\max(r[M(x,L)-30]_+,11r-12L)-4D_x .
 \end{aligned}
$$
Basta obtener una función antisimétrica $P$ tal que en los cortes marcados y pasos entre ellos
$$
 P(x,L)\le H(x,L),\qquad P(R,z)-P(x,L)\le em . \tag{1}
$$
Para fijar la normalización, en esta nota $H$ es el numerador de la reserva de XXXI. La extracción de XXI da en toda palabra deficitaria una cadena $X_0,\ldots,X_l$ con
$$
 H(X_0)+e\sum_i m_i+H(X_l^*)<0,\qquad (x,L)^*=(L,x).
$$
Esto contradice (1) por telescopado. El uso de la extracción completa desde los contactos y el pago conjunto de ambos flancos están en `Nine.lower` y `Nine.amortize`.

Tomemos $N=r+9$. En el segmento de la ventana usamos las coordenadas
$$
 A=(x-\lambda\alpha)/N,\qquad B=(L+\lambda\beta)/N,\qquad 0\le\lambda\le1.
$$
Por simetría y recorrido inverso bastará el sector
$$
 \mathcal D=\{(A,B):0\le B\le A,\ A+B\le14,\ 2A+B\le27\}.
$$
Para la ventana las coordenadas son positivas y las dos últimas desigualdades estrictas. Buscamos un precio normalizado $Z\ge0$ en $\mathcal D$, nulo en la diagonal. Si un tramo afín de $Z$ tiene gradiente $(-c,-s)$, pedimos
$$
 c\alpha-s\beta\le m. \tag{2}
$$
Es exactamente la derivada de $NZ(A,B)$ respecto a $\lambda$.

## 3. Geometría y reducción de los cargos

De XXXI (`Mid.enough` y `Mid.below`) se tienen $q\ge7$, $q\ge14$ para $m\le0$, $q\ge12$ para $m=1$, y para $q=7,8,9,10$ las cotas inferiores respectivas de $p+w$ son $99,38,26,21$. La identidad de transporte da
$$
 N\{qA-p(A+B+2q-27)\}\le
 p(9-p-9(2q-27))-\lambda(q-p)(q+p-w).
$$
La segunda desigualdad se obtiene intercambiando $p,w$, $A,B$ y reemplazando $\lambda$ por $1-\lambda$. Definimos
$$
 E=2q-27,\qquad \epsilon(p,q,w)=
 \frac{[p(9-p-9E)+[(p-q)(q+p-w)]_+]_+}{100000}.
$$
Por tanto el paso solo actúa en
$$
 qA<p(A+B+E)+\epsilon(p,q,w),\qquad
 qB<w(A+B+E)+\epsilon(w,q,p). \tag{3}
$$
Cuando el numerador del error es positivo, $N>100000$ da la desigualdad estricta. Cuando es cero y el lado derecho de la estimación del transporte se anula en un extremo, basta usar el interior del segmento. Si se anula idénticamente se empleará la versión débil, en las situaciones que se precisan a continuación.

* Con $m\le0$, los dos errores son cero y hay estricta desigualdad hasta en los extremos, pues $E\ge1$, $q>p+w$ y $9-p-9E<0$.
* Solo se usará (3) para $m>0$ si $7\le q\le13$. En ese caso la identidad se anularía en todo el segmento únicamente si $p=9-9E$ y $(p-q)(q+p-w)=0$. En los tipos de suma hasta 64 que necesitan (3) no aparece esa igualdad. En efecto, para $q\le12$ la primera condición da $p\ge36$ y la segunda exigiría $w=q+p$ o $p=q$. Para $q=13$ se tendría $p=18,\ w=31$ y suma 62. Este último tipo y su reflejo tienen $m=35$. Con las cotas de la sección 4, el coste de la pendiente es a lo sumo $18/2+18\cdot7/10<35$, sin usar (3).
* Para $(p,q,w)=(14,13,1)$ se cumple además $B<1$. De $z=L-1$, $13z\le x+z-r-4$ y $x+L+9<14r$ se deduce $13L<13r-1$.

Para $m\le0$, eliminando una coordenada en (3) se obtiene
$$
 A<\frac{p(E+B)}{q-p},\qquad (q-p-w)A<pE,\qquad
 (q-p-w)(A+B)<(p+w)E . \tag{4}
$$
También $(q-p-w)B<wE$. En particular $A+B<13$ y para $m<0$ se tiene $3(A+B)<25$. Basta sustituir $p+w\le27-q$ o $26-q$ respectivamente y usar $(q-16)(6q-91)\ge0$ cuando sea necesario. Si $m<0$ y $A\ge6$ entonces $A<15/2$ y solo quedan las siete posibilidades
$$
 \boxed{(10,15,1),\ (9,15,2),\ (9,16,1),\ (8,16,2),\
          (8,17,1),\ (7,17,2),\ (7,18,1).} \tag{5}
$$
Todas tienen $m=-1$. Basta usar $6(q-p-w)<pE$ con $p+w\le26-q$. Primero se obtiene $2q^2-65q+519<0$, luego $q=15,16,17,18$. Sustituyendo estos cuatro valores se obtiene (5). Estas eliminaciones están en `Nine.seven` y `Nine.sumBound`.

## 4. Un criterio finito que controla excesos arbitrarios

Los precios que siguen se verifican con las siguientes cotas sobre el gradiente $(-c,-s)$,
$$
 -1/2\le c\le2/15,\qquad 0\le s\le7/10,\qquad c\le2s,\qquad 13c-s\le1. \tag{6}
$$
Para $m\ge1$ solo hace falta comprobar (2) en las posiciones (3) de los tipos
$$
 7\le q\le13,\quad 1\le m\le37,\quad
 m\ge m_q,\qquad (m_7,\dots,m_{13})=(79,19,8,4,2,1,1).
 \tag{7}
$$
En efecto, si $c+s\ge0$, a $m,q$ fijos la pendiente es a lo sumo $(q-1)c+(26+m-2q)s$ al poner $w=1$. Para $q\ge14$, restando $m$, es máxima en $q=14,m=1$, y se aplica (6). Para $q\le13,m\ge38$ se usa $12(2/15)+(12+m)7/10\le m$. Si $c+s<0$, ponemos $p=1$ y obtenemos $(2q-26-m)c-(q-1)s$. Es a lo sumo $m$ para $q\ge14$ y también para $q\ge7,m\ge38$. Estos argumentos están en `Nine.allHigh` y `Nine.allFar`.

En las extensiones de pendiente $c=-1/4$ y $0\le s\le1/2$ se cumple (2) automáticamente para todo $m\ge1$. En las dos estimaciones anteriores se usan, respectivamente, $2m+5q\ge53$ y $3m+2q\ge26$, que resultan de las cotas de $m_q$. Para $m=0$ basta la positividad de $\alpha,\beta$. Véase `Nine.cheapWing`.

## 5. El puente para $6\le A\le15/2$

Definimos tres funciones de la posición
$$
 J=\tfrac8{11}[A-\tfrac92-\tfrac32B]_+,\qquad
 K=[A+5-15B]_+,\qquad T=[A+3-14B]_+.
$$
Para cada terna de parámetros $(c,s,y_0)$ definimos
$$
 h=\tfrac8{11}(s+3c/2),\quad
 s_2=\tfrac18(1+19h/4),\quad c_2=(7s_2-1)/15,\quad
 s_3=(14c_2+s_2+1)/6,\quad c_3=(5s_3-1)/14,
$$
$$
 F_{c,s,y_0}=y_0-c(A-6-J)-s(B-3/2+J/4)
      +(h/4-c_2)K+(c_2-c_3)T .
$$
Usamos los tres juegos de parámetros
$$
 \begin{array}{ccc}
 c&s&y_0\\
 (6s-1)/13&203/880&731/1000-6c-3s/2\\
 -12/1000&141/1000&237/1000\\
 -20/1000&90/1000&217/1000 .
 \end{array}
$$
Todos los decimales que siguen son racionales exactos. Sea
$$
 F=\max\{1/20,\;0.9617-(2A+13B)/37,\; F_1,F_2,F_3\}. \tag{8}
$$
Los subíndices señalan los tres juegos anteriores. El plano de denominador 37 tiene igualdad en (2) para $(12,14,1),(14,13,1),(10,15,1)$, que poseen tres saldos distintos. Por eso una misma función puede pagar mezclas muy largas con esos tres pasos.

La razón para las otras fórmulas se ve en el orden de las fronteras. Cuando $J>0$, el primer movimiento lleva a $A=4.5+1.5B$ a velocidad $(-4,1)$, la del paso neutro $(11,14,2)$ dividida por tres. Al activarse $J$, los coeficientes pasan a $(h/4,h)$. El primer juego de parámetros da $h=1/5$ y paga con igualdad tanto el neutro como la pérdida $(8,17,1)$. Al cruzar $A=15B-5$ se debe admitir la pérdida $(9,16,1)$. La continuidad tangencial y el pago exacto exigen $15c_2+s_2=19h/4$ y $15c_2-7s_2=-1$. Se procede igual al cruzar $A=14B-3$ con $(10,15,1)$. Las fórmulas de $s_2,c_2,s_3,c_3$ salen de estas cuatro igualdades. En la zona de $A\ge6$ se activan en ese orden al bajar $B$. La validación completa incluye los otros pasos de (5), los neutros y (7).

## 6. Límite exterior de la reserva

La función $U$ se obtiene mediante proyecciones por direcciones neutras y una corrección en la dirección de los pasos positivos. Partiendo de $(A,B)$, se pone
$$
 b=\min(B,1),\qquad
 u=A+4(B-b)-\tfrac54[B-2]_+-\tfrac34[B-3]_+-\tfrac12[B-4]_+ ,
$$
$$
 x=u-3\min(1,[B-1]_+,[(u-8)/7]_+),\qquad
 b'=\min(b,(x+4b+1)/17),\qquad x'=x+4(b-b').
$$
El término que contiene $u-8$ es importante para las ternas $(14,12,2)$ y $(16,11,2)$ cerca de $B=1$. Sin él, la proyección demasiado inclinada puede cobrar una cantidad superior al saldo.

A partir de $(x',b')$, aplicamos en este orden los tres operadores
$$
 \mathcal P_{\rho,f,g}(x,b)=(I-\rho v,v),\qquad
 I=x+\rho b,\qquad v=\min(b,[(I-f)/(\rho+g)]_+),
$$
$$
 (\rho,f,g)=(13/2,6,6),\ (7/2,33/4,11/4),\ (5/2,25/3,5/3).
$$
Las tres rectas de parada $x=f+gb$ provienen del límite en (4) para las ternas neutras con $w=1$, $q=14,15,16$. En el punto final $(Y,b_0)$, ponemos $H_0=Y+13b_0$ y
$$
 a=\frac{2/31-0.0416}{2.52},\qquad b_*=\frac{(2/37)/0.76-0.0416}{2.52},\qquad
 c_*=\frac2{19}-0.08 ,
$$
$$
 \begin{aligned}
 W(H_0)={}&a[13.49-H_0]_++(b_*-a)[12.14-H_0]_+\\
     &+(c_*-b_*)[10.6946-H_0]_+-c_*[9.5-H_0]_+,\\
 U(A,B)={}&(27-2Y-b_0)/25+W(H_0).
 \end{aligned} \tag{9}
$$
Antes de la corrección, la pendiente de $(27-2A-B)/25$ es $(27+m-3w)/25\le m$ para $m>0$. Con $m=w=1$ hay igualdad. El movimiento $(-13,1)$ de $(13,14,1)$ deja invariante $A+13B$. Así se explica la variable de la corrección. Su última truncación permite pagar la transición con la proyección de razón $5/2$.

Sea $\Delta=\min(28-2A-2B,27-2A-B)$. Tenemos $19U\le\Delta$. En efecto, en todos los movimientos se aumenta la primera coordenada al menos tanto como se disminuye la segunda. Para el primer recorte, la parte que recorre $1\le B\le2$ consume como mínimo una unidad de la primera coordenada por unidad de la segunda. En consecuencia $27-2Y-b_0\le\Delta$ porque $b_0\le1$. Y $W(H_0)\le c_*[13.5-H_0]_+$. Si $H_0<13.5$ se usa $13.5-H_0\le(27-2Y-b_0)/2$ junto con $1/25+c_*/2=1/19$. En el resto de la región basta $W=0$ y $\Delta\ge0$.

### Aritmética del puente y del límite

Las siguientes son las comparaciones de las fórmulas (8) y (9).

* $U$ cumple (6) y (2) para $m\ge0$. Se anula o es negativa en la diagonal para $A=B\ge6$.
* $F$ cumple (6), $0\le s\le1/2$ y (2) en su sector para todos los pasos.
* En la zona de pérdida de (5), $6\le A\le15/2$, se tiene
$$
 U-F\ \ge\ \frac{67183}{190960000}>\frac1{4000}. \tag{10}
$$
La cota indicada corresponde a la clausura de la región para $(10,15,1)$ en $(A,B)=(80/11,7/11)$.

Damos el procedimiento exacto para estas operaciones sobre rectas. Se corta el cuadrilátero de vértices $(0,0),(27/2,0),(13,1),(7,7)$ con cada mínimo y máximo siguiendo el orden de las fórmulas. Al cortar un lado $u,v$ con la recta de una función afín $L$ de signos opuestos en sus extremos, se inserta el vértice $(L(u)v-L(v)u)/(L(u)-L(v))$. Se obtienen 68 polígonos para $U$ y 14 para $F$, sin contar áreas nulas. Para cada uno, si falla una pendiente, se intersecta con los dos semiplanos de (3), y también con $B\le1$ cuando corresponde. Se usan los pasos (7), los neutros $14\le q\le25$, y para $F$ también las pérdidas $p+q+w<27,\ q\ge14$. Las 669 intersecciones necesarias para $U$ y 245 para $F$ tienen área cero o son vacías. La estricta desigualdad en (3) en el interior del paso justifica descartar las áreas nulas. Para (10) se intersectan ambos polígonos y los semiplanos de pérdida, tomando el mínimo en los vértices. Los puntos de las fronteras se tratan por continuidad desde la zona estricta. El control `controls43.py` usa `roof`, `bridge`, `inspect` y `gaps` y comprueba además las áreas totales.

## 7. Construcción interior unidimensional

Fijamos $D=25/6$. Se van cubriendo los intervalos $[a,C]$ de la coordenada $A$ con extremos consecutivos de
$$
 0,\quad 3,\quad 3+1/4,\quad3+2/4,\quad\ldots,\quad 6 .
$$
En cada banda se transmite una sola función $G_a(B)$ de la banda precedente, el precio interior en $A=a$. Inicialmente $G_0=0$. Se usan las mismas pendientes en todas las bandas, ordenadas de menor a mayor,
$$
 \mathcal C=\left\{\frac j{200}:
 j=-100,-52,-34,-26,-20,-17,-15,-13,-11,-9,-7,-5,-3,-1,0,1,\ldots,15\right\}
 \cup\{1/13\}.
$$
Para construir $L_c=h_c(B)-cA$, definimos
$$
 g_c(B)=
 \begin{cases}
 G_a(B)+ca,& B\le a,\\
 cB,&B>a.
 \end{cases}
$$
La primera pendiente $c=-1/2$ usa $h_c=g_c$. Las demás empiezan en $h_c(D)=g_c(D)$ y se construyen al disminuir $B$. Llamamos $s$ al crecimiento de $h_c$ por unidad de descenso de $B$. Pedimos $s\ge\max(0,c)$ y $h_c\ge g_c$.

Para el control de $m\le0$ solo necesitamos los tipos
$$
 14\le q\le25,\quad 1\le w\le p,\qquad p+q+w\le27.
$$
Si $w>p$ la pareja $(p,p)$ es válida en (3) porque $A\ge B$, y basta pagarla por $c\ge-1$. En efecto, al pasar de $w=p$ a $w>p$, el margen de (2) aumenta $(1+c)(w-p)$. Para cada tipo de la lista de condiciones anterior, sea $k=-m$ y
$$
 v=\frac{pE}{q-p},\quad f=\frac p{q-p},\quad
 X=\min(C,v+fB),\quad T=\frac{k+c(q-w)}{q-p}.
$$
Su obstáculo se aplica solo en el intervalo dado por
$$
 0\le B\le\min\left(D,C,\frac{wE}{q-p-w},\frac{w(C+E)}{q-w}\right),\qquad
 v+fB\ge a,\quad v+fB\ge B .
$$
Estas condiciones son necesarias por (3) y (4). Salvo en los extremos de la banda tenemos $A<X$. Así, si $L_c$ es mínimo entre los perfiles y el tipo está presente,
$$
 h_c(B)\le h_j(B)+(c-j)A<h_j(B)+(c-j)X\quad(j<c).
$$
Por lo tanto, basta imponer $s\ge T$ allí donde
$$
 h_c(B)<O(B):=\min_{j<c}\{h_j(B)+(c-j)X\}. \tag{11}
$$
El argumento local está en `Nine.redReach`, `Nine.supportGap` y `Nine.followed`. Para la primera pendiente y $B>a$ la tasa $s=1/2$ basta ya que $p+4q+w\ge54$. Si $B<a$ entonces $a\ge3$ y, por (3) con $A\ge3$, $B\le A$, se tiene $2(27-p-q-w)\le q-w$. Para comprobarlo, si $2p\le q$ se usa $3(q-2p)<p(2q-27)$ y basta distinguir $q=14,15,16,17$ y $q\ge18$. Con $2p>q$ es inmediato. Por ello basta $s\ge0$ cuando se copia $G_a$, según `Nine.starter` y `Nine.reset`.

### Recurrencia para los coeficientes

Añadimos a los obstáculos el suelo $g_c$ con requerimiento 100, superior a toda pendiente necesaria. Las rectas se subdividen por cambios de tramo del suelo, de $X$ y de las envolventes anteriores comparadas en $X$, y por los extremos de los intervalos de aplicación. Sobre cada intervalo así obtenido, cada obstáculo activo tiene forma $O(B)=u-tB$ con requerimiento $T$. Si se llega a $B=b$ con altura $h$, se usa
$$
 s=\max\left(\{0,c\}\cup\{T:O(b)>h\}\cup\{\min(t,T):O(b)=h\}\right). \tag{12}
$$
Se avanza con esa pendiente hasta el extremo del intervalo o el primer encuentro posterior con una de las rectas de requerimiento $T\ge s$. Para $s\ne t$, el valor de $B$ del encuentro es $(h+bs-u)/(s-t)$. Una recta de requerimiento menor que la pendiente actual no puede exigir un cambio hasta que la velocidad se haya modificado.

En un empate con $t\le s$ la recta permanece por debajo o coincide, y si $t>s$ la propia regla implica $s\ge T$. En ambos casos queda justificado el avance. Para los obstáculos de velocidad superior a la elegida, la construcción verifica además la desigualdad en los dos extremos del segmento recorrido. Este test incluye el suelo. Se conserva la continuidad.

El cálculo racional (12) termina y da en cada caso
$$
 \max(0,c)\le s\le1/2.
$$
En los 13 intervalos se obtienen en total 25360 tramos antes de tomar el mínimo entre las funciones de una banda. El número corresponde a la evaluación de fórmulas, sin introducir parámetros por tramo. En `controls43.py` estas operaciones son `rad`, `profile` y `build`. Para las pendientes de los planos interiores, (6) es inmediata. En (7) se usa el polígono $-1/2\le c\le1/13$, $\max(c,0)\le s\le1/2$ y $A\le6$. Basta considerar los cinco vértices de las pendientes y efectuar los mismos cortes que en la sección 6. Se obtienen 37 intersecciones de área cero o vacías.

### Empalme y comparación

El precio interior en la banda es $R(A,B)=[\min_c L_c(A,B)]_+$ para $B\le D$, y cero para $B>D$. Definimos $G_C(B)=R(C,B)$. En $A=a$, el primer plano da el valor $G_a$ y todos los demás lo mayoran por el suelo, lo que evita toda discontinuidad. Si $B=A\le D$, el primer plano se anula. En $B=D\le A$ las pendientes positivas dan $L_c\le0$. Por tanto la extensión es continua. Para $m<0$ no interviene el truncamiento a cero. Con $c\le0$ se usa el suelo y con $c>0$ se usa
$$
 h_c(B)\ge cD+c(D-B)=c(25/3-B)>cA
$$
por (4). Los planos con $c\le0$ son no negativos según $A\ge\max(a,B)$ y $G_a\ge0$.

En el extremo derecho se tiene $R(A,B)\le G_C(B)+(C-A)/13$, usando un plano que dé el mínimo en $C$. Las comparaciones racionales finales son
$$
 \begin{aligned}
 U(A,B)&>G_C(B)+(C-A)/13+1/100
     &&(a\le A\le C,\ B\le D,\ (A,B)\in\mathcal D),\\
 F(6,B)&\ge G_6(B)+1/1000 &&(0\le B\le6).
 \end{aligned} \tag{13}
$$
Se intersecta cada polígono de $U$ con la banda y cada tramo de $G_C$ y se compara en los vértices, siguiendo la regla de la sección 6. El menor margen de la primera comparación antes de restar $1/100$, multiplicado por $10^6$ y redondeado hacia abajo, es 10947. Para la segunda comparación se intersectan los dos conjuntos de intervalos sobre $A=6$, y se obtiene 1779 antes de restar $1/1000$. Véase `hulltest`.

## 8. Precio completo

Para $A\ge B$, definimos $Q$ mediante
$$
 Q=\begin{cases}
 R(A,B),& A\le6,\\
 \min\{G_6(B)+(A-6)/4,\ F(A,B)\},&6\le A\le15/2,\\
 Q(15/2,B)+(A-15/2)/4,&A\ge15/2 .
 \end{cases}
$$
En la última fórmula el valor $Q(15/2,B)$ es el de la segunda línea. Está definido porque en esa región $B\le14-A\le6.5$. Para $B>6$ se prolonga $G_6$ por cero. Ahora ponemos
$$
 Z(A,B)=\big[\min\{Q(A,B),\,U(A,B)-1/4000\}\big]_+.
$$
La primera comparación en (13) impide una activación indebida del límite exterior en una pérdida interior. La segunda garantiza la continuidad en $A=6$. En las pérdidas del puente, (10) impide la activación del límite exterior. El plano con término $(A-6)/4$ paga las siete pérdidas directamente por $\alpha\ge12,\ \beta>0$. Más allá de $A=15/2$ ya no hay pérdidas. Los tramos de crecimiento $1/4$ en $A$ pagan todo $m\ge0$ por la sección 4. El término $1/20$ del máximo (8) y los demás tramos del puente se han controlado en su propia zona de actividad. Las fórmulas son continuas y $Z$ es cero en la diagonal, usando la observación sobre $U$ si $A\ge6$.

En coordenadas de anchura, con $\xi=NA,\ \eta=NB$, sea
$$
 \begin{aligned}
 D'&=\xi-\eta,\qquad M=M(\xi,\eta),\\
 W_0&=\min(D',r[M-30]_+/12),\\
 P(\xi,\eta)&=4\{W_0+(3r-1)NZ(A,B)-D'\}.
 \end{aligned} \tag{14}
$$
Prolongamos por antisimetría. Si $Z>0$, por el límite exterior y $N\Delta\le M+270$ se tiene
$$
 0<NZ\le(M+270)/19-N/4000.
$$
En particular $M>205$, de donde $W_0=D'$ por $D'\le14r$. Además
$$
 4(D'+(3r-1)NZ)
 \le r(56+12(M+270)/19-12N/4000)\le r(M-30) .
$$
Si $Z=0$ basta la cota propia de $W_0$. La expresión $W_0+(3r-1)NZ$ es no negativa y la parte $r[M-30]_+$ es simétrica, lo que verifica la reserva en ambas orientaciones. Véase `Nine.safe` y `Nine.bank`.

Queda la transferencia. Si $m\le0$, de $A+B<13$ se obtiene $M\ge N-270$ y nuevamente $W_0=D'$. Siempre que $W_0=D'$, la pendiente de (14) está acotada por $em$ mediante (2). Si $W_0<D'$ en un intervalo, allí $Z=0$ y $m\ge1$. La derivada de $W_0$ es una de las tres cantidades
$$
 0,\quad r\,2(p-w)/12,\quad r(q+p-2w)/12 .
$$
En efecto, en el sector ordenado $M$ es el mínimo de las dos funciones correspondientes a los sumandos segundo y tercero de esa lista. Como $2(p-w)\le28m$ y $q+p-2w\le25m$ para $m\ge1$, las tres tasas cumplen $4(W_0'-(p+w-2q))\le em$. Este cálculo es `Nine.border`.

Se subdivide el segmento en los tramos afines de las fórmulas, cortando también por la diagonal. Todas las funciones usan un número finito de rectas. En una frontera seguida durante un intervalo cualquiera de las expresiones coincidentes tiene la misma pendiente tangencial. En un intervalo sobre la diagonal se tiene $p+w=2q$, imposible con $m\le0$ por $q\ge14$. Por tanto la tasa cero sirve también en ese caso. En el otro sector se intercambian $p,w$ y se invierte el sentido, con el cambio de signo del precio. La suma de las cotas de los incrementos, multiplicando las tasas por las longitudes de los subintervalos de $\lambda$, da (1). El criterio de la sección 2 concluye la prueba.

## 9. Auditoría y límites

El razonamiento se divide en tres partes.

1. Las identidades, la reducción a siete pérdidas exteriores, los intervalos de aplicación, la reserva, los cargos arbitrariamente grandes, el empalme de cotas de pendiente en ambas orientaciones y el paso de la desigualdad local a la palabra entera tienen lemas verificados en Lean. `Nine.lower` exige `computed` y `divided` para el precio aplicado en los cortes. `Nine.interval` agrega pendientes y `Nine.chainSum` permite cadenas de cualquier longitud.
2. La identificación de la función explícita (14) con esas hipótesis, el razonamiento de envolventes en el interior y la subdivisión del segmento se dan en papel. Los controles de coeficientes se reproducen con fracciones en `controls43.py`. No se atribuye a Lean una prueba incondicional de la fórmula. El cálculo anexo no carga datos de precios ni un catálogo de palabras de la clasificación. Se advierte expresamente el tamaño de la aritmética de esta construcción.
3. La equivalencia entre grafos y palabras se cita por separado. Combinando con XXX, XXXV, XXXVI y XXXVII se obtiene, en el nivel de estas demostraciones con aritmética racional auxiliar, la clasificación $t\le9$ para todo $r\ge100000$. La prueba de esta nota no cubre $16\le r<100000$. El rango pequeño y las excepciones no se deducen por monotonía.

El paquete incluye siete módulos nuevos, 104 dependencias, 33 consultas de axiomas, el programa racional y sus resultados. Con Lean 4.37.1 y Python 3 en la ruta, ejecutar en la carpeta extraída

```sh
sha256sum -c SHA256SUMS
sh reproduce43.sh
```

Para repetir solo las operaciones racionales basta `python3 controls43.py` con las aserciones activas. Los valores redondeados de `examples43.txt` son de presentación. Las comparaciones usadas en la prueba se realizan con fracciones.
