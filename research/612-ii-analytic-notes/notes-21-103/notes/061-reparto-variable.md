# Erdős 612(ii) · Una reserva común para dos excursiones que compiten por la misma arista

**Ivaj · Nota LXI.** Investigación, experimentación, formalización y redacción con asistencia de IA. La exploración de caminos de coste pequeño se usó para descubrir un contraejemplo al criterio condicional de LX. La demostración de las nuevas desigualdades es simbólica y está verificada en Lean, incluido el empalme en el periodo.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 61`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 61 --export nota-61` y entre en `nota-61`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué cambia

Sea $r\ge16$ entero, $d=27r-9$. En una palabra de enteros positivos $a_i,u_i$ de periodo $n>0$, sean
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad a_i/u_i+a_{i+1}/u_{i+1}\le2r .
$$
Los contactos originales exigen $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se cuentan las dos posiciones, aunque coincidan. Estos contactos implican la condición de pareja, como verifica `HalfCore.fromChecks`.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Marcamos el corte $X_i=(a_{i+1},a_i)=(A,B)$ si
$$
 A+B\le14r-9,\quad 2A+B\le d,\quad A+2B\le d.
$$
En las cinco anchuras $L,x,y,z,R$ a partir de $i$, con excesos $p,q,w$ en $x,y,z$, el paso va de $(x,L)$ a $(R,z)$. Definimos
$$
 m=p+q+w-27,\quad c_i=rm+9-q,\quad
 C(i,k)=\sum_{j=0}^{k-1}c_{i+3j},\quad D_i=a_{i+1}-a_i.
$$
Las excursiones abiertas maximales tienen marcas en $i,i+3,\ldots,i+3k$ y carecen de ellas en $i-3,i+3k+3$.

**Resultado.** Se puede dar a cada extremo, en su orientación de entrada, la reserva
$$
 \boxed{P(B)=[r-3-B/2]_+.} \tag{1}
$$
También se puede conservar una parte de las reservas anteriores. Sea $S(A,B)$ el máximo de las seis cantidades de la sección 4 de LX si $2(A+B)<d$, y cero en otro caso. Es la función `Bridge.stock`. La fórmula que se comprueba en Lean es
$$
 \begin{aligned}
 H(A,B)&=[d-2A-B-23]_+,\\
 \mathcal R(A,B)&=\min\{P(B)+(r-1)H(A,B)/2,\ \max(P(B),S(A,B))\}.
 \end{aligned}\tag{2}
$$
Las definiciones completas de $S$ figuran en el apéndice. En particular $\mathcal R\ge P$.

Para deducir $\sum_i a_i\ge9rn$ basta demostrar que en cada excursión abierta maximal con $C(i,k)<0$ se tiene
$$
 \boxed{\mathcal R(X_i)+C(i,k)+\mathcal R(X_{i+3k}^*)\ge0,}
 \qquad (A,B)^*=(B,A). \tag{3}
$$
Como se demostró en LX, basta considerar $k<n$ con
$$
 0<31(3r-1)k<(15r+4)(D_i-D_{i+3k})\le(15r+4)(27r-12).
$$
En los recorridos cerrados de $n$ pasos con marcas cada tres índices se cumple $27 C(i,n)\ge31(3r-1)n$. Esas órbitas están cubiertas sin hipótesis adicional.

El criterio nuevo permite a las dos excursiones que tocan una misma arista reclamar fracciones distintas. La prueba solo exige un saldo para el tramo maximal. **La desigualdad (3) sigue pendiente en general.** La versión anterior de (3) es falsa por el ejemplo de la sección 7. Las implicaciones condicionales demostradas en LX siguen siendo válidas.

## 2. Carga de una entrada aislada

Escribamos $e=1/r$, $D=d/r$, $\rho=2(1+e)e$, $X=x/r$, $Y=y/r$, $Z=z/r$, $g_x=1-X/p$. Se usan
$$
 T(x,p;y)=p g_x^2+(2(X+Y)-D)g_x,\qquad U(x,p)=2(1+e)(p-X).
$$
La arista entre $x$ e $y$ tiene energía $E(x,y)=T(x,p;y)+T(y,q;x)$. La suma de dos términos $T$ de una misma anchura con ambos vecinos vale $U$. La suma de las $U$ del periodo vale $2(1+e)(3-e)(\sum_i a_i-9rn)$.

Supongamos marcado $(R,z)$ y sin marca $(x,L)$. Los contactos, las igualdades de las ventanas y las marcas dan
$$
 \begin{gathered}
 x+y+z=d+q,\qquad L+q=z+p,\qquad R+q=x+w,\\
 qX\le p(2q-Y),\qquad qZ\le w(2q-Y),\\
 13+we\le Y,\qquad D/2+we-Z/2\le Y\le D/2+pe .
 \end{gathered}\tag{4}
$$
La última cota usa que toda pareja positiva con $2(x+L)<d$ está marcada. El lado izquierdo de la segunda cota para $Y$ proviene de $2R+z\le d$. Por las cotas de LX, $q\ge7$, y si $m\le0$ entonces $q\ge14$. En ese caso $Y\le D/2+12e<14$, mientras que al sumar las dos parejas se obtiene $0\ge (2q-27)(qr-y)+q(q-9)>0$. Así $m\ge1$. Si $m=1$ entonces $q\ge12$ por las mismas cotas. En $q=12$, $w=1$ obliga $Z\le1$.

Con una fracción $\alpha$ de la arista se dispone de
$$
 J_\alpha=\alpha E(x,y)+T(y,q;z)+U(z,w).
$$
Aquí $E(x,y)\ge0$ porque $2(x+y)\ge d$. Por LX, $\rho S(R,z)\le J_{1/2}$. Para la arista completa,
$$
 J_1=\rho c_i-T(x,p;L). \tag{5}
$$
Probaremos $\rho P(z)\le J_1$. Basta considerar $z\le2r$, ya que en el resto $P(z)=0$ y $J_1\ge0$. La identidad
$$
 p T(x,p;L)=(p(1+e)-V)^2-(Y-27/2-(p-9/2)e)^2,\qquad
 V=27/2+(q-9/2)e-Z
$$
resulta de (4). Descartar el cuadrado restado y desarrollar (5) reduce la tesis a
$$
 \boxed{
 V^2\le p(1+e)(p(1-e)+2(q+w)-29+15e-Z).} \tag{6}
$$

## 3. Prueba de (6) cuando $m\ge2$ o $w\ge2$

Sea
$$
 b=(m-2)(1-e)+(w-1)(1+e).
$$
Se cumple $b\ge0$, y $b\ge2e$ si $w\ge2$. Además $V\ge23/2$ y (4) implica
$$
 qV\le p(2q-13-e+qe).
$$
En efecto $V\le X+pe$ y $Y\ge13+e$. Multiplicando por $V$ y separando la parte $q(1+e)V$ del lado derecho después de extraer el factor $p$, basta demostrar
$$
 (q-13-e)V\le q(1+e)(q-25/2-17e/2+b).
$$
La diferencia derecha menos izquierda vale
$$
 (q-13)^2+13/2+(q-13)Z-(7q+117)e/2-17q e^2/2+eV+q(1+e)b .
$$
Como $e\le1/16$, basta
$$
 (q-13)^2+13/2+(q-13)Z-(129q/32+47)e+qb\ge0. \tag{7}
$$
Para $q\ge13$ se usa $(q-13)^2\ge q-13$ por integridad y $Z\ge0$. Para $q\le11$ se aplica $(q-13)(q-11)\ge0$ y $Z\le2$. Si $q=12$ basta $Z\le1$, o bien $b\ge2e$ junto con $Z\le2$. Las dos posibilidades cubren $q=12$ por (4). Véanse `Beam.floorQ`, `Beam.trim` y `Beam.typical`.

## 4. La familia $m=1,\ w=1$

Aquí $p=27-q$ y $q\ge12$. Si $q\ge17$, al sumar las parejas y usar $Y\le D/2+pe$ se deduce
$$
 2(q-14)^2-14+(3q^2-82q+630)e\le0 ,
$$
lo cual es imposible. En los cinco valores restantes la primera pareja da
$$
 Z\ge D+qe-2p+(p/q-1)Y .
$$
Con el límite inferior $D/2+e-Z/2$ para $Y$ si $p\ge q$, y el superior $D/2+pe$ en otro caso, se deducen las cinco cotas
$$
 \begin{array}{c|ccccc}
 q&12&13&14&15&16\\ \hline
 Z\ge &(3+17e)/9&(1+97e)/27&(1+123e)/28&(3+45e)/10&(25+159e)/32 .
 \end{array}
$$
La diferencia entre derecha e izquierda en (6) es creciente en $Z\le2$, por $2V\ge23>p(1+e)$. Sustituyendo cada cota queda una cuadrática cóncava en $e$, positiva en $0$ y $1/16$. La comparación se hace sobre intervalos completos en `Beam.corner`. La cuenta del precio, incluido el cuadrado de la sección 2, concluye en `Beam.solo` y `Beam.guarantee`. No se enumera ningún rango.

## 5. Dos extremos frente a frente

El único conflicto por una fracción de arista ocurre entre dos marcas a distancia cuatro. Escribamos $C,L,x,y,z,R$ para las seis anchuras, con excesos $v,p,q,w$ en las cuatro interiores. Las marcas son $(L,C)$ y $(R,z)$. En las orientaciones de entrada los extremos reclaman por $(C,L)$ y $(R,z)$ la misma arista $E(x,y)$. Se cumple $x\ge13r+v$, $y\ge13r+w$. La pareja central da
$$
 2pq>13(p+q),\qquad p+q\ge27 .
$$
La segunda desigualdad sigue de $(p+q)^2\ge4pq$. Si $p+q=27$, necesariamente $11\le p,q\le16$.

Sea $M=v+p+q+w-27\ge2$. Contando la arista compartida una sola vez queda una energía total $U(L,v)+U(x,p)+U(y,q)+U(z,w)=\rho F$ con
$$
 F=rM+9-q-L,\qquad 2F=(2r-1)M-9+v+w-L-z .
$$
Para $M=2$ se tiene $v=w=1$, $L,z\le r+5\le2r-6$. Directamente $F\ge P(L)+P(z)$. Si $M\ge3$,
$$
 2F\ge 4(r-3)-L-z+(r-1)(M-2)+6(M-2).
$$
La suma de las correcciones $[L-2(r-3)]_++[z-2(r-3)]_+$ no supera $6(M-2)$. Para comprobarlo se usa $L\le r-9+p-v-w$, $z\le r-9+q-v-w$, sustituyendo $p+q=M+27-v-w$ en la suma o acotando cada exceso por $p+q-1$ por separado. Así para todo $M\ge2$,
$$
 F\ge P(L)+P(z)+(r-1)(M-2)/2.
$$

La holgura angular de los dos extremos satisface la identidad
$$
 (d-2C-L)+(d-2R-z)=p+q-2(v+w)\le M+21.
$$
Los sumandos son no negativos. Por tanto $H(C,L)+H(R,z)\le M-2$, lo que demuestra
$$
 \boxed{\mathcal R(C,L)+\mathcal R(R,z)\le F.}\tag{8}
$$
Esta es la razón del 23 en (2). Se usan `Beam.harmonic`, `Beam.leftOver` y `Beam.across`.

## 6. Reparto y cancelación en el ciclo

En cada entrada sea $J_0=T(y,q;z)+U(z,w)$ y $d_1=\rho\mathcal R(R,z)-J_0$. Se reclama la fracción
$$
 \alpha=\begin{cases}
 \min(1,[d_1/E]_+)&E>0,\\
 0&E=0.
 \end{cases}
$$
Se procede igual por reflexión para una salida. La sección 2 y la prueba de (6) dan $d_1\le E$ para cada reclamación por separado. En el conflicto de la sección 5, (8) equivale a $d_1+d_2\le E$. De ahí $[d_1]_++[d_2]_+\le E$. Esta precisión es necesaria incluso cuando una de las dos demandas sale negativa.

Las fracciones son periódicas y en los únicos conflictos posibles suman a lo sumo uno. La suma por aristas de LX y su precio construido por medias de las sumas futuras se aplican sin alterar ningún coste interior. El resultado condicional (3) está en `Beam.mean` para las parejas y `Beam.nine` para los contactos, con hipótesis `Beam.OpenTest`. Los módulos `BeamShare`, `BeamFrame` y `BeamRing` formalizan el ensamblaje.

## 7. Un contraejemplo al criterio anterior

En rango 32 tomamos el periodo de 157 capas de `BeamWord.lean`. El archivo incluye las 157 anchuras y sus excesos y clases. Se verifican todos los contactos. El superávit de anchura es 871.

Las marcas de índices $3,6,\ldots,150$ forman una excursión maximal de 49 pasos con coste $-35$. El corte de entrada y el de salida reflejado son $(406,21)$. Las dos ventanas exteriores orientadas son $(24,417,429,21,406)$ con excesos $(15,12,1)$. Los tres saldos para ese tramo son
$$
 \begin{aligned}
 \text{reserva de LX}\quad&2(60233/4096)-35=-11447/2048,\\
 \text{fracción fija exacta de LX}\quad&2(377/22)-35=-8/11,\\
 \text{reserva de (2)}\quad&2(37/2)-35=2.
 \end{aligned}
$$
Así `Fork.broken` prueba la negación de `Link.OpenCase` en una palabra admisible. Es imposible probar universalmente la hipótesis que quedó abierta en LX. `Fork.fixed` verifica la compensación de este tramo con la reserva nueva. Los números son saldos de un tramo interior, sin cambiar el signo positivo del periodo completo. No se obtiene un contraejemplo a la cota de diámetro.

## 8. Reproducción y alcance

La auditoría incorpora los 61 módulos de LX y 13 nuevos. Las 43 consultas nuevas de axiomas solo dan `propext`, `Classical.choice` y, en 41 casos, `Quot.sound`. El control racional comprueba el ejemplo, las cinco cuadráticas y los controles anteriores, incluido el periodo negativo de $r=500,t=10$. Lean no invoca Python en las demostraciones.

Con Lean 4.37.1 y Python 3 con aserciones activas, en la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce68.sh
```

**Alcance pendiente.** El reparto exterior es incondicional para $r\ge16,t=9$. No hay prueba de (3) para los tramos interiores arbitrarios con cambio de patrón. La clasificación computacional de v30 y las comparaciones geométricas auxiliares de XLIII son independientes de esta nota. Siguen pendientes la demostración analítica completa y las demás excepciones de los rangos inferiores.

## Apéndice. Función anterior usada en (2)

Damos las fórmulas para $2(A+B)<d$, en la orientación $(A,B)=(R,z)$ de entrada. Tomamos $H=d/2-A-B$, $Z=B/r$, $U_0=(d+1-A-B)/r$ y $K=U_0(D-3Z)$. Las tres reservas anteriores de LVII–LIX son
$$
 \frac{r-1}{10}[H-23/2+[Z-2]_+]_+,\quad
 \frac{r-1}{14}[H-14Z]_+,\quad
 \frac{r-1}{4}[H+2-81/5+4e]_+ .
$$
Añadimos
$$
 \frac{r-1}{4}[H+5+4e-3D/5-(6+4e)Z]_+ \tag{A}
$$
y, para los dos valores de $P$ de abajo,
$$
 \frac{r-1}{4}
 \left[\min_{j\in\mathbb Z,\ j\ge6}\{\max(P,27-j)+3j+K/j\}
       +4(1+e)-2D-(2+e)U_0-4eZ\right]_+. \tag{B}
$$
Los parámetros son
$$
 \begin{aligned}
 P_0&=\lceil d/2\rceil+1-A-B,\\
 P_1&=\min(14r-7-A-B,\ 27r-25-2A-B,\ \lfloor(27r-A-2B)/2\rfloor).
 \end{aligned}
$$
El valor $S(A,B)$ es el máximo de las seis cantidades. El mínimo de (B) se alcanza en el primer $j\ge6$ con
$$
 K\le b_j j(j+1),\qquad b_j=2\text{ si }j<27-P,\quad b_j=3\text{ en otro caso}.
$$
En efecto, las diferencias consecutivas son $b_j-K/(j(j+1))$. Basta llegar a $j=19$ pues $K\le729$. La prueba de (A) y (B) con $P_0$ es común a $t=7,8,9$ con $d=t(3r-1)$ y $3t$ en lugar de $27$ en la parte variable del mínimo. La mejora $P_1$ usa las tres condiciones de marca de la sección 1 para nueve.
