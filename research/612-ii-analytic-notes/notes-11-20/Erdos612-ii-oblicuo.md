# Erdős 612(ii) · Una barrera oblicua para los laterales de tamaño dos

**Ivaj · Decimosexta nota analítica · Borrador para revisión.** Investigación y comprobación asistidas por IA. Se emplean el reparto en las aristas y la reducción escalar de Ivaj. El resultado es parcial.

## Enunciado

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Fijamos $t=9,\ r\ge1500,\ d=27r-9$. Sea $a$ una palabra periódica de longitud $n\ge1$, de enteros positivos. Escribimos $u_i=a_{i-1}+a_i+a_{i+1}-d>0$. Para $k_i=\lceil a_i/u_i\rceil$ exigimos $k_i\le2r$ y los contactos
$$a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.$$
Los dos términos se cuentan por separado aun si sus índices coinciden módulo $n$. El corte en $i$ se marca si $(A,B)=(a_{i+1},a_i)$ cumple
$$ A+B+9<14r,\qquad A+B+\max(A,B)<27r-9.$$
En un paso de $i$ a $i+3$ con ambas marcas, usamos las anchuras $(L,x,y,z,R)=(a_i,\ldots,a_{i+4})$ y los excesos $(p,q,w)=(u_{i+1},u_{i+2},u_{i+3})$.

**Teorema.** Escribamos $s=p+q+w$. Basta que en cada paso entre marcas se cumpla
$$
\boxed{\quad \min(p,w)\ge2\quad\text{o bien}\quad
s\ge29,\quad s+q\ge42,\quad (s\ge30\ \text{o}\ q\ge14).\quad} \tag{1}
$$
Entonces $\sum_i a_i\ge9rn$. Se permiten huecos arbitrarios, pérdidas consecutivas, cambios de orientación y periodos de cualquier longitud.

En particular, para $r\ge1500$ una palabra deficitaria necesitaría un paso con **un lateral igual a 1** y alguna de estas tres propiedades

* $s\le28$,
* $s+q\le41$,
* $s=29,\ q=13$.

Se trata de un mismo paso para la unidad lateral y la disyunción. La nota XV asignaba otro precio, válido desde 500 si $s\ge29$ o ambos laterales son al menos tres. Se pueden exigir ambas conclusiones necesarias a una palabra deficitaria, sin identificar los dos pasos. No se afirma que ambos precios se puedan mezclar libremente en una misma suma.

## 1. Forma cerrada del precio

En un corte con $A\ge B$ escribimos $S=A+B,\ D=A-B,\ \lambda=A+4B,\ K=3r-1$. Para cada paso ponemos
$$
m=s-27,\quad \alpha=q-w,\quad \beta=q-p,\quad
v=\alpha+\beta=3(q-9)-m,\quad c=rm+9-q.
$$
Al pasar de $(x,L)$ a $(R,z)$ se tiene $R=x-\alpha,\ z=L+\beta$ y $\Delta D=-v,\ \Delta\lambda=4\beta-\alpha$. Si $m=0$ y $p,w\ge2$ entonces $q\ge14$ y $\Delta\lambda\ge0$. La igualdad en $(11,14,2)$ explica el coeficiente cuatro.

Los decimales siguientes son **racionales exactos**. Definimos
$$
\begin{aligned}
T(B)=\max\{&1.090r-0.400B,\ 0.905r-0.280B,\ 0.801r-0.225B,\\
            &0.740r-0.200B,\ 0.524r-0.125B\},\\
H(\lambda)=\max\{&(16.920r-\lambda)/11,\ (18.807r-\lambda)/16,\\
                   &(19.990r-\lambda)/21,\ (20.639r-\lambda)/26,\ (20.943r-\lambda)/33\}.
\end{aligned}
$$
Las pendientes de $H$ pagan, en este orden, los pasos de pérdida uno con $(p,q,w)=(9,15,2),(8,15,3),(7,15,4),(6,15,5),(5,16,5)$, cuyos incrementos de $\lambda$ son $11,16,21,26,33$. Cada cambio de pendiente se ubica justo después de la proyección extrema del paso correspondiente. Para $T$, la prueba usa qué lateral puede aparecer antes de que baste la parte lineal.

Sean $E=14r-120-S$ y
$$
\begin{aligned}
C&=\max\{E/12,\ (E+3[r-B]_+-\min(r/6,[B-r]_+))/11\},\\
J&=\max\{E/12,\ E/11+(13/220)[13r-S]_+\},\\
G&=(27r-108-2A-B)/13,\\
Z&=\min\{3D/8,[T(B)]_+,[H(\lambda)]_+,C,J,G\},\\
P(A,B)&=[D+K Z]_+.
\end{aligned}
$$
Para $A<B$ se toma $P(A,B)=-P(B,A)$. El objetivo local es
$$
 P(R,z)-P(x,L)\le3c=Km-v.\tag{2}
$$
El precio de `Charges` es $-4P$. En Lean se trabaja con $N=48048000$ y `pot` equivale a $NP$. Se verifica en `safePos` y `safe`, dentro del espacio de nombres `E612.Oblique`,
$$
4|P(A,B)|\le r[\min(28r-18-2S,27r-9-S-\max(A,B))-30]_+ .
$$
En efecto, en $A\ge B$ se usa $Z\le\min(J,G)$, $D\le14r$ y la desigualdad
$$ Z\le(\min(28r-18-2S,27r-9-S-A)-30)/12-5.$$
Esto encaja en la reserva exterior de ambos extremos.

## 2. Pasos con $m\le0$

Sea $Y=x+z+(2q-27)r+9-q=2rq-y$. Por los contactos se dispone de
$$ qx\le pY,\qquad qz\le wY,\qquad q(x+z)\le(p+w)Y.$$
Aquí $14\le q\le23$, pues las dos marcas implican `Seams.minimum_cap` y (1) da $p,w\ge2$. Para los dos cortes, en cualquier orientación, se deduce
$$
 S\le13r,\quad A\le11r+50,\qquad
 (2A-3B\le13r+160\ \text{o}\ A-3B\le5r+150).
$$
Basta usar $p+w\le27-q$ y $p,w\le25-q$ en las cotas de parejas, con $L=z-\beta$, y reflejar. En el sector $A\ge B$, sustituyendo se obtiene $[H]_+\le\min(C,J,G)$, de modo que las tres restricciones exteriores pueden omitirse. Los detalles están en `RayBand.lean`. El margen $17-16.92=0.08$ de la primera rama frente a $C$ explica que se imponga $0.08r\ge120$. Es un umbral del argumento.

Si $m=0$, las tres entradas restantes no aumentan en el sector positivo. Para $m=-k<0$ hay que hacer caer el mínimo al menos $k$. La parte $3D/8$ cae $(3/8)(3(q-9)+k)\ge k$ ya que $1\le k\le9$. Si era mínima al comienzo ya basta. Supóngase por ahora $x\ge L,\ R\ge z$.

Para comparar las otras dos partes introducimos $u=\min(p,w)$, $k'=27-p-q-u\ge k$, $e=2q-27$ y $d'=q-p-u=e+k'$. Se tiene $z\le R<x$, de donde $qz\le u(x+z+er)$, y análogamente $qx\le p(x+z+er)$. Sumando y sustituyendo se obtiene la regla
$$
 d'x\le per,\qquad d'z\le uer,\qquad
 (ip+ju)e\le c_0 d'\ \Longrightarrow\ ix+jz\le c_0r \quad (i,j\ge0). \tag{3}
$$
Así se puede cambiar el lateral $w$ por $u$ en todas las condiciones que siguen. La demanda $k$ aumenta a $k'$ y $\Delta\lambda$ disminuye a $\delta=4(q-p)-(q-u)$.

### Cuando empieza activa la rama $T$

Para cada pendiente $b$ de $T$ basta que $b\beta\ge k$. Si falla, la recta correspondiente al final debe quedar dominada por otra, o la rama lineal ya estaba por debajo de $T$ al principio. Estas implicaciones se deducen aplicando (3) a las siguientes cotas cuando $b\beta<k'$.

| $b$ | Alternativas que se deducen |
|---|---|
| $0.400$ | $5x\le13r$ |
| $0.280$ | $2z\le3r$ o $5x\le13r$ |
| $0.225$ | $8z\le15r$ o $5x\le14r$ |
| $0.200$ | $5z\le12r$ o $5x\le13r$ |
| $0.125$ | $100z\le287r$ o $8x\le25r$ |

Por ejemplo, en la tercera línea si $100z>189r$ entonces $5x\le14r$ y la recta de pendiente $0.280$ supera $3(x-L)/8$ al inicio, usando $L=z-\beta$. Si $100z\le189r$, la tercera recta queda debajo de la segunda al final. La quinta se compara con la cuarta al final y con la tercera al inicio. `RayBar.lean` prueba las comparaciones con las correcciones enteras.

### Cuando empieza estrictamente por debajo la rama $H$

Sea $\lambda'=R+4z$. Se necesita $\delta\ge jk'$ para la recta de denominador $j$, siempre que pueda dominar al final. Si $\delta<jk'$, valen las alternativas siguientes. La letra $F$ designa la conjunción
$$
(5x\le24r\ \text{o}\ (p=10,\ q=14)),\quad
10x+18z\le85r,\quad 8x+21z\le88r.
$$

| $j$ | Alternativas que se deducen |
|---|---|
| $11$ | $F$ |
| $16$ | $4\lambda'\le51r$ o $F$ |
| $21$ | $\lambda'\le15r$ o $8x\le25r$ |
| $26$ | $4\lambda'\le69r$ |
| $33$ | $2\lambda'\le39r$ |

En $F$ se deduce $x\le5r$ y $5x-2L\le24r+40$, usando para $p=10,\ q=14$ también la primera pareja. Las cinco rectas de $T(L)$ quedan por debajo o a la altura de la primera de $H$. En la tercera línea, si $\lambda'>15r$ y $8x\le25r$, la parte $3(x-L)/8$ queda bajo $H(x+4L)$. Las demás alternativas sobre $\lambda'$ impiden que la recta correspondiente supere a la anterior al final. De este modo se controla siempre el cambio del máximo. Véase `RayHood.lean`.

Las dos listas de desigualdades provienen de álgebra entera en tres parámetros. Para verificar cada fila se sustituye $x/r$ por $pe/d'$, $z/r$ por $ue/d'$ y $\lambda'/r$ por $(p+4u)e/d'$ como cotas superiores. El denominador $d'$ es positivo. Fijado $14\le q\le22$, las desigualdades que quedan son lineales para $2\le u\le p,\ p+q+u\le26$. En las que se necesita integridad se separa $2\le u\le6$. Las diez implicaciones completas están en `RaySlopes.lean`. Son divisiones simbólicas acotadas sobre excesos pequeños, independientes del rango y de las anchuras. No se invocan triangulaciones ni listas de certificados.

### Diagonal y reflexión

La cota $3(x+z)\le25r-35$ da positividad de $H,T$ en los dos cortes ordenados en el sector positivo. Si se atraviesa la diagonal, cada extremo en su orientación positiva tiene $H,T\ge k$. Para $k\le3$ basta la cota anterior, y para $k\ge4$ se usa $x+z\le5r$, consecuencia de
$$
 (2q-23)(x+z)\le(23-q)(2q-27)r,\qquad
 8[5(2q-23)-(23-q)(2q-27)]=(4q-63)^2+79 .
$$
La suma de los mínimos en los dos sectores cubre $k$, porque las distancias a la diagonal suman $v$. Para $m=0$ basta el signo de las dos partes añadidas a $D$. Si ambos extremos están en el sector negativo se invierte el paso, intercambiando $p,w$ y las dos marcas. Esto prueba (2) en todos los casos de esta sección.

## 3. Pasos con $m\ge1$

Los dos cortes dan $q\ge7$ y $x+z\le14r+q-11$. Comparando $q(x+z)$ con $(p+w)Y$ se obtiene $q+m\ge14$ salvo $(q,m)=(12,1),(11,2)$. En efecto, si $q+m\le13$ entonces $q\le12$ y $p+w\le40-2q$. Para $7\le q\le10$ se contradice la cota de $x+z$, y para los dos restantes se usa también $q\ge12$ en $m=1$. Para $m\le7$ se excluye $q=7$ del mismo modo con $p+w\le27$.

Bajo (1), $c\ge0$, $-3v\le8m$ y $2(p-q)\le5m$. Así las subidas de la parte lineal y de $T$ son a lo sumo $m$. Para $H$ y $C$ usamos la regla siguiente. Si $-\Delta\lambda\le11m$ y $-\Delta S\le11m$, ambas subidas son a lo sumo $m$. Para $C$ se emplea que, al disminuir $B$, la corrección dentro de la segunda entrada puede subir como máximo tres veces esa disminución. Al aumentar $B$ la corrección no sube. Para la primera entrada de $C$ basta incluso $-\Delta S\le12m$.

* Si $q+m\ge14$, las dos desigualdades de la regla se deducen de (1) y $-\Delta\lambda=108+4m-7q-5w$. Cuando $m\ge2$ se tienen también $3(p-w)\le20m$ y $q+p-2w\le13m$, que controlan $J$ y $G$.
* Para $m=1$ la pareja inicial cumple $L\ge r$ o $13(13r-x-L)\ge60(r-L)$. Se obtiene sustituyendo $p+w=28-q$, $p,w\ge2$ y $12\le q\le24$ en las dos parejas. En $q=13,14$ conviene separar $p=26-q$ de $p\le25-q$. Así $C\le J,G$ al principio. Se controla el incremento de todo el mínimo exterior controlando únicamente el de $C$.
* Si además $m=1,\ q=12$, las parejas implican $x+z\ge12r+12$, $6L\ge7r-60$, $x+L\ge12r$ y $6z\ge7r$. En los dos cortes $C=E/12$ y $-\Delta S\le12$. Las rectas de $H$ de denominador inferior a 21 quedan inactivas, y el aumento de $H$ es a lo sumo uno.
* Para $m=2,\ q=11$, se tienen $x+4L\ge15r+50$ y la disyunción $L\ge r+10$ o $x+L\ge13r+20$. Se usan $p+w=18,\ p\le16$ y la primera pareja, distinguiendo $p=16$ de $p\le15$. La subida de $H$ es a lo sumo dos al quedar inactiva la primera recta. El aumento de $G$ también se paga. Para $w\ge4$ se aplican las cotas ordinarias a $C,J$. Para $w\le3$ y $z\ge r$ se tiene $C\le J$ al comienzo y el incremento de $C$ basta. Si $w\le3$ y $z<r$, entonces $x+L\ge13r+20$ y $J(R,z)\le\min(C(x,L),J(x,L))+2$.

Los cálculos se dan en `RayHigh.lean` y `RayUp.lean`. En el mismo sector positivo, (2) resulta al sumar $\Delta D=-v$ y usar $c\ge0$ tras el recorte a cero. En el cruce de negativo a positivo basta $0\le P(A,B)\le(1+3K/8)(A-B)$ en el sector ordenado y $-3v\le8m$. El otro cruce es inmediato. La inversión del paso resuelve el sector negativo.

## 4. Cierre y límites

El precio $-4P$ satisface `Charges.limit` y `Ledger.Covered` por la reserva y (2). El reparto `Ledger.pay` considera las dos marcas, una marca o ninguna. `Ledger.cover` comprueba los cargos que llegan a cada arista desde todas las posiciones vecinas. En `Cycle.all` se suman y rotan los índices, de modo que el precio se cancela incluso cuando el periodo no es múltiplo de tres. El resultado es
$$ 2(1+1/r)(3-1/r)\left(\sum_i a_i-9rn\right)\ge0.$$
La conexión con los contactos completos está en `RayClose.lean`, teoremas `E612.Oblique.suffices2` y `forced`.

**Por qué no basta eliminar la condición (1).** Para $r=1500$ se comprueban directamente los contactos de la palabra
$$ (32,45,40415,45,32,40491,40491).$$
Su primer paso tiene $(p,q,w)=(1,14,1)$. En ambos cortes se usa el sector lineal, con $v=26,\ m=-11$. La caída adicional requerida sería 11, pero la que proporciona $3D/8$ es $78/8=9.75$. Faltan $5/4$ unidades antes de multiplicar por $K$. El margen de (2) multiplicado por $N$ es $-270209940000$. La palabra tiene superávit global $27051$. En cambio el paso $(2,14,2)$ sobre $(63,75,40355,75,63,40491,40491)$ da igualdad.

Se obtiene también una dificultad independiente en $(15,12,1)$ con $r=10000$ en `controls17.py`. En el paso neutro $(12,14,1)$ el cambio de $A+4B$ sería $-5$. Cambiar el coeficiente de $D$ no garantiza por sí solo las restantes comparaciones. La condición sobre el lateral uno y la extensión a rangos menores siguen abiertas para esta fórmula. No se infieren resultados para otros multiplicadores, ni una demostración analítica completa de la clasificación.

## Reproducción

Con Lean 4.37.1, Python 3 y una terminal POSIX, desde la extracción del archivo

```sh
sha256sum -c SHA256SUMS
sh reproduce17.sh
```

Se incluyen once módulos previos y diez nuevos, la auditoría y las pruebas de control con enteros. Las 41 consultas sobre los nuevos teoremas usan únicamente `propext`, `Classical.choice` y `Quot.sound`. Los ejemplos no son premisas de la demostración. La exploración de las pendientes se hizo por separado y no se necesita para reproducir las pruebas.
