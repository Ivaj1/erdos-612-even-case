# Erdős 612(ii) · Un precio para todas las pérdidas de nueve desde el rango dieciséis

**Ivaj · Nota LIX.** Investigación, experimentación, redacción y formalización con asistencia de IA. Se usaron ensayos de optimización para encontrar coeficientes. La prueba trabaja con fórmulas racionales explícitas. Las separaciones por excesos pequeños son independientes del rango y de la longitud.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 59`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 59 --export nota-59` y entre en `nota-59`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado y límite

Sea $r\ge16$ entero, $d=27r-9$. Sean $a_i,u_i$ enteros positivos de periodo común $n>0$ tales que
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 a_i/u_i+a_{i+1}/u_{i+1}\le2r .
$$
Se cuentan las posiciones, también cuando dos vecinos coinciden módulo $n$. En cinco anchuras consecutivas $L,x,y,z,R$ escribamos $p,q,w$ para los excesos en $x,y,z$. Sea
$$
 \alpha=q-w,\qquad \beta=q-p,\qquad m=p+q+w-27,\qquad c=rm+9-q.
$$
El paso une $(x,L)$ con $(R,z)$. La marca de $(A,B)$ en toda esta nota es $2(A+B)<d$.

**Teorema.** Si en todo paso con ambos cortes marcados y $m>0$ se cumple
$$
 \boxed{(r-1)|p-w|\le4c,\qquad
 13\max(p,w)-11q-2\min(p,w)\le20m,} \tag{1}
$$
entonces $\sum_i a_i\ge9rn$. El precio explícito de la sección 3 paga cada paso con $m\le0$ sin restricciones adicionales. El orden de las pérdidas, los pasos neutros y los superávits que cumplen (1) es arbitrario. El pago de los extremos se hace una sola vez en el periodo completo.

En particular, una palabra deficitaria exige una misma ventana con **las dos marcas**, fallo de al menos una desigualdad de (1) y
$$
 \boxed{8\le q\le26,\qquad 1\le m\le20,\qquad
 q\ge14\Rightarrow m\le5,\qquad q\ge22\Rightarrow m\le2.} \tag{2}
$$
Las restricciones (2) son necesarias. No se afirma que todo lo que queda en ellas sea realizable o que viole la transferencia.

Los contactos originales piden $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,\qquad [v]_+=\max(0,v).
$$
Implican las condiciones de pareja por `HalfCore.fromChecks`. El teorema con las parejas es `Tide.mean`. Para los contactos es `Tide.nine`, con la hipótesis `Focus` explícita. `Tide.obstruction` prueba (2).

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

**Alcance.** Queda por compensar los pasos positivos excepcionales. En la sección 8 se exhibe una palabra con los contactos completos en cada rango en la que falla precisamente la transferencia del precio propuesto. La clasificación computacional v30 es independiente. No se obtiene aquí una prueba analítica incondicional del multiplicador nueve.

## 2. Una reserva mayor en los cortes de suma pequeña

Esta sección vale para $t\in\{7,8,9\}$ con $d=t(3r-1)$, $r\ge16$. En el lema de las notas LVII y LVIII se puede añadir al máximo de las reservas la función
$$
 \mathcal V(A,B)=\frac{r-1}{4}\left[\frac d2-A-B+2-\frac{9t}5+\frac4r\right]_+ . \tag{3}
$$
Se considera una entrada con $2(x+L)\ge d>2(R+z)$. Sea $e=1/r$, $D=3t-te$, $Y=y/r$, $Z=z/r$, $h=Y/q-1$. De $R+z=d+w-y$, $x+L=d+p-y$ y las condiciones de pareja resultan
$$
 D/2\le Y\le D+(w-1)e,\qquad -1\le h\le1,\qquad Z\le w(1-h).
$$
Para el cargo de entrada $J$ de LVII, `Harbor.estimate` da
$$
 2J\ge p+q-3t-(q-t)e+(3t-2q-(q+t)e)h+4w(1+e)-(3+3h+4e)Z.
$$
Sustituyendo la cota de $Z$ tenemos
$$
 2J\ge p+3q+D(1+h)-(2+e)Y-2D+w(1+3h^2+4eh).
$$
Para $D/2\le Y\le D$ se cumple
$$
 (33Y/16+7D/5)^2\le12DY.
$$
La diferencia del lado derecho menos el izquierdo es cóncava en $Y$ y no negativa en ambos extremos. Por la desigualdad aritmético-geométrica,
$3q+DY/q\ge33Y/16+7D/5$. Para $Y>D$ se aplica el mismo argumento a $D$ en vez de $Y$, y se usa $(33/16)(Y-D)\le(w-1)/7$. Por tanto
$$
 3q+D(1+h)+(w-1)/7\ge (2+e)Y+7D/5 .
$$
Se tiene $3h^2+4eh\ge-4e^2/3\ge-e/12$. Con $t\ge7$ se sigue
$$
 2J\ge p+4(w-1)/5+1-9t/5+4e.
$$
Como $d/2-R-z\le p-1$, $J\ge0$ por LVII y $(1+e)e(r-1)\le1$, se obtiene
$2(1+e)e\mathcal V(R,z)\le J$. Esto prueba (3). La salida se trata por inversión.

La contabilidad periódica de LVII queda incluida en el paquete. Dos marcas consecutivas distan al menos tres índices. A distancia tres se cargan las tres anchuras interiores. Con una sola marca se usa el cargo $J$ o su reflejado. Sin marcas en los extremos se carga cero. Cada arista marcada y cada vecina se usan una vez y las demás entregan a lo sumo dos mitades de un coste no negativo. El precio, multiplicado por $2(1+e)e$ y extendido por cero fuera de las marcas, se cancela al rotar tres posiciones. Así, si
$$
 -\mathcal V(B,A)\le P(A,B)\le\mathcal V(A,B),\qquad
 P(R,z)-P(x,L)\le r(p+q+w-3t)+t-q,
$$
en los cortes y pasos marcados correspondientes, resulta
$$
 0\le2(1+e)(3-e)\left(\sum_i a_i-rtn\right).
$$
`Water.fromNew` realiza esta suma con $-P$ y permite el máximo de las tres reservas. Aquí bastará (3).

## 3. El precio de nueve

Volvemos a $t=9$. Sea $F(0)=0$, lineal a trozos en $\mathbb R_{\ge0}$ con cambios de pendiente, en unidades de $r$, en
$$
 1/2,\ 1,\ 3/2,\ 2,\ 5/2,\ 3,\ 10/3,\ 4,\ 9/2,\ 5,\ 11/2.
$$
Las pendientes sucesivas multiplicadas por mil son
$$
 424,\ 308,\ 241,\ 182,\ 143,\ 111,\ 77,\ 65,\ 46,\ 25,\ 11,\ 0 .
$$
La otra función tiene puntos de cambio en los cuatro primeros múltiplos de $N=r-5$. Se define por
$$
 20W(B)=\min(130B,80B+50N,55B+100N,40B+145N,32B+177N).
$$
Todos los decimales son racionales exactos. Para $A\ge B$ escribimos
$$
\begin{aligned}
 T&=(19.72r-53.5-A-W(B))/10,\qquad H=13.5r-18.7-A-B,\\
 Z&=\min\{F(A)-F(B),[T]_+\},\\
 P(A,B)&=\min\{(A-B)/3+(r-1/3)Z,\ (r-1)[H]_+/4\}.
\end{aligned} \tag{4}
$$
Prolongamos $P$ por antisimetría. Se cumple $0\le P(A,B)\le\mathcal V(A,B)$ en este sector. En `TideCurve`, `curve`, `wall`, `T`, `H`, `shade` y `tent` son $6000F,20W,6000T,10H,6000Z,18000P$, respectivamente. La primera expresión en el mínimo de $P$ se llama aquí precio interior.

Las identidades y las parejas de la ventana dan
$$
 R=x-\alpha,\qquad z=L+\beta,\qquad x+y+z=d+q,\qquad
 qx\le pY,\qquad qz\le wY,\quad Y=2rq-y.
$$
Ahora $Y=x+z+C$, $C=(2q-27)r+9-q$. El incremento de $(A-B)/3$ es $(m+27-3q)/3$. Por ello basta acotar por $m$ el incremento de la corrección $Z$ prolongada por antisimetría cuando se compara el precio interior.

Por las marcas, $2y>d+2\max(p,w)$. Sustituyendo sucesivamente los menores $q$ en $Y>0,\ q(x+z)\le(p+w)Y$ se obtiene $q\ge7$, y para $q=7,8,9,10,11,12,13$ respectivamente,
$$
 p+w\ge99,\ 38,\ 26,\ 21,\ 18,\ 16,\ 15 .
$$
Así $m\le0$ implica $14\le q\le25$ y $\alpha,\beta\ge2$. En este caso
$$
 (q-p-w)x\le pC,\qquad (q-p-w)z\le wC. \tag{5}
$$
Estas cotas se obtienen sumando las parejas y volviendo a cada una.

## 4. El recorte exterior en las pérdidas y los pasos neutros

Para $m\le0$ el corte $(A,B)=(x,L)$ pertenece a la unión
$$
\begin{array}{ll}
 A+B\le13r-67,& A\le6(r-3+B),\\
 A+B\le12r-28,& 4A\le11(3r-2+B),\\
 A+B\le11r-21,& 3A\le5(5r-1+B).
\end{array} \tag{6}
$$
En efecto,
$$
 q(x+z)\le(27-q)Y,\qquad
 qx\le(26-q)(x+L+(2q-27)r+9-(26-q)).
$$
Para la segunda se sustituye $p$ por $26-q$ en $p(x+L+(2q-27)r+9-p)$. La diferencia es no negativa pues $x\ge q-w+1\ge p+2$ y $r\ge16$. Se obtienen las filas de (6) para $q=14,15,\ge16$, usando también $p\le26-q$ en $L=z+p-q$. Los enteros $16\le q\le25$ dejan desigualdades lineales.

En (6), para $B\ge1$, sea $k=42$ en $r=16,17$ y $k=45$ si $r\ge18$. Se cumple
$$
 3H-12[T]_+\ge k,\qquad
 45H-4(A-B)-188[T]_++k(r-16)\ge0. \tag{7}
$$
Para comprobar (7) basta hacer las dos sustituciones $0,T$ por $[T]_+$ y en la segunda cada uno de los cinco planos de $W$. En cada fila son desigualdades lineales. `Tide.gate` hace las comparaciones en las tres regiones completas. Multiplicando la primera de (7) por $r-16$ y sumando la segunda, queda $3(r-1)H\ge4(A-B)+4(3r-1)[T]_+$. En consecuencia, para $x\ge L$ el precio interior en la entrada no se recorta. Por inversión se tiene la misma propiedad para $(z,R)$ con $z\ge R$.

## 5. Todas las pérdidas

Sea $k=-m>0$. Si además $A=x\ge B=L$, se cumple
$$
 4(A+B)\le33r-86
$$
o bien, para algún $j=5,\ldots,9$,
$$
 6A\le j(5r-7),\qquad 6(B+16-j)\le(10-j)(5r-7). \tag{8}
$$
Para $q\ne16$ se sustituye $14\le q\le24$ en $q(x+z)\le(26-q)Y$ y $L=z+p-q\le z+25-2q$. Para $q=16$ se emplea $j=p$, $w\le10-p$ en (5). Si $p\le4$, se usa $B\le A$ para volver a la primera cota.

En estas seis regiones
$$
 F(A)-F(B)\le T(A,B).
$$
Se verifica con las dos listas de pendientes de la sección 3. Una manera de reproducir la comparación es escribir $F$ como el mínimo de sus doce prolongaciones afines. Se toma en $A$ el plano activo, y para $B$ se prueban los doce planos en el miembro restado. Para $W(B)$ se toma el plano activo. Se conservan solo desigualdades lineales en $r,A,B$. `TidePlate` formaliza esta comprobación sin enumerar anchuras. Así en el sector de entrada el precio es exactamente
$$
 J(x,L)=(x-L)/3+(r-1/3)(F(x)-F(L)).
$$
Fuera del sector basta observar $P(x,L)\ge J(x,L)$, por el signo de los mínimos al reflejar. En la salida, por inversión, se obtiene $P(R,z)\le J(R,z)$.

Finalmente, para $E=2q-27$ y $v=E/(E+k)$, (5) implica $x\le pvr,\ z\le wvr$. Sea $\sigma(u)$ la pendiente por la izquierda de $F$ en $ur$. Por concavidad
$$
 F(x)-F(R)+F(z)-F(L)\ \ge\ (q-w)\sigma(pv)+(q-p)\sigma(wv)\ \ge\ k . \tag{9}
$$
La última desigualdad usa los enteros $14\le q\le24,\ p,w\ge1,\ p+w\le26-q$. Se prueba multiplicando por mil y usando la pendiente de la primera abscisa de cambio mayor o igual al argumento, o cero si no existe. `Tide.drop` usa las implicaciones de pendiente en estas cotas. El control racional independiente comprueba las 286 ternas ordenadas. Esta pequeña separación por excesos es explícita. No se usa la clasificación por rangos. Con (9) se tiene $P(R,z)-P(x,L)\le c$ en toda pérdida.

## 6. Todas las sumas 27

Si $p+q+w=27$, la razón $\alpha/\beta$ está acotada por
$$
 13/2,\quad4,\quad11/4,\quad2,\quad8/5
$$
en los cinco intervalos sucesivos de $z$ determinados por $N,2N,3N,4N$, con cada extremo de cambio en el intervalo que termina allí. Para verificarlo se usa $p=27-q-w$. Si $5\alpha>8\beta$ quedan $14\le q\le18,\ 1\le w\le4$ y se aplica $(2q-27)z\le wC$ de (5). Para $q=14$ esto da $z\le w(r-5)$, el origen de los cuatro puntos de cambio. Así
$$
 W(z)-W(L)\ge(q-p)W'_-(z)\ge q-w .
$$
Se deduce $T(R,z)\le T(x,L)$. También $F(R)-F(z)\le F(x)-F(L)$. Si ambos cortes están en el sector $A\ge B$, basta aplicar (7) en la entrada. En un cruce hacia el sector contrario las dos correcciones tienen los signos favorables y el precio interior vale en ambos extremos por (7). En el otro sector se invierte el paso. Esto da $P(R,z)-P(x,L)\le c$ sin prescribir ni la longitud de la excursión ni los pasos vecinos. Véanse `Tide.axis` y `Tide.white`.

## 7. Los superávits cubiertos y la conclusión periódica

Para $m>0$ bajo (1) se tiene $c\ge0$ y $p-w\le10m$. En efecto, $q\ge7$ da $4c\le4rm+8\le10m(r-1)$. Como las pendientes de $W$ están entre $8/5$ y $13/2$,
$$
 10(T(R,z)-T(x,L))
 \le \max(\alpha-8\beta/5,\alpha-13\beta/2)\le10m .
$$
Para $\beta\ge0$ basta $\alpha-\beta=p-w$. Para $\beta<0$ se usa la segunda de (1). También $[R-x]_++[L-z]_+\le2m$. Si solo uno de los términos es positivo se deduce de la segunda de (1). Si son positivos los dos, la suma es $m+27-3q$, y bastan los límites de $p+w$ de la sección 3 para $q<9$. Por la pendiente máxima de $F$ también $F(R)-F(z)-(F(x)-F(L))\le m$. De este modo las dos ramas del mínimo de $Z$ admiten un aumento de a lo sumo $m$.

El límite exterior de (4) aumenta a lo sumo $(r-1)[p-w]_+/4\le c$. Por consiguiente la transferencia es válida al permanecer en el sector, y por reflexión también en el opuesto. En el cruce de positivo a negativo basta $c\ge0$. En el cruce inverso se aplica
$$
 |P(A,B)|\le(1/3+0.424(r-1/3))|A-B|
$$
y $(R-z)-(x-L)\le2m$ junto con la identidad del incremento lineal de la sección 3.

Se concluye por la suma periódica de la sección 2. Para obtener (2), si una ventana con $m>0$ está fuera de esos rangos, el lado izquierdo de la primera de (1) queda acotado usando
$$
 4m\ge|p-w|,\qquad
 64m+36-4q\ge15|p-w|.
$$
Se multiplica la primera por $r-16$ y se suma la segunda. Las dos cotas y la segunda de (1) se comprueban con $p+w=27+m-q$, $p,w\ge1$, y los límites de la sección 3 para $q\le13$. Son desigualdades lineales después de separar el mayor lateral. Esto aparece en `Tide.locate`.

## 8. Una limitación efectiva para todos los rangos

Sea $B=\lfloor r/3\rfloor$. La palabra cíclica
$$
 (B,\ 13r-15,\ 14r+19-B,\ B+1,\ 13r-28,\ d,\ d)
$$
tiene los excesos
$$
 (13r-15+B,\ 13,\ 14,\ 1,\ 13r-27+B,\ 40r-37,\ 27r-9+B).
$$
Sus clases se acotan por $(1,r-1,r+1,B+1,1,1,1)$, como resulta de $B\ge5$. Las clases de vecinos suman a lo sumo $2r$, así que se satisfacen todos los contactos. Las anchuras están en $[1,2d]$. El superávit total es $31r+B-41>0$.

El paso $(13,14,1)$ tiene ambas marcas y coste $r-5$. En los dos cortes está activa la rama exterior de (4). Para comprobarlo, en el rectángulo $13r-28\le A\le13r-15$, $B\le B'\le B+1$, $A+B'\ge13r-27+B$, se tiene
$$
 6000Z(A,B')\ge2732r-27000,\qquad 30[H(A,B')]_+\le5r+269 .
$$
Bastan $F(A)=4887r/6000$, $F(B')\le0.424B'$ y $W(B')\le6.5B'$. Además $(3r-1)(2732r-27000)\ge150(r-1)(5r+269)$ desde $16$. Así el exceso de incremento frente al coste vale
$$
 \boxed{P(13r-28,B+1)-P(13r-15,B)-(r-5)
 =2r+2+\frac{r-1}{40}\min(0,5r-37-10B).}
$$
Es positivo en todo el rango y es $2r+2$ si $r\ge22$. `Tide.witness` prueba la palabra y `Tide.failure` la identidad. No se puede eliminar la condición sobre los pasos positivos alegando que los contactos hacen que se paguen automáticamente con este precio. La familia también muestra por qué una prueba que aproveche los pasos vecinos tendría que distinguir el coste efectivo de la entrada de su minorante uniforme (3).

## 9. Reproducción y alcance pendiente

La auditoría recompila las 15 fuentes nuevas y 13 dependencias, con 50 consultas de axiomas sobre los módulos nuevos. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. Las demostraciones en Lean no necesitan los ejemplos de Python. El control independiente incluye las pendientes de (9), la familia de siete capas y el periodo de la nota XVII para $t=10$, $r=500$, con 2620 capas y déficit cuatro. Este último impide extender la conclusión de nueve a diez por una simple comparación entre multiplicadores.

Se requiere Lean 4.37.1 y Python 3 con las aserciones habilitadas. En la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce66.sh
```

No se ha demostrado que los pasos excepcionales se compensen en todo ciclo. En particular, las ventanas de suma 28 que salen de un corte de suma grande todavía pueden agotar el margen. Queda por controlar esas mezclas, sustituir las verificaciones geométricas auxiliares allí donde siguen siendo necesarias y cubrir los rangos y multiplicadores pendientes de la clasificación, incluido $(12,10)$. La nota no emplea los certificados de la v30.
