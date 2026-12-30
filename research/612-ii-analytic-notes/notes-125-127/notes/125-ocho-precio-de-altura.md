# Erdős 612(ii) · Un precio de dos anchuras para ocho desde el rango 250

**Ivaj · Nota CXXV.** Con asistencia de IA en investigación, elección experimental de los coeficientes, programación, formalización, comprobaciones y redacción.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultado y alcance

Para todo entero $r\ge250$, sea $d=8(3r-1)$. Si $a_i,u_i$ son sucesiones de enteros positivos de periodo común $N>0$ y
$$
 a_{i-1}+a_i+a_{i+1}=d+u_i,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le2r ,
$$
entonces
$$
 \boxed{\ \sum_{i=0}^{N-1}a_i\ \ge\ 8rN.\ }                               \tag{1}
$$
La igualdad se alcanza con $a_i=8r$, $u_i=8$. Basta la hipótesis de parejas. También se prueba (1) para las palabras escalares originales, donde $1\le a_i\le 2d$, $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se cuentan las dos posiciones vecinas incluso si coinciden módulo el periodo. La implicación de estos contactos a las parejas es `HalfCore.fromChecks`. La prueba de (1) permite todo orden y cantidad de pasos, incluyendo cambios de orientación y órbitas cerradas. Los enunciados formales son `E612.Alder.byPairs` y `E612.Alder.eight`.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

En [XLIX](../../notes-21-103/notes/049-ocho-400.md) se obtenía ocho a partir de 400 con comparaciones racionales externas. Aquí se usa una fórmula única, con una parte de aritmética finita común a todos los rangos. El núcleo de Lean comprueba las 47 iteraciones de una recurrencia unidimensional. No se utiliza el inventario de v30. La [adenda CXXVII](127-ocho-desde-200.md) baja después el umbral a 200. La demostración puramente analítica de la clasificación entera sigue abierta.

## 2. La transferencia necesaria

Usamos la contabilidad por cortes de LVII, incluida en los módulos `Harbor`. Un corte $(A,B)=(a_{i+1},a_i)$ se marca si $2(A+B)<d$. Sean
$$
 (L,x,y,z,R)=(a_i,\ldots,a_{i+4}),\quad
 (p,q,w)=(u_{i+1},u_{i+2},u_{i+3}),\quad
 S=(x,L),\quad T=(R,z).
$$
Para un paso entre marcas a distancia tres, las identidades y las parejas dan
$$
 L=z+p-q,\quad R=x+w-q,\quad x+y+z=24r-8+q,
 \quad qx+py\le2rpq,\quad qz+wy\le2rqw.
$$
Escribimos $u=q-w,\ v=q-p,\ s=u+v,\ m=p+q+w-24$ y $c=rm+8-q$. El símbolo $u$ sin índice designa un incremento. Para $\Delta f=f(T)-f(S)$ tenemos
$$
 \Delta(A-B)=-s,\qquad c+\frac{s}{3}=(r-\tfrac13)m.                    \tag{2}
$$
Es el mismo coeficiente $r-\tfrac13$ de `Sorrel.uniform` en CXXIV. La cota inferior allí puede ser negativa para una palabra con superávit. Aquí se transporta el crédito con el propio corte.

Por `Harbor.from_price` basta dar un precio antisimétrico $P$ tal que para $U=12r-14-A-B$ se cumpla
$$
 P(A,B)\le \frac{r-1}{10}[U+[B/r-2]_+]_+,\qquad
 \Delta P\le c .                                                      \tag{3}
$$
En el código se entrega $-P$ como función de `Harbor.Covered`, que toma la diferencia en el orden opuesto. El primer requisito paga las entradas y las salidas. El segundo se aplica a cada paso entre marcas. Al cerrar el periodo se cancelan todos los precios intermedios.

## 3. Precio por altura

Trabajamos primero con $A\ge B$. Fijamos la unidad $J=10000$ y definimos
$$
\begin{aligned}
 D&=J(A-B),\\
 I&=J(A+4B)-3000[A-8r]_+,\\
 K(j)&=\min(3900j,\ 3000j+9000000r,\ 1800j+45000000r),\\
 H&=I+K(D)/3000.
\end{aligned}
$$
$H$ es un entero no negativo en esta región. Escribimos $k=13,10,6$ y $\ell=0,3,15$ en los tramos $j<Jr$, $Jr\le j<3Jr$, $3Jr\le j$, respectivamente. Así $K(j)=300(kj+J\ell r)$ y $K(j+1)-K(j)=300k$. Sea $D_*=56000r$.

Para enteros $h,j\ge0$ sea $\Gamma(h,j)$ el menor entero no negativo que cumpla las reglas siguientes.

* Si $j\ge D_*$ se exige $\Gamma\ge1800$. En todas las bandas, incluidos los índices $j<D_*$, si $h\le110000r$ se exige además $\Gamma\ge300k-1000$.
* Si $j<D_*$, tómense enteros positivos $p,q,w$ con $s>0$, $q\ge10$, $m\le2$, $m\le1\Rightarrow q\ge11$ y $m\le0\Rightarrow q\ge13$. Sea
$$
 B(p,q,w)=Jp(2q-24)+40\max(0,p(8-p),p(8-q)-uv).
$$
Para cada terna que admita un racional $Y\ge0$ con
$$
\begin{aligned}
 j+2Y&\le120000r,\\
 vj+(q-2p)Y&\le B(p,q,w)r,\\
 -wj+(q-2w)Y&\le B(w,q,p)r,\\
 3000(h-1)&\le3000(j+5Y)+K(j),
\end{aligned}                                                         \tag{4}
$$
se exige
$$
 s\Gamma\ \ge\ \max\{-45000m,\ 300ks+3000(u-4v-15m)\}.              \tag{5}
$$

En Lean, `View` expresa (4) con numerador entero y denominador positivo. El límite $\Gamma\le18000$ se sigue de $k\le13$ y las desigualdades lineales entre $p,q,w$ de la segunda regla. Para $j\ge D_*$ vale exactamente 1800. La función es no creciente en $h$ porque al subir la altura se retiran restricciones. Ponemos
$$
 F(h,D)=\sum_{0\le j<D}\Gamma(h,j),\qquad
 Q(A,B)=\max\left(0,\ \max_{0\le h\le\min(H,180000r)}
       \{F(h,D)+3000(h-H)\}\right).                                   \tag{6}
$$
La segunda maximización es sobre enteros. Tenemos $0\le Q\le18000D$ y $Q(A,A)=0$. La misma función $F$ sirve para todo el ciclo. El término $3000(h-H)$ permite utilizar una altura distinta en el corte siguiente.

Finalmente se define
$$
\begin{aligned}
 W&=(r-4)\max\left(0,\frac{U}{12},\frac{U-2r/9}{11},
                               \frac{U-5B/4}{11}\right),\\
 P_0&=\frac{A-B}{3}+\frac{r-1/3}{450000000}Q(A,B),\\
 P(A,B)&=\min(P_0,W),\qquad P(B,A)=-P(A,B).
\end{aligned}                                                        \tag{7}
$$
Aquí $B$ sin argumentos es la segunda anchura. La normalización entera del código multiplica $P$ por $14850000000$. Resulta $P_0\ge0$ y $W\le(r-1)[U]_+/10$, suficiente para la reserva de (3).

## 4. Cómo se paga un paso

En las desigualdades siguientes se suprime el recorte por $W$ hasta la sección 5. Se extiende $Q$ por antisimetría, igual que $P_0$. Basta demostrar
$$
                        \Delta Q\le450000000m.                      \tag{8}
$$
En efecto (2) y (7) convierten (8) en $\Delta P_0\le c$.

**Geometría de las parejas.** Al sumar las parejas se obtiene $q(x+z)\le(p+w)(2rq-y)$. Con las dos marcas y la ecuación de $y$, `Myrtle.rawLevels` da $q\ge6$ y
$$
 m\le6,2,1,0\quad\Longrightarrow\quad q\ge9,10,11,13
$$
respectivamente. Si $m<0$, se tiene $s>0$ y
$$
 5(x+L)\le36r,\qquad 5(x-L)\le28r.                                \tag{9}
$$
Para la primera cota se usa $(q-p-w)(x+z)\le(p+w)(2q-24)r$, $L\le z$ y $(q-14)(10q-138)\ge0$ para los enteros $q\ge13$. Para la segunda se obtiene primero $(q-p-w)x\le p(2q-24)r$. Si $w\ge2$, se usa $p\le21-q$ y $(q-14)(10q-134)\ge0$. Si $w=1$, se usa la primera pareja y se separan $p\le5$ y $6\le p\le9$, en este último caso con $13\le q\le16$. Es `extentLoss`. Se aplican también las cotas a la ventana reflejada. En particular, para $m<0$ todo extremo orientado con primera anchura mayor o igual tiene $H\le180000r$ por la cota sobre la suma y la fórmula de $K$.

**Avance con $s>0$.** Pongamos $D_0=D(S)$, $D_1=D(T)$, de modo que $D_0-D_1=Js$. Primero sean $D_0\ge D_1\ge0$. Para $D_1\le j\le D_0$ interpolamos con
$$
           Y(j)=JL+v(D_0-j)/s.
$$
Las tres primeras condiciones de (4) se deducen en los dos extremos y se interpolan. Por ejemplo los términos residuales en la primera pareja son $p(8-p)$ y $p(8-q)-uv$ en los dos extremos. Los absorbe el factor $40r\ge J$. La otra pareja se obtiene reflejando. Para la última condición, cada una de las tres rectas de $K$ mayoriza $K$ en ambos extremos, y $I\le J(A+4B)$. Luego basta $h\le\min(H(S),H(T))$.

Escribamos $e=\Delta I$. Se deducen las dos desigualdades
$$
\begin{aligned}
 s\Gamma&\ge-45000m,\\
 10s\{\Gamma-[K(j+1)-K(j)]\}&\ge-3(150000m+e).                    \tag{10}
\end{aligned}
$$
En la parte con $j<D_*$ y $m\le2$ se usa (5) si $e\ge J(-u+4v)$. Para entender los otros casos, `movement` da
$$
 m\ge0\Rightarrow 150000m+e\ge0,\qquad
 (m>2\ \text{o}\ e<J(-u+4v))\Rightarrow 150000m+e\ge13000s.
$$
Así bastan $K(j+1)-K(j)\le3900$ y $\Gamma\ge0$ para la segunda desigualdad en estos últimos casos. Las dos cotas sobre $e$ se comprueban con las relaciones lineales y los límites de $q$, separando $(13,11,1)$ donde la corrección de $I$ se deduce de las parejas. En la cola $j\ge D_*$, (9) excluye $m<0$, y $\Gamma=K(j+1)-K(j)=1800$. Esto prueba (10).

Al sumar en los $Js$ enteros del intervalo semiabierto $[D_1,D_0)$ se obtiene
$$
 F(h,D_1)-F(h,D_0)\le 450000000m+\min(0,3000\Delta H).             \tag{11}
$$
En particular, si $h$ realiza el máximo de llegada y $h\le H(S)$, se usa la misma altura en la salida y la segunda cota de (11). Si $h>H(S)$ se toma $H(S)$ en ambos lados de (11). Al bajar la altura, $F$ sólo aumenta. En la llegada la corrección $3000(h-H(T))$ es no positiva. La primera cota basta en este caso. Cuando el máximo de llegada es cero y $m<0$, se puede elegir $h=H(T)$ porque (9) y la reflexión permiten esa altura, y $F$ es no negativa. Si es cero y $m\ge0$ la conclusión es inmediata.

**Retroceso.** Si $s\le0$, las parejas y las cotas de $q$ dan en `reverseLow`
$$
 m\ge0,\qquad -6s\le15m,\qquad -60000s\le150000m+e.
$$
En el mismo semiplano superior se usa $F(h,D_1)-F(h,D_0)\le18000(D_1-D_0)$ y $K(D_1)\ge K(D_0)$ para obtener (11). Esto completa el caso de dos extremos superiores. Dos extremos inferiores se tratan por reflexión e inversión del paso.

**Cruce.** Si $D_0\ge0\ge D_1$ y $m<0$ se prueba
$$
                    sQ(S)\ge -45000mD_0.                           \tag{12}
$$
Se elige $h=\min(H(S),\lceil5Y(0)\rceil)$. El término $h-1$ en (4) garantiza la interpolación hasta la diagonal. Si $h=H(S)$, se suma la primera línea de (10) hasta la diagonal. De otro modo se suma la segunda y se usa
$$
 sI(S)+eD_0/J=5sY(0)\le sh .
$$
La igualdad vale porque por (9) la corrección $[A-8r]_+$ se anula en los dos extremos. Tras sumar $3000s(h-H(S))$ se obtiene (12). El paso reflejado da $sQ(T^*)\ge-45000m(-D_1)$, donde $(A,B)^*=(B,A)$. Al sumar desaparece la fracción de paso y se obtiene (8). Para $m\ge0$ en este sentido de cruce basta el signo. En el cruce opuesto se usa $Q\le18000D$ en los dos extremos orientados y $-6s\le15m$. No se redondea el coste de las dos partes por separado.

## 5. Reserva efectiva y recorte

El único presupuesto que falta para recortar es
$$
 0\le h\le180000r\quad\Longrightarrow\quad
                 3000h+F(h,D_*)\le547800000r .                     \tag{13}
$$

Si el máximo de (6) es positivo, (13) da uno de los tres límites siguientes, según la altura elegida y $D$.
$$
\begin{array}{ll}
 D\ge D_* &: Q\le402000000r-3000I,\\
 D\le D_*,\ h\le110000r &: Q\le402000000r-3000I+1000(D_*-D),\\
 D\le D_*,\ h>110000r &: H\ge110000r,\quad Q\le547800000r-3000H .
\end{array}
$$
En el primer caso se usa la pendiente constante de la cola. En el segundo se resta la suma de las pendientes mínimas $300k-1000$ hasta $D_*$. En el tercero basta la monotonía de $F$ en $D$. Se ha usado $K(D_*)=145800000r$.

Sea $V=396 W/(r-4)$. En una salida superior con $m\le0$ se tiene
$$
 x\le10r,\quad x+L\le11r,\qquad
 x\le7r\quad\text{o}\quad3x\le20r+10L\quad\text{o}\quad5x\le36r+9L.
$$
Es `extent`, por las parejas y la separación de $p\le7$ y $8\le p\le10$. Con $A=x,B=L$ se verifican las dos desigualdades lineales por trozos
$$
 33Q\le37500000V,\qquad 495000D+8239Q\le9225000000V .
$$
Estas son exactamente las comprobaciones de `rebate`, por sustitución de los tres límites anteriores y las fórmulas de máximo y mínimo. Multiplicando la primera por $r-250$ y sumando la segunda resulta $P_0\le W$. Si $Q=0$ se usa directamente $V\ge33(r-14)$. Por consiguiente para $m\le0$ el recorte deja intacta la salida superior y, por reflexión, la llegada inferior.

Para $m\ge1$, `reach` da
$$
 \Delta V\le396m,\qquad196\Delta V\le396(200m+8-q).
$$
En cada rama del máximo se usa $\Delta U=p-w$, con las cotas de $q$. En $(13,11,1)$ y $(12,11,2)$ se añaden las parejas y las condiciones de marca en la llegada. Multiplicando la primera por $r-200$ y sumando la segunda se obtiene $\Delta W\le c$. El mínimo de dos precios que cumplen la transferencia vuelve a cumplirla. En el cruce hacia abajo basta $c\ge0$ para $m\ge1$ y en el cruce hacia arriba el recorte sólo ayuda. Esto prueba (3) sujeto a (13).

## 6. Demostración uniforme de (13)

Agrupamos los índices $j$ por $e=\lfloor j/r\rfloor$. Para $0\le j<56000r$ cada celda tiene exactamente $r$ enteros. Si $br\le h$ y $X=j/r,\ Z=Y/r$, se deduce de (4)
$$
\begin{aligned}
 Z&\ge0,\qquad X+2Z\le120000,\\
 vX+(q-2p)Z&\le B(p,q,w),\qquad -wX+(q-2w)Z\le B(w,q,p),\\
 -(10+k)X-50Z&\le10000\ell-10b+1 .
\end{aligned}                                                        \tag{14}
$$
En la última desigualdad se utiliza $10/r\le1$. Ya no aparece el rango.

Fijados $b,k,\ell$, se elimina $Z$ comparando cada cota inferior con cada cota superior y conservando toda fila cuyo coeficiente de $Z$ es cero. Para una restricción resultante $aX\le c$ se impone
$$
 e\le\lfloor c/a\rfloor\quad(a>0),\qquad
 e\ge\lfloor(-c)/(-a)\rfloor\quad(a<0).
$$
Para $a=0,c<0$ el intervalo es vacío. Se intersecta con la banda correspondiente $[0,10000)$, $[10000,30000)$ o $[30000,56000)$. Las funciones `clip`, `keep`, `both`, `trim` y el lema `projected` hacen estas operaciones. La altura del intervalo es el techo del lado derecho de (5) dividido por $s$. Se omiten alturas no positivas y se añade la altura $300k-1000$ en cada banda completa si $b\le110000$.

Sea $g_b(e)$ el máximo de cero y las alturas que cubren $e$. Por construcción $\Gamma(h,j)\le g_b(e)$ si $br\le h$. La suma $A(b)=\sum_{e=0}^{55999}g_b(e)$ se calcula en `due` ordenando los intervalos por altura, omitiendo los contenidos en otro que ya tenga altura suficiente y separando recursivamente las dos partes no cubiertas. El lema `sumOK` sólo necesita que la altura cobrada en la parte central sea una cota de todas las alturas restantes. Por tanto
$$
                 br\le h\quad\Longrightarrow\quad F(h,D_*)\le r A(b).
$$
Definimos
$$
 b_0=0,\qquad b_{i+1}=182600-\lceil A(b_i)/3000\rceil .           \tag{15}
$$
Si fallara (13), de $b_ir\le h$ se deduciría $b_{i+1}r\le h$. En particular $b_{47}r\le h$. El valor exacto de $b_{47}$ es **180027**, contradicción.

La cuenta de (15) es única para todos los periodos y los rangos. Las restricciones de (5) dejan 431 ternas candidatas antes de proyectar. Por memoria se han partido las 47 iteraciones en seis evaluaciones consecutivas del núcleo de Lean, con finales $85641,105128,110787,122712,150097,180027$. El archivo `AlderExact.lean` usa `decide +kernel`. El código de Python reproduce el cálculo mediante eliminación de filas, barrido de intervalos y una segunda suma por niveles horizontales. La diferencia mínima $b_{i+1}-b_i$ es 532. Incluso redondeando los extremos derechos hacia fuera y ampliando una celda al final de cada banda, la versión auxiliar alcanza 181305 en 48 pasos. Esta última comparación no se utiliza en el teorema.

## 7. Consecuencias, límites y reproducción

Sin comprobaciones geométricas externas se obtiene ya, **por combinación de los teoremas de palabras**, la clasificación para todos los $r\ge2000$ y $t\ge1$,
$$
 \text{ausencia de palabra deficitaria}\quad\Longleftrightarrow\quad t\le9 .
$$
Para $t\le6$ se cita LV, para siete LXXXVI, para ocho esta nota, para nueve C y para $t\ge10$ la dirección negativa de LIII. Cada resultado trata su propio multiplicador o familia. La combinación es una deducción en papel por casos a partir de los teoremas ya comprobados por separado. En $500\le r<2000$ se mantiene la justificación geométrica auxiliar de XLIII para nueve. Esta nota elimina la dependencia de XLIX y mejora en 150 el rango suficiente para ocho. Sigue habiendo aritmética finita uniforme en C y CXXV.

El cambio a nueve requiere revisar las direcciones. Por ejemplo $(p,q,w)=(12,14,1)$ es neutra para nueve, con $u=13$, $v=2$ y $u-4v=5$. La cola constante que iguala el crecimiento de $K$ en ocho ya no absorbe esa diferencia. La condición $u-\beta v\le0$ en una cola similar exigiría $\beta\ge13/2$ en lugar de 4. Para $(14,13,1)$ se tiene $m=1$, $u=12$, $v=-1$, lo que bajo la misma exigencia de cola obligaría a aumentar 15 hasta al menos $12+\beta$. Se trata de limitaciones de esta elección de precio. La pregunta sobre los rangos inferiores y sobre $(12,10)$ queda abierta en la demostración puramente analítica. Las palabras de control de [CI](../../notes-21-103/notes/101-tres-precios-en-doce.md), reconstruidas en [los controles](../checks/limit.py), dan $E=0$ en un periodo de 122 capas para $(12,10)$ y $E=-1$ en los seis rangos cercanos incluidos en el programa. La igualdad de un ejemplo no certifica la cota para los demás periodos.

Desde `notes-125-127`, con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, ejecutar en un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 125 nota-125
cd nota-125
sha256sum --quiet -c SHA256SUMS
sh reproduce132.sh
~~~

Se incluyen 32 módulos Lean, 21 nuevos, con 94 consultas de axiomas. Seis resultados no usan axiomas, uno sólo usa `propext` y 87 usan `propext`, `Classical.choice` y `Quot.sound`. La recompilación limpia sólo abarca las dependencias de (1), con los lemas de contabilidad cíclica y el paso desde contactos. Se comprueban los archivos de salida de Lean y Python. Véanse [LVII](../../notes-21-103/notes/057-siete-150.md), [CXXIII](../../notes-119-124/notes/123-ocho-reserva-por-tramo.md) y [CXXIV](../../notes-119-124/notes/124-reservas-de-ocho-y-nueve.md) para el contexto. La reducción publicada entre grafos y palabras y los demás multiplicadores se citan por separado.
