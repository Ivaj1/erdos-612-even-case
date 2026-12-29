# Erdős 612(ii) · Presión desde ambos extremos del descenso

**Ivaj · Nota LXXV.** Asistencia de IA en investigación, exploración, programación, verificación y redacción. Se usan resultados de LXI–LXIX y LXXI–LXXIV. El inventario de certificados de la clasificación v30 no interviene.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 75`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 75 --export nota-75` y entre en `nota-75`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sea $t=9$, $r\ge16$. Para un máximo de los saldos parciales en una marca superior $(x,L)$ con $2x\le15r$, sea $b$ el presupuesto doble disponible. Se demuestra que, si
$$
 \boxed{b\ge r-9,\quad 80b\ge71r,\quad x+10L\ge12r,\quad
 9(x+10L-12r)\ge41(r-b),} \tag{1}
$$
entonces toda continuación por un descenso de LXXI y un cruce consume a lo sumo $b/2$, contando el cruce en la proporción de LXXIV. Valen cualesquiera longitud, mezclas y devoluciones compatibles con las ventanas de las etapas.

**La prueba de (1) es híbrida.** La parte geométrica es una inducción uniforme que se detalla a continuación. La última comparación de perfiles se hace con 17 iteraciones de funciones lineales por tramos y aritmética racional exacta. La comparación es común a todos los rangos y carece de datos de entrada. Se incluye un segundo control sobre las pendientes. En Lean se demuestra la implicación desde una condición explícita sobre los perfiles. La comparación externa no se presenta como verificación del núcleo de Lean.

Se resuelve así la dificultad que planteaba la familia entera de LXXIII. Se conserva la prueba de que los precios separados allí estudiados no funcionan. También se conserva la refutación en 30 del criterio relajado de LXXIV. En la sección 7 se demuestra además un criterio de tres niveles por desigualdades elementales, verificado íntegramente en Lean y sin la comparación de perfiles.

**Continúa abierta la demostración puramente analítica de la clasificación.** Los presupuestos de (1) no se han probado para todos los máximos alcanzables. El corolario sobre la familia de LXXIII cubre las continuaciones efectivas de esa entrada. Las dos obligaciones (13) de LXXIV para la relajación racional más amplia no se necesitan y no se afirman.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


## 2. Presupuesto, ventanas y etapas

Las marcas y las ventanas son las de LXXIV. En una ventana de anchuras $(L,x,y,z,R)$ se escriben $p,q,w$ para los tres excesos interiores. Así
$$
 x-R=\alpha=q-w,\qquad z-L=\beta=q-p,\qquad m=p+q+w-27.
$$
Un camino superior conserva $x\ge L$. Se divide en la llegada desde una marca $(A,B)$ al máximo del saldo $H$ en $(x,L)$ y el descenso desde allí, como en LXXI. El precio inicial entero de LXIV es $j(A,B)\le7$. Para la aplicación cíclica se toma $b=2H-j(A,B)$.

El descenso consta de etapas. Cada una empieza con $m=-v\le0$, seguida de una devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. Si $a$ es el descenso de la primera coordenada y $c$ el incremento de la segunda, entonces
$$
 a,c\ge0,\quad 10c\ge a,\quad
 va\ge k\alpha,\quad vc\ge k\beta,\quad
 v(10c-a)\ge k(10\beta-\alpha). \tag{2}
$$
Estas son las comparaciones de LXXI y LXXIV. La descomposición incorpora también los pasos de saldo 0 y 1 en cualquier orden.

El cruce va de una marca superior $(C,D)$ a una con $R\le z$. Se denotan por $\delta=C-D$ y $\epsilon=z-R$ las diferencias no negativas. En un cruce negativo el cargo simple es $(-m)\delta/(\delta+\epsilon)$. El denominador es positivo. Con $m\ge0$ el cargo es $-m/2$. Los dos sentidos pagan en total exactamente $-m$.

## 3. Dos coordenadas con sentido fijo

En lo que sigue
$$
 W=x+10L,\qquad D=x-L.
$$
La letra $D$ designa en esta sección la distancia a la diagonal en la coordenada diferencia. La primera coordenada $W$ aumenta en sentido amplio y $D$ disminuye en sentido amplio. Esta propiedad se exige al representar las etapas completas. Dentro de las devoluciones no se presupone.

Para una ventana negativa se tiene
$$
 p,w\ge1,\quad 14\le q\le24,\quad p+q+w\le26,\quad
 e=q-p-w=2q-27+v,\quad F=(2q-27)r+9-q.
$$
Las parejas implican $ex\le pF$ y $ez\le wF$, por (15) de LXXIV. En particular las únicas dos cotas de contacto que usaremos son
$$
 e(W+10D)\le11pF,\qquad e(W'+\alpha)\le(p+10w)F . \tag{3}
$$
Aquí $W'$ se mide al final de la parte de la etapa que se carga a la primera ventana.

Precisamente, por cada unidad de tiempo se ganan $g=10\beta-\alpha$ en $W$, se consumen $s=\alpha+\beta$ en $D$ y se incurre en pérdida $v$. Se cumplen $0<g<10s$. Una etapa con $k>0$ toma tiempo $k/v$ y se completa con un movimiento gratuito en los sentidos permitidos por (2). La segunda desigualdad de (3) vale porque $k/v\le1$ y al tiempo uno se tendría $W'=R+10z=x-\alpha+10z$. Una etapa con $k=0$ es toda gratuita. Un cruce negativo se representa hasta la diagonal tomando tiempo $\delta/(\delta+\epsilon)$, porque $s=\delta+\epsilon$. Los demás cruces se pueden reemplazar por un movimiento gratuito a la diagonal al buscar una cota superior.

Este procedimiento permite una concatenación arbitraria de movimientos de los dos tipos. Si falla la compensación, se obtiene un camino de pérdida total $\kappa>b/2$ que acaba en $D=0$. La demostración está en `SoundBasis` y `SoundWords`. La información de contacto de (3) se impone con la escala entera de la ventana original. Esto evita el aumento de escala de LXXIV.

## 4. Dos perfiles para un camino hipotético

Por (1) hay un racional $\theta$ con
$$
 0\le\theta\le1,\quad80\theta\le r,\quad
 W_0\ge12r+41\theta,\quad b\ge r-9\theta . \tag{4}
$$
Basta $\theta=\max(0,(r-b)/9)$. Sea $u\in[0,1]$ la pérdida ya consumida dividida por $\kappa$. Los movimientos gratuitos se hacen a $u$ constante. Buscamos funciones no negativas $G,T$ con $G(0)=T(1)=0$ tales que en cada corte
$$
 W\ge W_0+\kappa G(u),\qquad D\ge\kappa T(u). \tag{5}
$$
Se empieza con $G=T=0$. Para actualizar las cotas se pone $H=G+10T$ y
$$
 M(a,c)=\max\left(
 2\left(\frac{a(2q-27)}e-12\right),
 \frac2{71}\left(\frac{a(80(2q-27)+9-q)}e-1001-c\right)
 \right). \tag{6}
$$
Si un movimiento de la terna $(p,q,w)$ ocupa el intervalo $[i,j]$ de pérdida normalizada, necesariamente
$$
 H(i)\le M(11p,0),\qquad G(j)\le M(p+10w,\alpha). \tag{7}
$$

Para verlo, en cualquiera de las dos cotas (3) se obtiene
$$
 e(W_0+c+\kappa h)\le aF
$$
con $h=H(i)$ o $h=G(j)$. Sumando $r-80\theta$ veces la primera comparación y $\theta$ veces la segunda en sentido estricto contrario en (6), si $h>M(a,c)$ resultaría
$$
 e\big(12r+41\theta+\theta c+(r-9\theta)h/2\big)>
 a\big((2q-27)r+\theta(9-q)\big).
$$
El miembro izquierdo no excede $e(W_0+c+\kappa h)$ y el derecho es al menos $aF$, ya que $c\ge0$, $q>9$, $\theta\le1$. Esto es imposible. La demostración es válida también en los extremos $\theta=0$ y $80\theta=r$. Véanse `Sound.limitBase` y `Sound.flex`.

### 4.1. Actualización

Los perfiles mantienen $G$ no decreciente y $H$ no creciente. Por tanto cada terna de la sección 3 es candidata solo en un intervalo
$$
 I_{pqw}=\{u\in[0,1]: H(u)\le M(11p,0),\ G(u)\le M(p+10w,\alpha)\}.
$$
En efecto, si se utiliza entre $i$ y $j$, por (7) todo $[i,j]$ está contenido en él. Se definen
$$
 G_{\rm nuevo}(u)=\int_0^u\min_{pqw:\,z\in I_{pqw}}\frac{g}{v}\,dz,
 \qquad
 T_{\rm nuevo}(u)=\int_u^1\min_{pqw:\,z\in I_{pqw}}\frac{s}{v}\,dz. \tag{8}
$$
Son integrales de funciones escalonadas. No se asigna peso a los extremos aislados. Un intervalo abierto sin candidatos ya sería una contradicción. En las 17 actualizaciones empleadas siempre hay candidatos en el interior de cada pieza. Como $g<10s$, el perfil $G_{\rm nuevo}+10T_{\rm nuevo}$ vuelve a ser no creciente.

Cada mínimo integra una cota inferior sobre un movimiento de pérdida positiva. Los movimientos gratuitos solo mejoran el resultado. Sumando desde el origen para $G$ y desde el final para $T$ se prueba (5) en todos los cortes. En particular no se cobran de nuevo las devoluciones ni el cruce al cambiar de perfil. El punto decisivo es que las dos desigualdades de (7) se aplican al **mismo** movimiento y deben dejar un intervalo común.

`Sound.improve` demuestra esta inducción directamente con desigualdades entre extremos. El predicado `Next` cuantifica sobre $i,j$ y una duración normalizada $\tau$ con $j-i=v\tau$. Pide que, bajo (7), se tenga
$$
 G_{\rm nuevo}(j)-G_{\rm nuevo}(i)\le g\tau,\qquad
 T_{\rm nuevo}(i)-T_{\rm nuevo}(j)\le s\tau .
$$
Por tanto se admiten también perfiles menos precisos que (8), siempre que satisfagan estas desigualdades.
## 5. Comparación aritmética y conclusión

La comparación finita utilizada es
$$
 \frac{15884}{1000}<T_{17}(0)<\frac{15885}{1000}.
$$
Aquí el subíndice indica el número de aplicaciones de (8). El programa `controls82.py` calcula los intervalos por intersección exacta con las rectas de los perfiles. Ordena los extremos, toma los dos mínimos por separado sobre cada intervalo abierto y suma las longitudes multiplicadas por las pendientes. No se discretizan $u$ ni $r$. Son 286 ternas posibles antes de aplicar (7). No se recorren las palabras, los rangos ni las ternas de una certificación externa.

Por separado, `slope_check` comprueba cada paso sin invocar la construcción de intervalos. Si una pendiente nueva fuera demasiado alta para una terna, corta esa pieza con cada pieza antigua y comprueba, por las dos desigualdades lineales de (7), que la intersección admisible no contiene ningún intervalo de longitud positiva. Se verifican continuidad, signos y extremos en cada actualización. Las comprobaciones usan racionales de la biblioteca estándar de Python. La última razón exacta figura en `examples82.txt`.

En Lean la premisa `Sound.checkpoint2` pide un perfil obtenido por estas desigualdades con $5T(0)\ge79$. Por (5) y (4) esto obliga
$$
 x-L\ge\frac{79}{5}\kappa>\frac{79}{10}(r-9\theta).
$$
Pero $2x\le15r$ y $W_0\ge12r+41\theta$ dan
$$
 10(x-L)=11x-W_0\le \frac{141}{2}r-41\theta\le79(r-9\theta).
$$
La última desigualdad se reduce a $17r\ge1340\theta$, consecuencia de $r\ge80\theta$. La contradicción prueba (1). Véanse `Sound.startBound`, `Sound.upper` y `Sound.near`.

## 6. La familia de LXXIII

Para $r=2h\ge80$, la llegada estudiada allí va desde $(26h-9,2h-1)$ a $(14h+1,h+4)$ y tiene saldo máximo $h-1$. En el máximo,
$$
 W_0=12r+41,\qquad x-L=\frac{13r-6}{2},
 \qquad 2x\le15r.
$$
Se puede usar $b=r-9$, menor o igual que $2(h-1)-j(26h-9,2h-1)$. Luego se paga todo descenso con su cargo de cruce. Incluso basta en este ejemplo $T(0)>1034/71$, pues
$$
 \frac{13r-6}{r-9}\le\frac{1034}{71}.
$$
Esta conclusión se formaliza en `Sound.family` junto con `Sound.partOne`. No afirma que los cortes de la llegada puedan integrarse con cualquier continuación en una palabra cíclica. Se han acotado las continuaciones en el modelo de ventanas, que contiene las que provienen de palabras.

## 7. Un criterio de tres niveles sin perfiles externos

Esta sección vuelve a $U=x+4L$, manteniendo $D=x-L$, y exige al inicio
$$
 r\le L\le x,\qquad 2x\le15r,\qquad 9r\le U. \tag{9}
$$
La región es persistente por (14) de LXXIV. Se definen
$$
 Z=[2(3r+x)-13L+14]_+,\qquad J=104U-5Z.
$$
Cada una de las tres condiciones siguientes basta para pagar la continuación con presupuesto doble $b$.

* Primer nivel. $2D\le7b$.
* Segundo nivel. $2D\le10b$ y $350r-920\le28U+105b$.
* Tercer nivel. $2D\le19b$ y $104(83r-223)\le5J+4160b$.

### 7.1. Comparaciones locales

En una ventana negativa de la región, se tienen $w\ge2$ y
$$
 \begin{aligned}
  s&\ge7v,\qquad 2(4\beta-\alpha)\ge15v,\\
  s<10v&\ \Longrightarrow\ 14U+15D\le175r-460,\\
  s<19v&\ \Longrightarrow\ 5U+8D\le83r-223 .
 \end{aligned} \tag{10}
$$
Se dan los cálculos para reproducir las separaciones. Con $\lambda=F/e$ valen $x\le p\lambda$, $L\le w\lambda-\beta$. Como $z=L+\beta\ge r$ y $F<er$, se requiere $w\ge2$.

Si $s<7v$, las cotas sobre $p+w$ para $q=14,15,16,17,18,\ge19$ son $10,8,7,5,4,3$. Se usa $U\le5(x+L)/2$ excepto en 16. Para 16 y $p\le3$ se usa $U\le5p\lambda$, y si $p\ge4$, $U\le16\lambda-4\beta$. En todos los casos se contradice (9).

Para el crecimiento de $U$, cuando $q=14$ quedan excluidos $p\ge10$ y $p+w\le11$. En el primer caso se usa $p+4w\le18$ y $e\ge2$. En el segundo se usa $p\le5$ o bien $p+4w\le26$, con $e\ge3$. Cuando $q=15$, la cota $p+w\le8$ es incompatible con (9). Para $p+w=9$ y $p\ge6$ se tiene $p+4w\le18$ y $e\ge6$, de nuevo imposible. En las posibilidades restantes la afirmación es lineal en $p,q,w$. Para $q\ge16$ se usa además $s\ge7v$.

Si $s<10v$, se usa $14U+15D=29x+41L\le35(x+L)$ con las cotas sobre $p+w$ de la demostración de (17) de LXXIV. Si $s<19v$, la comparación es la de (20) de LXXIV, ahora sin sus hipótesis adicionales. En 16 basta $13p+12w\le115$, $e\ge7$ y $\beta\ge9$, lo que da $13x+12L\le115(5r-7)/7-108\le83r-223$. El resto se sigue de las mismas cotas para $q=14,15,17,18$ o $q\ge19$. Véanse `Sea.seven`, `Sea.cheap`, `Sea.surge` y `Sea.surface83`.

### 7.2. El cambio entre niveles

Con (2) y (14) de LXXIV, los descensos de $D$ y aumentos de $U$ de una etapa con $k>0$ son por lo menos $ks/v$ y $k(4\beta-\alpha)/v$. Si $k=0$ ambas variaciones conservan sus sentidos. De aquí el primer nivel por suma, incluyendo la proporción del cruce.

En el segundo nivel, mientras $s\ge10v$, se conservan las dos desigualdades reemplazando $b$ por $b-2k$. Ante el primer $s<10v$ se tiene ya $2D\le7b$ por (10) y la segunda condición del nivel. Se pasa al primer nivel antes de cobrar esa etapa.

En el tercero, mientras $s\ge19v$ y $k>0$ se obtiene $\Delta J\ge1664k$. En efecto $4\beta-\alpha\ge16v$ salvo para $(9,15,2)$, pues $w\ge2$. En esa excepción $v=k=1$, $\Delta U\ge11$ y la pareja derecha da $2(3r+x)-13L\ge90$. Como $x$ desciende al menos 13 y $L$ aumenta al menos 6, $Z$ disminuye al menos 104. Por tanto $\Delta J\ge104\cdot11+5\cdot104=1664$. Para $k=0$ basta la monotonía de $J$.

Se conservan así ambas condiciones del tercer nivel hasta el primer $s<19v$. Entonces $5U+8D\le83r-223\le5U+40b$, luego $2D\le10b$. Además $U\ge9r$ implica $350r-920\le28U+105b$. Esto da las dos condiciones del segundo nivel. El cruce se trata en el nivel que corresponda a su primera ventana, con la misma transición si es necesaria. La inducción se verifica en `Sea.relay`, `Sea.widePay`, `Sea.midPay` y `Sea.sweep`. Para esta sección no se necesita `Sound.checkpoint2`.

## 8. Alcance y reproducción

La conclusión `Sound.outside` usa la comparación de perfiles y la reducción desde la palabra para $r\ge26$. Si hubiera déficit en la palabra, tendría que existir una llegada a un máximo con ventana negativa disponible, presupuesto doble $2H-j(A,B)$ y continuación impagada fuera de todas las regiones de esta nota y de las secciones 8 y 9 de LXXIV. Esta es una condición necesaria en el modelo auxiliar. Para $16\le r<26$ valen los criterios de descenso indicados, pero no se aplica aquí el nuevo ensamblaje completo con la palabra de LXXIV.

Queda por demostrar que cada llegada que falta tiene suficiente presupuesto para su continuación, o bien que el pago conjunto alrededor del ciclo impide todo déficit incluso si falla el reparto en un flanco. Siguen pendientes los demás rangos y multiplicadores no demostrados analíticamente en el índice, entre ellos la excepción $(12,10)$. Las pruebas no invocan monotonía entre multiplicadores.

El paquete incluye 226 dependencias de LXXIV y 14 módulos nuevos. Se comprueba con Lean 4.37.1 sin Mathlib y Python 3 con las aserciones habilitadas. Las 43 consultas de axiomas sobre los teoremas nuevos devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. La prueba aritmética de la sección 5 queda fuera de Lean. Para reproducir desde una carpeta vacía, extraer el paquete y ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce82.sh
```
