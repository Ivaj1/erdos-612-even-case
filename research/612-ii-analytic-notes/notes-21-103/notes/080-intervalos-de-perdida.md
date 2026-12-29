# Erdős 612(ii) · Transporte por cuatro intervalos de pérdida

**Ivaj · Nota LXXX.** Asistencia de IA en investigación, exploración, formalización y redacción. Se utilizan las reducciones de LXIV, LXXI y LXXIV, la reserva de LXXVIII y los cuatro planos de LXXIX. Ninguna de las demostraciones siguientes necesita las comparaciones de perfiles de LXXV ni el inventario de certificados de v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 80`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 80 --export nota-80` y entre en `nota-80`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sea $t=9$. Consideremos una llegada en el semiplano superior, con máximo del saldo $H$ en el extremo y una ventana negativa disponible allí. Para el precio de entrada $j(A,B)$ de LXXVIII sea $b=2H-j(A,B)$ el presupuesto doble. Se demuestra en `Spume.extended` que si
$$
 \boxed{r\ge300,\qquad 100b\le33r-1000,} \tag{1}
$$
se paga **cualquier descenso posterior y su fracción del cruce**. La cota anterior era $100b\le19r-900$. No se restringe la longitud de los tramos, el orden de las devoluciones ni el número de cambios de patrón. El umbral 300 solo forma parte de esta condición suficiente. La demostración puramente analítica de la clasificación sigue abierta.

La dificultad al aumentar el presupuesto admisible reside en que el máximo puede quedar más lejos de la diagonal. En vez de valorar toda la distancia por la peor tasa posible, se acota la porción en que se pueden producir pérdidas. Los dos contactos de una ventana recortan por lados opuestos el intervalo de distancias donde cabe esa ventana. La suma de cuatro longitudes cobra las etapas que dejan pérdida y basta también en el cruce.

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
Para los pasos de la llegada se imponen los contactos de las ventanas de LXVII y las dos marcas, $(x,L)$ y $(R,z)$. El inicio es $(A,B)$ con $A\ge B$. Todo saldo parcial a partir de él, incluido el inicial cero, es a lo sumo el saldo final $H$. En `Lake.Below` el coste del camino y la cota de los saldos parciales son ambos $H$, y $N$ denota allí la suma de las partes negativas con signo cambiado. La ventana negativa disponible en el extremo no se incluye en la llegada.

Ponemos $E=2q-27$, $s=\alpha+\beta$, $D=x-L$, $v=-m$. Las parejas de una ventana dan
$$
 (q-p)x\le p(Er+9-p+L),\qquad (q-w)z\le w(Er+9-q+x).
$$
Para $m\le0$ se tiene $q\ge14$, $\alpha,\beta\ge2$ y $x\le p(r-1)$ por el contacto entero. Para $m<0$ se añaden
$$
 14\le q\le24,\qquad e=q-p-w=E+v,\quad F=Er+9-q,\qquad
 ex\le pF,\quad ez\le wF,\quad 2x\le15r. \tag{2}
$$
Toda ventana superior satisface $\alpha+m=p+2q-27\ge2$.

Una etapa toma una ventana de saldo $-v\le0$ y un camino de devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. La etapa completa tiene sus saldos parciales a lo sumo cero. La primera coordenada disminuye y la segunda aumenta. Si $k>0$, la caída de $D$ es al menos $ks/v$ por LXXI. Un descenso es una concatenación de etapas. En el cruce $R\le z$ el cargo doble es $2vD/(D+z-R)$ si $v>0$ y $v$ en otro caso. En el primer caso el denominador es $s$. Ambos lados del cruce pagan en total exactamente $2v$ en unidades dobles. Decir que un presupuesto financia el descenso significa que, para cualquier descenso de pérdida $K$ y cualquier cruce al final, el cargo doble es a lo sumo $b-2K$.


## 2. El nivel que se transporta

Por LXXIX podemos limitar el trabajo nuevo a
$$
 r\ge300,\qquad 19r-900<100b\le33r-1000.
$$
El parámetro $b$ se fija para todo el argumento, incluso después de gastar parte del presupuesto. Sean
$$
 \begin{aligned}
 c&=r+8,\qquad T=(160r-102b-1362)/12\ge (126r-348)/12,\\
 V&=\min\left(x+2L,\frac{68x+187L-9c}{77},\frac{17x+68L-5c}{22},
                      \frac{578x+3757L-280c}{858}\right),\\
 W&=(11x+13L-26r)/10,\qquad \widehat V=\max(V,W),\\
 \lambda(x)&=5+11\,\mathbf1_{x>6r},\qquad Q(x,h)=\int_x^{x+h}\lambda(u)\,du.
 \end{aligned} \tag{3}
$$
En Lean `Spume.raised` vale $60060\widehat V$, `debit5` vale $12Q$ y `level5` vale $12T$. El invariante para un tramo con saldo restante autorizado $h\ge0$ es
$$
 10(x+h)\le121r,\qquad \widehat V(x,L)-Q(x,h)\ge T. \tag{4}
$$
El quinto plano cubre el paso positivo $(15,12,1)$ sin exigir el mismo precio en la región interior. La constante del plano limita su intervención a la región exterior.

### Inicio

Tomemos el origen $(x,L)$ del primer paso de saldo no positivo, eventualmente la ventana posterior al máximo. Hasta ese punto el coste acumulado es $I$, con $0\le I\le H$. Como en LXXIX, se tienen $j\le7$, $x\le12(r-1)$, $S=x+L\le13r-15$, $U=2x+L\le25r-27$ y
$$
 S+14I\ge14r-58+j\quad\text{o}\quad U+25I\ge27r-64+j,
 \qquad
 \min\{U-12r+36,2U-33r+22,3U-50r+10\}\le13L. \tag{5}
$$
Poniendo $h=H-I$ y $2H=b+j$, se obtiene $10(x+h)\le121r$. También $x\le6L+6r-18$. En efecto, de lo contrario $L<x/6-r+3$ y cualquiera de las dos cotas inferiores de (5) con (1) obliga a $U\ge21r+14$. El mínimo sería su primer término, que da la contradicción. En la primera alternativa se sustituye $L=S-x$ y se usa $7x\le6S+6r-18$. En la segunda se sustituye $L=U-2x$ y se usa $13x\le6U+6r-18$. Todos los coeficientes de $x$ en los cuatro planos tras estas sustituciones son negativos. La cota que resulta, manteniendo también $x\le12(r-1)$, es $V\ge T+16h$. Las comparaciones lineales completas se encuentran en `Spume.reach`. Como $Q\le16h$, resulta (4).

### Pasos en la región de transporte

Para $10x\le121r$, $\widehat V\ge T$ y $L\le x$ se prueba
$$
 \widehat V(x,L)\le\widehat V(R,z)+\lambda(x)m. \tag{6}
$$
Al comparar el quinto plano con los cuatro primeros, $W>V$ fuerza $2x\ge21r$. Con la última desigualdad de (5) esto es imposible, por sustitución de cada uno de los tres términos del mínimo. Por tanto para todo paso de saldo no positivo, y también para $x\le6r$, se tiene $\widehat V=V$ en el origen y $x+2L\ge T$. Es `Spume.passive`. En el extremo final siempre basta usar $\widehat V\ge V$ en esos casos.

* **Ganancia exterior**, $x>6r$. Con $m\ge1$ se tiene $11\alpha-13\beta\le160m$ por las cotas de `Hill.low`, dadas en LXXIX. Para los coeficientes $a,l$ de cada uno de los cuatro planos se tiene $a\alpha-l\beta\le16m$ con esas mismas cotas, salvo dos ternas que se tratan por separado. La terna $(17,11,1)$ es imposible por $50p<121(p+w-11)$ de `Lake.line`. Para $(15,12,1)$ se tiene $4x>45r$ por esa misma desigualdad de parejas y $11(L-3)\le x-3r-3$ por el contacto derecho. De aquí $W$ domina al cuarto plano en el origen. Basta usar $W$ también como cota inferior en el extremo final. En esta dirección $11\alpha-13\beta=160$.
* **Ganancia interior**, $x\le6r$. Ahora basta $a\alpha-l\beta\le5m$. Para $q\ge14$ se usa $p,w\ge1$ y $m\ge1$, con la pareja derecha y $12(x+2L)\ge126r-348$ cuando $q=14,15$, $w\le2$, $p\le14$. Para $q\le13$ y $q<w$ bastan las cotas de `Hill.low`. Si $w\le q$ son imposibles los centros $q\le9$. Para $10\le q\le13$ se añade $p(27-2q)<6(p+w-q)$. Se sustituye en los cuatro planos, usando de nuevo la pareja derecha para $q=12,w\le3,p\le40$ y $q=13,w\le2,p\le26$. Las desigualdades lineales de ambos casos de ganancia están en `SpumeTopGain` y `SpumeSmall`.
* **Saldo cero**. Si $q+w\ge18$, entonces $2\beta\ge\alpha$ y ninguno de los cuatro planos baja. Para $q=14$ y $w\le3$ la pareja derecha fuerza $(14-w)z\le w(R+c)$ en el extremo final. Las tres rectas de cambio de plano son $11z=3(R+c)$, $6z=R+c$ y $13z=R+c$. Por tanto, en el extremo final se puede tomar un plano de razón $l/a\ge\alpha/\beta$, cuyo valor en el origen domina al mínimo. Para los tres casos restantes $(q,w)=(15,1),(15,2),(16,1)$ las parejas dan $14z\le R+3r+8$, $13z\le2(R+3r+7)$ y $15z\le R+5r+8$, respectivamente. Con $R\ge T/3-15$ son suficientes las razones $4,11/4,11/4$. Véase `Spume.quiet`.
* **Pérdida**. Si $v\ge2$, la cota $7(x+L)\le45(r-1)$ de LXXIX contradice $x+2L\ge T$, pues $L\le x$. Luego $v=1$. Aplicando (2) solo pueden quedar las siete ternas
$$
 (6,15,5),\ (7,15,4),\ (5,16,5),\ (6,16,4),\
 (7,16,3),\ (5,17,4),\ (4,18,4). \tag{7}
$$
En detalle, para $q\ge20$ basta $x+z\le6r$. Para $q=19$ sirve $12(x+z)\le7F$ y para $q=14$ sirve $2(x+z)\le12F$. En $15\le q\le18$ se sustituyen $w=26-q-p$, $e=2q-26$ en $ex\le pF$ y $e(x+2z)\le(p+2w)F$. La primera cota y $x\ge T/3$ excluyen los $p$ pequeños y la segunda junto con $z=L+\beta$ excluye los grandes. Para $q=15,p=5$ y $q=17,p=4$ se usa además $\beta x\le p(F+\beta+L)$ con $L\le x$. Son `Spume.forms` y `Spume.limits5`. Para (7), $6x\le35r$, $2\beta-\alpha\ge5$ y $s\ge19$. En $(R,z)$ el mínimo lo da el primer plano por $x+2L\ge T$ y la cota superior de $x$. El primer plano crece al menos 5 y $\lambda(x)=5$. Así concluye (6).

Para cualquier $m\le h$ se tiene $R\le x+m-2$ y
$$
 Q(R,h-m)\le Q(x,h)-\lambda(x)m.
$$
Para demostrarlo se traslada la integral de longitud $h-m$ hasta que termine en $x+h$. La función integrada es no decreciente. Comparar con la integral de longitud $h$ da la afirmación con ambos signos de $m$. Por (6) se transporta (4) con $h$ cambiado a $h-m$. Al llegar al máximo queda $h=0$. En cada etapa posterior se parte con $h=0$ y se termina con $h=k\ge0$. Es lícito restablecer $h=0$ porque $Q(x,k)\ge0$. Por ello (7) sigue siendo exigible en el primer paso de toda etapa de pérdida neta positiva y en todo cruce negativo. No se ha supuesto que los pasos interiores de las devoluciones tengan un mismo signo. Véanse `Spume.over5` y `Spume.delivered`.

## 3. Cuánta distancia puede costar dinero

En (7) se cumplen $\alpha\ge w$ y $\beta\ge p$. En las parejas
$$
 \alpha(L+\beta)\le w(x+F),\qquad \beta x\le p(L+F+\beta)
$$
se ponen $x=(x+2L+2D)/3$ y $L=(x+2L-D)/3$. El signo de ambos coeficientes permite usar $x+2L\ge T$ para obtener
$$
 \frac{(\alpha-w)T-3wF+3\alpha\beta}{\alpha+2w}
 \le D\le
 \frac{3p(F+\beta)-(\beta-p)T}{2\beta+p}. \tag{8}
$$
Los extremos siguientes se dan multiplicados por 100. Un intervalo con extremo derecho menor que el izquierdo se considera vacío.
$$
\begin{aligned}
 I_0&=[0,100r+50b],\\
 I_1&=[233r-340b-4600,\ 142r+131b+2000],\\
 I_2&=[301r-314b-4400,\ 216r+37b+700],\\
 I_3&=[464r-448b-6000,\ 314r+68b+1100].
\end{aligned} \tag{9}
$$
Por sustitución en (8), el segmento desde $100\max(0,D-s)$ hasta $100D$ está contenido en uno de ellos. El intervalo $I_1$ corresponde a $(6,16,4)$, $I_2$ a $(7,15,4)$ e $I_3$ a $(7,16,3)$. Los otros cuatro casos caben en $I_0$. Las constantes tienen en cuenta la sustracción de $100s$ en el extremo inferior y el término $9-q$ de $F$. `Spume.inBand` prueba las desigualdades directamente con las parejas enteras.

Sea $C(d)$ la suma, con multiplicidad, de las longitudes de $I_i$ por debajo de $100d$. Para $I_i=[l_i,h_i]$ el sumando es $[\min(h_i,100d)-l_i]_+$. Basta la siguiente estimación lineal por tramos,
$$
\begin{aligned}
 C(d)&\le 100r+50b+[-91r+471b+6600]_+\\
 &\hspace{9mm}+[-85r+351b+5100]_++[-150r+516b+7100]_+\le950b . \tag{10}
\end{aligned}
$$
Para comprobar el segundo paso basta hacerlo en $100b=19r-900$ y $100b=33r-1000$, por convexidad en $b$ tras restar $950b$. En cada extremo, las sustituciones reducen la comparación a desigualdades lineales en $r\ge300$. Véase `Spume.costBound`.

## 4. Compensación incluida la diagonal

Sean $d$ la diferencia actual y $b'$ el presupuesto doble que queda. Se conserva
$$
 C(d)\le950b'. \tag{11}
$$
En el máximo sirve (10). Cada etapa de pérdida neta cero disminuye la diferencia en sentido amplio. Si $k>0$, el primer paso tiene $v=1$ por (7), y de la integridad de la devolución se sigue $k=1$. La caída de la diferencia es al menos $s\ge19$. La inclusión de (9) muestra que uno de los sumandos baja al menos 1900 y ninguno aumenta. Por tanto (11) vale tras descontar $2k$ del presupuesto doble. Los solapamientos no permiten cobrar dos veces una porción ya recorrida, pues la diferencia no vuelve a crecer. La multiplicidad solo aumenta la cota inicial que ya se ha pagado en (10).

Si al final el cruce tiene $v\le0$, el cargo es no positivo y (11) garantiza $b'\ge0$. Si $v>0$, entonces $v=1$ y $0\le d\le s$. El intervalo que corresponde al cruce contiene desde 0 hasta $100d$. De aquí
$$
 \frac{2vd}{s}\le\frac{2d}{19}\le\frac{C(d)}{950}\le b'.
$$
El argumento se aplica al tramo de cada lado del cruce con su propio presupuesto. Esto prueba (1) por `Spume.bandPay`, `Spume.extended` y el ensamblaje ya demostrado de `Sea.relay`.

## 5. Alcance y reproducción

`Spume.residual5` deduce de una palabra cíclica hipotéticamente deficitaria para $r\ge300$ una llegada impagada tal que
$$
 33r-1000<100b<200r.
$$
También se conservan las restricciones de LXXVIII y las condiciones cuadráticas de LXXIX. Las llegadas restantes no se excluyen con este argumento. Por ejemplo, la familia de LXXVIII, sección 6, con $r=1000l$, $l\ge2$, tiene $b\ge808l-9$, muy por encima del umbral. Esta observación se refiere al alcance de la demostración. La familia no da un déficit cíclico conocido. Siguen pendientes los demás rangos y multiplicadores indicados en el índice.

Extraer la entrega en una carpeta vacía con Lean 4.37.1 y Python 3 en el PATH y ejecutar

~~~sh
sha256sum -c SHA256SUMS
sh reproduce87.sh
~~~

Se recompilan 314 módulos locales, 11 de ellos nuevos. Las 30 consultas de axiomas incluyen los 26 resultados nuevos y cuatro enlaces anteriores. Solo aparecen `propext`, `Classical.choice` y `Quot.sound`. Se mantienen los módulos de LXXVIII con la nueva reserva. Puede aparecer el mismo aviso de argumento sin uso en `PortPrice`. El programa `controls87.py` contrasta las fórmulas en ejemplos racionales y no interviene en la prueba de Lean. La reducción previa desde los grafos se cita por separado.
