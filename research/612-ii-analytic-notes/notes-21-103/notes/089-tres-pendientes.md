# Erdős 612(ii) · Tres pendientes para la diferencia de anchuras

**Ivaj · Nota LXXXIX.** Asistencia de IA en investigación, experimentación, programación, verificación y exposición. Se utilizan la equivalencia de Ivaj, las notas LXXI, LXXIV, LXXVIII, LXXXIII y LXXXV y la notación de LXXXVIII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 89`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 89 --export nota-89` y entre en `nota-89`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $t=9$, $r\ge16$, $(x,L)$ una marca superior con $L\le x$, $2x\le15r$ y $b$ el presupuesto doble. Sean $h=b/2$ en las mismas unidades que las anchuras, $W=x+G_r(L)$, $D=x-L$, $U=x+4L$. Suponemos $W\ge14r$.

**Teorema.** Cualquiera de las condiciones siguientes paga todo descenso y su parte del cruce.
$$
\begin{aligned}
 & h\ge 6r/19, \tag{1}\\
 & D\le10h, \tag{2}\\
 & U+11h\ge117r/8,\qquad
 \min\left(\frac{D+r/60}{11},\frac{D+3r/4}{19}\right)\le h. \tag{3}
\end{aligned}
$$
La segunda condición ya era conocida. La novedad consiste en que el contacto que permitiría una pérdida demasiado lenta obliga a cambiar de pendiente o a conservar un margen que paga esa misma pérdida. Las tres pendientes se usan en orden, para mezclas y devoluciones arbitrarias. `Rung.full`, `Rung.highPay`, `Rung.midPay` y `Rung.paid` no requieren ninguna hipótesis computacional externa. En particular no se utiliza la evaluación de la recurrencia de LXXXVIII.

La sección 5 da una familia de llegadas que cumple (3), incumple (1) y (2) y escapa también a varias condiciones previas. Sigue pendiente demostrar que cada llegada recibe presupuesto suficiente para sus continuaciones.

## 2. Modelo y resultados anteriores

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
 ex\le pF,\quad ez\le wF,\quad 2x\le15r.
$$
Toda ventana superior satisface $\alpha+m=p+2q-27\ge2$.

Una etapa toma una ventana de saldo $-v\le0$ y un camino de devolución de saldo $u$, $0\le u\le v$, con todas sus sumas parciales a lo sumo $u$. La pérdida neta es $k=v-u$. La etapa completa tiene sus saldos parciales a lo sumo cero. La primera coordenada disminuye y la segunda aumenta. Si $k>0$, la caída de $D$ es al menos $ks/v$ por LXXI. Un descenso es una concatenación de etapas. En el cruce $R\le z$ el cargo doble es $2vD/(D+z-R)$ si $v>0$ y $v$ en otro caso. En el primer caso el denominador es $s$. Ambos lados del cruce pagan en total exactamente $2v$ en unidades dobles. Decir que un presupuesto financia el descenso significa que, para cualquier descenso de pérdida $K$ y cualquier cruce al final, el cargo doble es a lo sumo $b-2K$.


Recordemos la definición de $G_r(L)=\min_i(\rho_i L+c_i r)$. Se muestran las pendientes, las ordenadas y los puntos de cambio, en orden creciente de $L/r$,
$$
\begin{aligned}
 \rho&=(17/2,13/2,5,17/4,4,11/4,2,3/2),\\
 c&=(0,1,2,41/16,45/16,75/16,103/16,135/16),\\
 l&=(0,1/2,2/3,3/4,1,3/2,7/3,4).
\end{aligned}
$$

Usamos de LXXXV que en la región $W\ge14r,\ 2x\le15r$ toda etapa mantiene la región, con incremento de $W$ al menos $7k/2$. Llamemos lenta a una primera ventana negativa con $s<19v$. En esta región $s\ge10v$ y para una ventana lenta se cumple una de las alternativas
$$
 q=14,\quad p+w=12,\quad v=1,\quad s=16,
 \qquad\text{o}\qquad
 15\le q\le19,\quad p+w=25-q,\quad v=2,\quad s=3q-25. \tag{4}
$$
Son `Crest.keep` y `Crest.fast`. En toda etapa $D$ no aumenta. Si $k>0$ entonces $v>0$ y la caída de $D$ es al menos $ks/v$. La etapa de pérdida neta cero puede contener ventanas de ambos signos.

## 3. Dos cotas de entrada

Del plano de pendiente cuatro se sigue $U\ge179r/16$. Del de pendiente $11/4$ obtenemos $4x+11L\ge149r/4$. Vamos a usar la consecuencia de las dos cotas de contacto
$$
 E'(a x+c z)\le N F,\qquad 0\le E'\le e,\quad a,c\ge0,\quad ap+cw\le N. \tag{5}
$$
Aquí $F=(2q-27)r+9-q$ y $e=q-p-w$. Como $z=L+\beta$ con $\beta>0$, cabe sustituir $z$ por $L$.

**Incremento de la reserva.** En toda ventana negativa
$$
 4\beta-\alpha\ge11v . \tag{6}
$$
Si $s\ge19v$ esto se deduce de `Cove.fast`, pues la región cumple `Cove.door` por los planos de $W$. Si $q=14$ en (4), $p\ge9$ daría $2U\le21F$, imposible. Si $q=15$, $p\ge7$ daría $5(4x+11L)\le61F$, también imposible. Si $q=16$, $p\ge8$ daría $7U\le12F$. Al sustituir los límites restantes en $4\beta-\alpha=3q-4p+w$ se obtiene (6). Para $q\ge17$ basta $p\le24-q$ en (4). Por el transporte `Cove.raiseBy` y `Cove.pass`, el incremento de $U$ en la etapa completa es al menos $11k$, incluido $k=0$. Así, cuando $h$ pasa a $h-k$, se conserva
$$
 U+11h\ge117r/8. \tag{7}
$$

**Anchura de la primera pérdida.** Si hay una ventana negativa posible, se tiene
$$
 D\le21r/4. \tag{8}
$$
Para $q=14,15,16,17$ los mínimos de $e$ son $2,4,6,8$. En $q=15,16,17$ se excluyen respectivamente $p\ge10,9,8$ por (5) para $U$ con $N=14,13,12$. Si $q=15,p=9$, entonces $w\le2$, $L\le3r/2$ y la pareja izquierda da $6x\le9(3r+L)$, de donde $D\le21r/4$. Si $q=16,p=8$ da $D\le5r+1$. Para $q=14$ se usa $2x\le11F$. En los otros casos hasta $q=18$ se emplean $E'x\le NF$ con $(E',N)=(4,8),(6,7),(8,7),(10,7)$ respectivamente desde $q=15$. Para $q\ge19$ basta $x\le6r$. Estas últimas cotas implican (8) al combinarse con $5x-4D=U\ge179r/16$. Las dos estimaciones están formalizadas en `RungGain` y `RungReach`.

## 4. Cambios de pendiente y cruce

Supongamos (7). Usaremos las condiciones
$$
 M:\ D+r/60\le11h,\qquad P:\ D+3r/4\le19h .
$$
En una etapa de pérdida neta cero se conservan ambas si se tenían. En una etapa con $k>0$ la condición de pendiente $1/n$ se conserva si $s\ge nv$, por la caída de $D$.

**Desde $M$.** Si $s<11v$, (4) obliga a $q=15,\ p+w=10$. Si $D>10h$, de $M$ se sigue $D>r/6$. Para $p\le5$ se tiene $x\le3r-6$ y
$$
 21x+29L=50x-29D< (585/4)r .
$$
Para $p\ge6$ se obtiene $5(21x+29L)\le242(3r-6)$ por (5), con la misma conclusión. El lado izquierdo de la primera comparación es $10U+11D$, que por (7) y $D>10h$ debería superar $(585/4)r$. Por tanto se cumple (2) y podemos pagar todo lo que queda con la pendiente $1/10$.

**Desde $P$.** Para $s<19v$, si no vale $M$, se cumple $D>119r/120$ y afirmamos
$$
 D+3r/4+19v-s\le19h. \tag{9}
$$
Basta por (7) demostrar
$$
 30x+65L=19U+11D\le (2157/8)r-11(19v-s). \tag{10}
$$
Partimos de (4). Para los centros de 14 a 19 separamos los casos de $p$ pequeño mediante los límites respectivos $6,5,5,4,4,4$. Si $p$ supera su límite, (5) da
$$
 (q-p-w)(30x+65L)\le (30p+65w)F,
$$
con $30p+65w$ a lo sumo $535,440,375,345,280,215$ respectivamente. Sustituyendo $F$ y $s$ se obtiene (10) desde $r=16$. Para los pequeños usamos $30x+65L=95x-65D$ y $ex\le pF$ junto con la cota inferior de $D$. En $q=16,p=5$ usamos además $11x\le5(5r+4+L)$, es decir $6x\le25r+20-5D$. El lema `Rung.change` comprueba estas desigualdades enteras.

Puesto que $0<k\le v$, el sobrecoste real en la etapa es a lo sumo
$$
 19k-(D-D')\le (19v-s)k/v\le19v-s .
$$
Así (9) conserva $P$ con el presupuesto reducido. Si se cumple $M$ al comienzo cambiamos de pendiente en ese mismo punto y ya hemos demostrado el pago de la continuación.

**Cruce.** En el cruce negativo $0\le D\le s$. Cuando $s\ge nv$ y $D\le nh$ basta $vD/s\le h$. En otro caso se usa el cambio de pendiente anterior en el origen del cruce, o (9). Esta última basta porque
$$
 19vD/s=D+(19v-s)D/s\le D+19v-s\le19h.
$$
En Lean se aplica `Sea.finishBill` en esta última situación con $n=10$ para $q\le16$ y $n=13$ para $q>16$, usando (4), $D\le s$, (9) y $r\ge16$. Para saldo no negativo basta $h\ge0$. `Sea.relay` enlaza las etapas y el cruce. Ninguna devolución se vuelve a cargar al pasar de una pendiente a otra.

Finalmente, si se cumple (1), en la primera etapa con pérdida neta positiva o en el cruce negativo se tienen (7) y $P$ por $U\ge179r/16$ y (8). En efecto $179/16+66/19\ge117/8$ y $21/4+3/4=6$. Las etapas anteriores mantienen la región y el presupuesto y se admite también una cadena sin pérdida. Esto prueba (1).

## 5. Una llegada fuera de las condiciones anteriores

En la banda de entrada $27r-32\le2A+B\le27r-9$ y $B\le2r-6$, el precio de LXXVIII es exactamente siete. En efecto la reserva es $r-3-B/2$ y
$$
 3<\nu=\frac{A+B/2-3r+9}{3r-1}<4,\qquad
 j(A,B)=\lfloor\nu\rfloor-\lfloor-\nu\rfloor=7.
$$
Es `Rung.price`. Para $r=1000k$, $k\ge100$, partimos de $(13133k-12,734k-1)$ y usamos sucesivamente
$$
 (14,13,1)^{314k-1}\ (11,15,1)^{23k}\ (12,14,1)^{80k}\
 (11,15,1)^{19k}\ (10,16,1)^{12k}\ (10,15,2)^{96k}.
$$
Los extremos de los tramos, en unidades de $k$, son
$$
 (9365,420),\ (9043,512),\ (8003,672),\
 (7737,748),\ (7557,820),\ (6309,1300).
$$
El primer tramo suma $314k-1$ y los demás son neutros. Desde la última marca se admite $(9,15,2)$. En los tramos de centro al menos 14 se comprueban las dos desigualdades
$$
 (q-p)\lceil x/p\rceil\le F+z,\qquad
 (q-w)\lceil z/w\rceil\le F+x
$$
junto con las marcas, como en LXVII. Para comprobar un tramo hacia atrás desde $(x_0,L_0)$ se sustituye $x=x_0+\alpha i,\ z=L_0-\beta(i-1)$ para cada índice $i$ de uno a su longitud. En el primer tramo se emplean directamente las tres condiciones de contacto del modelo con índices $\lceil x/14\rceil,\lceil y/13\rceil,z$. La comprobación simbólica está en `Rung.arrival`.

En este caso $\nu=7/2$, $b=628k-9$, $W=28643k/2$, $D=5009k$ y $U=11509k$. Se cumple $19b<12r$ y $D>5b$, mientras que
$$
 8U+44b-117r=2704k-396,\qquad 38b-4D-3r=828k-342.
$$
Por tanto se aplica (3). Las condiciones `Quay.tested`, `Sound.shielded`, `Crest.ready` y `Stair.zone` fallan en la llegada. El incumplimiento de la última es independiente del cálculo externo de LXXXVIII, pues $2000b<1279r$. Las pruebas son `Rung.gap`, `Rung.amount` y `Rung.compare`. No se afirma que la llegada se pueda completar a una palabra periódica. Las condiciones de contacto laterales de cada ventana solo cuentan al vecino central.

## 6. Alcance y reproducción

Para $r\ge26$ se deduce por el ensamblaje cíclico de LXXIV y LXXVIII que un déficit en una palabra requeriría una llegada con ventana negativa admisible que no pasa las pruebas de LXXXV ni las tres de esta nota. Para $r\ge300$ se pueden retener a la vez todas las restricciones de `Crest.residual`, entre otras $33r-1000<100b<200r$, la cota de entrada de LXXVIII y las restricciones cuadráticas de LXXIX. Las dos conclusiones están en `Rung.remained` y `Rung.residual`. No se impone el test híbrido de LXXXVIII en ninguna de las dos pruebas. El intervalo $16\le r\le25$ queda incluido en el transporte local, sin la deducción cíclica recién indicada.

Falta controlar las llegadas con $W<14r$ y las de mayor $W$ con presupuesto insuficiente para las condiciones suficientes. No se concluye la clasificación analítica de $t=9$ ni se transfieren las constantes a otros multiplicadores.

Con Lean 4.37.1 y Python 3 con las aserciones habilitadas, extraer el archivo en una carpeta vacía y ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls96.py
sh reproduce96.sh
~~~

El guion reproduce los 400 módulos y la auditoría. Para esta revisión se recompilaron los nueve módulos nuevos en una carpeta temporal con las otras 391 dependencias ya compiladas y sus fuentes verificadas por huellas contra LXXXVIII. Las 26 consultas de axiomas, 21 nuevas y cinco de enlace, usan solo `propext`, `Classical.choice` y `Quot.sound`. El programa independiente comprueba los ejemplos $k=100,103$. No interviene en la prueba de Lean. El ajuste inicial de parámetros y la elección de la familia se guiaron por exploración numérica.
