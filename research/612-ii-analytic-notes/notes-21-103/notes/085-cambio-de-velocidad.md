# Erdős 612(ii) · Cambio de velocidad en el descenso

**Ivaj · Nota LXXXV.** Asistencia de IA en investigación, exploración, formalización y redacción. Se usan el reparto del cruce de LXXIV, la reserva de LXXVIII y la función de ocho pendientes de LXXXIII.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 85`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 85 --export nota-85` y entre en `nota-85`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $t=9$, $r\ge16$, $b$ el presupuesto doble y $h=b/2$. Escribimos $D=x-L$, $W=x+G_r(L)$ en una marca superior. Supongamos
$$
 2x\le15r,\qquad W\ge14r.
$$
Basta una cualquiera de las siguientes tres condiciones para pagar **cualquier descenso y la parte correspondiente del cruce**.

1. $D\le10h$.
2. $D\le19h$ y
$$
 W+\frac{115}{3}h-\frac{11}{6}D
 \ \ge\ \frac{103}{16}r+\frac{3M}{7}(r-1),\qquad
 M=\begin{cases}25& W\ge15r,\\30& W<15r.\end{cases} \tag{1}
$$
3. $D\le19h$ y $W>757r/48-24$.

Las desigualdades son suficientes. La demostración es directa y está formalizada en Lean. No requiere la comparación racional externa de LXXXIV. No se presupone que los primeros pasos negativos de las etapas sean del mismo tipo. El coeficiente $115/3$ permite cambiar de estimación **una sola vez** sin imponer nada sobre la mezcla posterior. No se obtiene aquí la clasificación completa.

## 2. Notación y enlace con las palabras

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


Recordemos la definición de $G_r(L)=\min_i(\rho_i L+c_i r)$. Se muestran las pendientes, las ordenadas y los puntos de cambio, en orden creciente de $L/r$,
$$
\begin{aligned}
 \rho&=(17/2,13/2,5,17/4,4,11/4,2,3/2),\\
 c&=(0,1,2,41/16,45/16,75/16,103/16,135/16),\\
 l&=(0,1/2,2/3,3/4,1,3/2,7/3,4).
\end{aligned}
$$

En particular $W\le x+2L+103r/16$, $W\le x+11L/4+75r/16$ y $W\le x+4L+45r/16$. LXXXIII da para cada etapa de pérdida $k$ las relaciones
$$
 W'\ge W+\tfrac72 k,\qquad D'\le D,\qquad x'\le x.
$$
Cuando $k>0$ también se tiene $D-D'\ge ak$ para $a=(2q-p-w)/v$ de la primera ventana. Si $k=0$ no se divide por $v$. Usaremos la palabra velocidad para el cociente $a$ cuando $v>0$.

## 3. Restricciones sobre la primera ventana negativa

Por $x\ge L$, si $x+z\le5r$ tendríamos $x+2L\le15r/2$, ya que $L\le z$. Con la primera cota de $W$ se obtendría $W\le223r/16<14r$. Así $x+z>5r$. Usando (2),
$$
 5(q-p-w)<(p+w)(2q-27).
$$
Para $q\ge19$ esto obliga a $p+w\ge6$. Con $q+p+w\le26$ resulta $q\le20$. Para $14\le q\le18$ la misma desigualdad da, respectivamente, $p+w\ge12,10,9,8,7$. De aquí $v\le2$. Si $v=1$, entonces $a=1+3(q-9)\ge16$. Si $v=2$, se tiene $15\le q\le19$ y $a=1+3(q-9)/2\ge10$. Por tanto
$$
 a\ge10,\qquad
 a<19\Longrightarrow
 (q,p+w)=(14,12)\ \text{o bien}\ 15\le q\le19,\quad p+w=25-q.
$$

En estos seis casos de velocidad inferior a 19 se cumple
$$
 7x\le M(r-1),\qquad W\le757r/48-24. \tag{3}
$$

Para verificar la primera parte, se leen las entradas en orden de $q=14,\ldots,19$. Para $M=30$ se toman los umbrales de $p$
$$
 (8,7,6,5,5,5)
$$
y para $M=25$ se toman $(7,5,5,4,4,4)$. Si $p$ no supera el umbral $P$, basta $x\le PF/e$ con $F,e$ de (2). En caso contrario, para $s=p+w$, se tiene
$$
 W\le x+\rho L+c_\rho r
 \le\big(\rho s-(\rho-1)(P+1)\big)F/e-\rho(q-p)+c_\rho r.
$$
Se usan en el primer caso las pendientes $(2,2,4,11/4,2,2)$ y en el segundo $(2,2,11/4,2,2,2)$ con sus ordenadas del mínimo anterior. Al sustituir $p\le s-1$ la expresión es estrictamente inferior a $14r$ o $15r$, respectivamente, o bien $P+1>s-1$. Las dos sustituciones se verifican en `Crest.lower` y `Crest.higher`.

Para la segunda parte de (3), $x+2L\le 3(x+z-q+p)/2$ puesto que $L\le x$. Salvo para $q=16$, se sustituye $x+z\le sF/e$ y $q-p\ge q-s+1$ en esta desigualdad y se suma $103r/16$. Para $q=16$, si $p\le4$ se usa $x+2L\le3x\le12F/7$. Si $p\ge5$, se usa $x+2L\le13F/7-2(q-p)$ porque $p+2w\le13$. En particular, el coeficiente $757/48$ resulta para $q=17$ de $103/16+3\cdot8\cdot7/(2\cdot9)$.

## 4. Cancelación al cambiar de estimación

Con $D\le10h$, cada etapa descuenta $k$ de $h$ y disminuye $D$ por lo menos en $10k$. En el cruce negativo el gasto es $D/a\le h$ en unidades simples y en el cruce de saldo no negativo basta $h\ge0$. Esto demuestra el primer criterio. Para el tercero, (3) excluye la primera ventana lenta de cualquier etapa de pérdida positiva, así como un cruce negativo lento. En ese caso se usa 19 en lugar de 10.

En el segundo criterio se fija $M$ al inicio. Si se eligió 25, el valor de $W$ continúa siendo al menos $15r$. Hasta la primera etapa de pérdida positiva iniciada por una ventana lenta se preservan $D\le19h$ y (1). En efecto, el incremento del lado izquierdo de (1) es al menos
$$
 \left(\tfrac72-\tfrac{115}3+\tfrac{11}6\,19\right)k=0.
$$
Esto incluye etapas de pérdida nula, aunque sus saldos parciales sean negativos. Si aparece una primera ventana lenta con pérdida positiva, en su entrada
$$
 W+2D\le 3x+103r/16\le \tfrac{103}{16}r+\tfrac{3M}{7}(r-1).
$$
Al comparar con (1) se deduce $D\le10h$. El primer criterio paga toda la continuación, incluida esa etapa. Si antes de toda etapa de este tipo llega un cruce lento, se razona igual. Un cruce rápido se paga directamente con $D\le19h$. Ninguna parte del saldo se consume dos veces.

## 5. Control con contactos enteros

Para $r=1000n$, $n\ge4$, se verifica la siguiente llegada de ventanas en el modelo auxiliar, con inicio $(13094n-12,812n-1)$,
$$
 (14,13,1)^{307n-1}(11,15,1)^{70n}
 (10,16,2)^{40n}(10,15,2)^{90n}.
$$
Termina en $(6700n,1475n)$ con máximo $H=347n-1$ y admite la ventana negativa $(9,15,2)$. El precio de entrada de LXXVIII da $694n-9\le b\le694n-2$. Aquí $W=1233r/80$, $5b<4r$ y se satisface (1) con $M=25$. Es una aplicación que no cumple las hipótesis de LXXXIV. Queda fuera de `Quay.tested`, pero **ya la cubre** `Sea.ticket3`. La comparación está formalizada. Se usa como control, sin inferir que el criterio cubra en esta familia un caso antes desconocido. Las ventanas no acreditan por sí solas una palabra cíclica.

## 6. Alcance y reproducción

`Crest.remained` demuestra que desde $r=26$, de existir un ciclo deficitario, existiría una llegada con una ventana negativa posible y una continuación impagada que incumple todos los criterios de la sección 1. Desde $r=300$, `Crest.residual` permite imponer a la vez las exclusiones de LXXX. No se ha descartado ese resto. El ensamblaje desde la palabra para $16\le r\le25$, la eliminación de las demás comprobaciones geométricas y la cobertura completa de los demás multiplicadores siguen pendientes.

Con Lean 4.37.1 y Python 3 en el PATH, en la carpeta de extracción, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls92.py
sh reproduce92.sh
~~~

El guion permite recompilar los 368 módulos desde cero y repetir 24 consultas de axiomas. En la auditoría del original se han cotejado las 361 dependencias con la compilación limpia de LXXXIV y se han recompilado por separado los siete módulos nuevos. Las 24 consultas solo usan los axiomas habituales `propext`, `Classical.choice` y `Quot.sound`. Las modificaciones históricas de `BeamSlack`, `SeaWitness` y `QuayEnd` corresponden a LXXVIII. El programa de Python comprueba ejemplos independientemente y no se usa como premisa en Lean.
