# Erdős 612(ii) · Transporte por la diferencia de anchuras y su límite

**Ivaj · Nota CII.** Asistencia de IA en investigación, construcción de ejemplos, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 102`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 102 --export nota-102` y entre en `nota-102`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultados

Estudiamos $t=9,\ r\ge16$. Se obtienen tres resultados que no requieren certificados de rangos.

* Toda palabra con déficit de periodo $N$ satisface $500N\ge1869r-2992$, además de las dos cotas de VII. Hay mejoras mayores por clase módulo tres. Para $N=3k$ se exige $24k\ge38r+26$ y $80k\ge129r-189$. Para $N=3k+1$ se exige $500k\ge623r-1164$ si $r\ge45$. Para $N=3k+2$ se exige $72k\ge99r-149$.
* Un precio continuo por tramos, común a las tres clases, obliga a que en cualquier ciclo con déficit haya dos cortes pequeños consecutivos a distancia $n$ con
$$
 5824n>\max(12310r+42224,\ 13038r-43784).
$$
  Para $r=16$ da $n\ge42$. La cota asintótica es superior a $2.238r$ salvo un término constante. Se permiten cambios arbitrarios de clase en los tramos vecinos.
* **Para cada $r\ge120$ es imposible pagar todos los intervalos entre cortes pequeños consecutivos con una función cualquiera de la diferencia de las dos anchuras del corte.** Se permite una función distinta por rango, sin simetría ni regularidad. Los intervalos que obligan a los precios incompatibles se realizan dentro de palabras periódicas con contactos enteros exactos y anchuras a lo sumo $2d$.

Los resultados centrales son `Ascent.period`, `Ascent.escape` y `Oblique.obstruction`. La obstrucción mejora el resultado de VII para pendiente constante en el rango indicado. No implica la existencia de una palabra con déficit. Las identificaciones usadas para obtener la contradicción respetan la diferencia de anchuras y pueden cambiar ambas anchuras.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit significa $\sum_{i=0}^{N-1}a_i<9rN$. Para las cotas positivas basta `Ledger.Word` y la periodicidad de $a,u$. La condición superior $a_i\le2d$ se incorpora también al construir los ejemplos de la obstrucción.

## 1. Cortes y fases

En un corte $i$ escribimos $L=a_i$, $x=a_{i+1}$, $S_i=L+x$, $D_i=x-L$. El corte es pequeño si
$$
 3S_i\le25r-50,\qquad 10S_i\le81r+109.
$$
Para un tramo de longitud $n$ ponemos $E=\sum_{j=1}^n(a_{i+j}-9r)$. Las letras $L',x'$ se refieren al corte final $i+n$. Para un paso de tres capas los datos son $L,x,y,z,R$ con excesos interiores $p,q,w$. Entonces
$$
 x+y+z=d+q,\qquad z=L+q-p,\qquad R=x+w-q,\qquad D_i-D_{i+3}=2q-p-w.
$$
En particular $E=q-9$. Las parejas de la palabra satisfacen $qx+py\le2rpq$ y $qz+wy\le2rqw$. Con $s=p+w$ dan
$$
 2rq-y>0,\quad q(d+q-y)\le s(2rq-y). \tag{1}
$$
`Excursion.critical` de VII garantiza en una palabra con déficit un corte pequeño con $q\ge14$, $p+q+w<27$, $3y\ge56r+56$ y $10y>189r-90$, todo en la misma ventana.

Para $k$ pasos consideramos $P=P_i(k),Q=P_{i+1}(k),W=P_{i+2}(k)$, donde por las ternas
$$
 P_i(k)=\sum_{j=0}^{k-1}u_{i+1+3j}=\sum_{j=0}^{3k-1}a_{i+j}-dk,\qquad
 P_i(k)-P_{i+1}(k)=a_i-a_{i+3k}.
$$
Cada fase crece al menos una unidad por paso. En $n=3k$ se tiene $Q=E+9k$, $P+W-2Q=D_{i+n}-D_i$. Para $0\le j\le k$ se dispone también de
$$
 S_{i+3j}\le 8k+E+L+x'. \tag{2}
$$
Usamos `Excursion.run`, `shiftOne`, `ends` y `middle` de VII para estas y otras identidades de fase.

## 2. Periodo múltiplo de tres

Para $q\le12$ la desigualdad (1) implica $s\ge q$, pues $d+q>2rq$. Se puede entonces sustituir $y$ por cualquier cota inferior. Usamos cuatro implicaciones $y\ge ar+b\Rightarrow As+Bq\ge C$.

| $a$ | $b$ | $A$ | $B$ | $C$ | $q_0$ | $f(q_0)$ | $(16f+g)(q_0)$ |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 1 | 3 | 40 | 6 | 0 | 12 |
| 10 | 0 | 2 | 9 | 118 | 8 | 2 | 16 |
| 13 | 0 | 1 | 6 | 78 | 9 | 11 | 176 |
| 16 | 0 | 1 | 9 | 116 | 10 | 10 | 170 |

Si fallara una fila, $s\ge2$ daría $q\le12$ y tendríamos $rf(q)+g(q)\le0$, donde
$$
 f(q)=A(27-a)q-(C-1-Bq)(2q-a),\qquad
 g(q)=Aq(q-9-b)+(C-1-Bq)b.
$$
Los mínimos enteros de $f$ y $16f+g$ están en $q_0$. Se comprueba por expansión y $(q-q_0)(b_1(q-q_0)-a_1)\ge0$ para $0\le a_1\le b_1$. La última columna es positiva. Esto prueba las cuatro filas.

Escribimos $V=d-S_i=y-p$ y $V'=d-S_{i+3}=y-w$. Tomamos
$$
 F(V)=2[V-10r]_++[V-13r]_++[V-16r]_+.
$$
Cuando $y\ge6r+2$, las cuatro filas y $|p-w|\le s-2$ dan
$$
 |F(V)-F(V')|\le6(s+3q-40).
$$
En efecto, al pasar los umbrales de $y$ la pendiente máxima a la izquierda de $y$ vale sucesivamente $0,2,3,4$. Si todos los pasos cumplen $y\ge6r+2$, para cualquier posición intermedia $j$ obtenemos
$$
 F(V_0)+F(V_k)-2F(V_j)\le6(P+W+3Q-40k). \tag{3}
$$
La suma se divide en $j$ y se usa un signo distinto en cada lado. Cada paso se cuenta una vez.

Si $N=3k$ y hay déficit, $P=Q=W\le9k-1$. Algún centro es menor que $10r$ porque la segunda fila exigiría $118k\le2P+2W+9Q<117k$. Allí $F$ se anula. Por (3) y $F(V)\ge4V-49r$, se obtiene $8V_0\le98r+30k-30$. Si algún centro es menor que $6r+2$, la oscilación de VII, $a_{i+2}-a_{i+2+3j}<8k$, da $V_0\le6r+8k-1$. Usar el corte pequeño inicial en estas alternativas prueba `Ascent.multiple`.

## 3. Periodo de resto uno

Sea $N=3k+1$, $r\ge45$. En el corte pequeño inicial la periodicidad y el déficit implican
$$
 P\le9k-18r+S_i+7,\qquad Q\le9k+9r-L-1.
$$
En la primera se ha usado $a_{i+3k}+L+x\ge d+1$. Basta considerar $4k\le5r$. Para cualquier paso, al restar las fases en el prefijo correspondiente y usar el crecimiento mínimo del resto vemos que la nueva anchura $z$ está acotada por $L+Q-k\le19r$. La ecuación de la terna y el presupuesto de $Q$ dan asimismo $x\le2d$ en cada paso, donde ahora $x$ denota el dato local.

Empleamos
$$
 J(L,x)=\max\{d(x-2r),xL\},\qquad
 J(L,x)\le J(z,R)+d(q+13p-26). \tag{4}
$$
Para $p\ge2$, la primera rama se paga con $R=x+w-q$. Para la segunda usamos
$$
 dq+Rz-xL=(d-z)q+zw+x(q-p).
$$
Los dos primeros sumandos dan al menos $d$. Para $p=2$ vale $x\le4r$ por la primera pareja. Para $p\ge3$ basta $x\le2d$ para tener $x(p-1)\le d(1+13(p-2))$.

Queda $p=1$. Entonces $x\le2r$, $A=d-z\ge7r$ y $y=A+q-x\ge5r$. De $(9A-5x)^2\le81Ay$ y el cuadrado de $9Aq-13(9A-5x)$ se sigue
$$
 9Aq+9\cdot169y/q\ge234A-130x.
$$
El cuadrado de $w-13$ da $9zw+9\cdot169z/w\ge234z$. Sumando y usando $y/q+z/w\le2r$ queda
$$
 9(Aq+zw)\ge234d-130x-3042r.
$$
La otra pareja implica $(q-1)x\le(2(q-1)-5)r$, con $q>1$. Al multiplicar si $139-9q>0$ y usar $18(q-7)^2+2\ge0$ se obtiene $(139-9q)x\le89r$. Como $117d-3042r\ge89r$, esto demuestra (4) también para $p=1$.

Sea $B_j=Q_j+13P_j-26j$ con las sumas del prefijo de $j$ pasos. Si $x_0$ es la anchura inicial, por (4) se mantiene $d(x_0-2r-B_j)\le J(L_j,x_j)$. Mantenemos simultáneamente
$$
 B_j\ge x_0-16r/5-12
 \quad\text{o bien}\quad B_j\ge x_0-x_j,\ P_j\ge2j.
$$
Con $p\ge2$ se conserva la alternativa que valía. Si $p=1$ y $q\le12$, de $qx+y\le2rq$ resulta $12x\le19r$. Por $L\le19r$ se tiene $J(L,x)\le6rd/5$. Antes del paso $B_j\ge x_0-16r/5$, y la caída es a lo sumo doce. Para $p=1,q\ge13$ no hay caída y basta $x\le2r$ si se estaba en la segunda alternativa. Sustituir las cotas de $P,Q$ y $S_i$ en el invariante final da $500k\ge623r-1164$, como demuestra `Ascent.extraOne`.

## 4. Periodo de resto dos

En $n=3k+2$ ponemos $A_j=a_{i+3+3j}$, $0\le j\le k$. Los extremos son $A_0=L+q-p$ y $A_k=x'$. Entre dos $A_j$ consecutivos las anchuras interiores con excesos $f,g$ suman $d+f-A_j=d+g-A_{j+1}$. Para todo el tramo,
$$
 T=\sum(f+g-10)=8k+18+2E-18r+L+x'-p-q.
$$
Si todos los $A_j$ son a lo sumo $11r-9$, las parejas imponen $f+g\ge10$. Si uno de los extremos del paso es a lo sumo $9r-9$ se tiene incluso $f+g\ge11$. En efecto, la suma de las anchuras interiores excede $16r$ o $18r$, respectivamente, y es a lo sumo $2r\max(f,g)$.

Con $C(A)=[9r-9-A]_+$ queda
$$
 |C(A_{j+1})-C(A_j)|\le 9(f+g-10).
$$
Cuando algún $C$ es positivo se usa $|g-f|\le f+g-2\le9(f+g-10)$. Por tanto $k\le T$ si todos los $C$ son positivos. Si alguno se anula, $C(A_0)+C(A_k)\le9T$. Si en cambio algún $A_j$ excede $11r-9$, usamos la cota de VII
$$
 A_j\le E+8(k+1)+L+x'-9r-p+1. \tag{5}
$$
En un periodo completo empezamos en el corte crítico con $q\ge14$, $L+x'=S_i$, $E\le-1$. Las tres alternativas implican $72k\ge99r-149$. Esto prueba `Ascent.extraTwo`. Las tres clases y las cotas anteriores $8N\ge29r+67$ y $80N\ge297r-157$ de VII dan `Ascent.period`, incluida la región $16\le r<45$.

## 5. Un precio de frontera común

Definimos
$$
 h_b(D)=[2D-b]_+-[-2D-b]_+,\quad
 F_r(D)=140D+21h_{3r}(D)+13h_{8r}(D),\qquad
 A(i,n)=728E-F_r(D_i)+F_r(D_{i+n}).
$$
$F_r/728$ tiene pendientes $5/26,1/4,2/7$ al pasar $|D|=3r/2,4r$. El saldo $A$ es aditivo incluso si las longitudes tienen restos distintos. Se conserva el superávit anterior al cambiar de tramo.

**Paso de tres.** Si $13y>120r+8$ se tiene $A(i,3)\ge0$. Para $D_i\le D_{i+3}$ basta la pendiente menor, por $5s+16q\ge234$ de VII. En el caso decreciente se usan
$$
\begin{aligned}
 q\le13,\ 13y>120r+8 &\ \Longrightarrow\ 2s+3q\ge63,\\
 q\ge14,\ 2y\le51r   &\ \Longrightarrow\ s+2q\ge36,\\
 q\ge14,\ y\le23r    &\ \Longrightarrow\ 2s+3q\ge63.
\end{aligned}
$$
La primera para $q=13$ sigue de (1) y $s\ge q$. Para $q\le12$ su negación daría
$$
 r(78q^2-1510q+7440)+26q^2-274q+496\le0
$$
por (1) y la cota inferior de $y$. Las dos últimas se prueban con cotas superiores de $y$, ya que al negar sus conclusiones se tiene $s<q$. Las expresiones que deberían ser no positivas son, respectivamente,
$$
 r(8q^2-239q+1785)+2q(q-9),\qquad r(6q^2-185q+1426)+q(q-9).
$$
En las tres filas la positividad se obtiene como en la sección 2, centrando las cuadráticas en $10,15,15$.

Si falla la condición para la pendiente $2/7$, se tiene $q\ge14$, $s\le10$ y $y>23r$. Como
$$
 D_i\le27r-11+p-y,\qquad -D_{i+3}\le27r-11+w-y,
$$
el paso decreciente entero está en $[-4r,4r]$. Si también falla la condición para $1/4$, se tiene $2y>51r$ y $s\le7$. El paso está en $[-3r/2,3r/2]$. En cada caso queda una pendiente permitida en todo el segmento.

**Intervalos abiertos.** Sea $\Delta=D_i-D_{i+n}$. Si $A(i,n)<0$ entre cortes pequeños, las pendientes y la ordenada de las rectas exteriores dan
$$
\begin{aligned}
 728E &<208\Delta+334r,\\
 728(E+L+x') &<8758r+10712,\qquad
 2184(E+L+x')<27002r-53872,\\
 728(2E+L+x') &<7258r+9431,\qquad
 2184(2E+L+x')<22400r-45808.
\end{aligned}\tag{6}
$$
En efecto, $|F_r(D)-208D|\le167r$ y $|2F_r(D)-364D|\le84|D|$. Se usa $2(L+x')=S_i+S_{i+n}-\Delta$, $|D|\le S-2$ en cada corte y ambas cotas de corte pequeño.

Para $n=3k$ aparece un centro $13y\le120r+8$ porque en caso contrario todos los pasos estarían pagados. Por (2) se sigue
$$
 8k+E+L+x'\ge(231r-112)/13.
$$
Si hay un centro $y<6r+2$, el miembro derecho se puede subir a $21r-9$. En caso contrario, (3) con el centro descubierto da
$$
 4(V_0+V_k)-98r\le30k+30E-6\Delta.
$$
Junto con (6) y las dos cotas de $S$ en los extremos, se obtiene la primera fila siguiente. Para $n=3k+1$ se usa $8k+E+L+x'\ge18r+p-9$ de VII. Para $n=3k+2$ basta la sección 4 con $T\ge0$ o (5). En total
$$
\begin{array}{ll}
 n=3k     &5824k>6530r-17264,\\
 n=3k+1   &5824k>4346r-16536,\quad17472k>12310r+36400,\\
 n=3k+2   &5824k>5802r-23088,\quad17472k>16678r+10864 .
\end{array}
$$
Estas filas implican las dos cotas de $n$ del inicio. Si hay déficit, el precio se cancela en el periodo completo comenzando en el corte crítico. Cuando un tramo negativo tiene un corte pequeño interior, se parte allí y se retiene una parte negativa. La longitud disminuye. Queda un intervalo negativo entre cortes pequeños consecutivos. La prueba incluye todos los empalmes, pero por sí sola permite intervalos negativos largos.

## 6. Imposibilidad de cualquier precio de la diferencia

Fijamos $r\ge120$. Supongamos que en toda palabra admisible y entre cortes pequeños consecutivos se tiene
$$
 E\ge P(D_i)-P(D_{i+n}). \tag{7}
$$
Por suma vale también entre cualesquiera dos cortes pequeños dentro de un periodo. Basta excluir $P$ entera. Para un precio real $\lfloor P\rfloor$ preserva (7) porque $E$ es entero. Este último paso se da en papel. En Lean la función es arbitraria de enteros en enteros.

### Ventanas cortas que se pueden completar

Para $d_0$ positivo, escribimos $D=d_0$ en las construcciones siguientes. Usamos el segmento de cinco anchuras
$$
 (1,D+1,27r-11+p-D,q-p+1,D+2-q).
$$
Se completa con una anchura $2d$ a cada lado y se cierra el ciclo. Los excesos de las tres capas interiores son $p,q,1$. Para garantizarlo todo bastan $1\le p<q\le D+1$, $D\le8r$, $y=27r-11+p-D\ge1$ y
$$
 (q-p)D\le p((2q-27)r+11-p-q),\qquad y\le(2r-(q-p+1))q. \tag{8}
$$
La primera cota da $q(x+p-1)+py\le2rpq$ con $x=D+1$, luego $\lceil x/p\rceil+\lceil y/q\rceil\le2r$. La segunda da la misma compatibilidad para el otro par. Las capas exteriores tienen conteo uno. Así todos los términos positivos del contacto se anulan. Las sumas de corte inicial y final son $D+2$ y $D+3-p$, ambas a lo sumo $8r+2$, lo que garantiza los dos cortes pequeños.

Sea $H(D)=P(D)-P(-D)$ y $h=2q-p-1$. El coste es $q-9$ y la diferencia pasa de $D$ a $D-h$. Reflejar la misma palabra da el paso de $h-D$ a $-D$. Sumando las dos desigualdades resulta
$$
 H(D)\le H(D-h)+2(q-9). \tag{9}
$$
Usando una sola orientación de $(q,p,D)=(15,1,14)$ se obtiene $H(14)\le6$.

### Seis progresiones y un cierre

Partimos de $D_0=14$. Para cada pareja $(q,p)$ de la sucesión
$$
 (14,5),\ (15,5),\ (15,7),\ (16,7),\ (16,8),\ (16,9)
$$
se toma $D_j$ máximo en $D_{j-1}+h\mathbb N$ que satisface la primera desigualdad de (8). Se aplica (9) en cada paso de esta progresión. La segunda desigualdad de (8) y las demás condiciones se cumplen en todas las progresiones, como se ve sustituyendo $r\ge120,\ D\ge14+h$ y el tope de cada fila.

Damos los detalles de la suma para evitar toda búsqueda de valores de rango. Las pendientes son
$$
 \mu_j=2(q-9)/h,\qquad
 (\mu_1,\ldots,\mu_6,\mu_7)=(5/11,1/2,6/11,7/12,14/23,7/11,2/3).
$$
Si $M_j=p((2q-27)r+11-p-q)/(q-p)$, se tiene $M_j-h<D_j\le M_j$. Por tanto
$$
 H(D_6)-\mu_7D_6\le6-14\mu_1-\sum_{j=1}^6(\mu_{j+1}-\mu_j)(M_j-h_j).
$$
Reduciendo la suma y llamando $b=D_6$ se obtiene
$$
 7b\le9(5r-14),\qquad
 1530144H(b)\le1020096b-955793r+9770481. \tag{10}
$$
Cada fila es una progresión que abarca un intervalo de tamaño variable. No se concatenan físicamente sus ventanas. Se usa que (7) identifica el mismo $D$ en todas las palabras.

Para terminar, sean
$$
 v=\lfloor(8r-b)/3\rfloor,\quad
 g=v-((v-11(r-11-2b))\bmod13),\quad
 x=(-g)\bmod7,\quad y=(g-6x)/7.
$$
Los restos son no negativos. Se tiene $0\le x\le6$, $y\ge0$ y
$$
 D=b+18x+21y=b+3g,\qquad 8r-38\le D\le8r,\qquad
 13k+2D+11=27r
$$
para un entero $k\ge0$. Los $x$ pasos de $(q,p)=(15,11)$ y los $y$ pasos de $(16,10)$, en ese orden, satisfacen (8). En el primer grupo se usa $D_{\rm paso}\le b+108$, en el segundo $D_{\rm paso}\le8r$. Ambos tienen pendiente $2/3$, de modo que (10) se mantiene con $D$ en lugar de $b$.

### Un enlace largo admisible que exige lo contrario

Escribimos $B=D+1$. Entre dos capas de anchura $B$ colocamos una capa $1$ y a continuación $k$ ternas
$$
 (X_j,Y_j,1)=(d-B-13j,\ B+13(j+1),\ 1),\qquad 0\le j<k.
$$
Se añade una capa $2d$ a cada lado de todo el segmento y se cierra. Los excesos son $1,(14,14,1)^k$ entre ambas capas $B$, por $13k+2B=d$. Las parejas de suma $X_j+Y_j=27r+4$ satisfacen $\lceil X_j/14\rceil+\lceil Y_j/14\rceil\le2r$, pues $27r+4+26\le28r$. Los demás contactos se satisfacen también. Los cortes pequeños tienen diferencias $-D,D$. Como $E=5k+1-9r$, (7) impone
$$
 H(D)\ge9r-1-5k.
$$
Esta cota contradice (10). De hecho,
$$
 9r-1-5k-\frac{1020096D-955793r+9770481}{1530144}
 \ge \frac{955793r-9770481}{1530144}-\frac{18r-42}{13}+\frac{4(8r-38)}{39}>0.
$$
La primera desigualdad elimina $k$ y usa $D\ge8r-38$. La expresión final es creciente y positiva ya en $r=120$.

`Oblique.embed` construye la palabra periódica desde segmentos con los dos contactos de borde. `Oblique.axis` y `Oblique.link` verifican las dos familias completas. `Oblique.impossible` prueba la contradicción para precios enteros y `Oblique.obstruction` extrae un intervalo entre cortes pequeños consecutivos. `Oblique.limitation` aplica el resultado a la parte entera de $F_r/728$ y da un tramo negativo para el propio precio de la sección 5, con todas sus cotas de longitud.

Como contraste, para $r=120$ se obtiene $D=958$ y $k=101$. Las ventanas cortas y sus reflejos imponen $H(958)\le568$, el enlace largo impone $H(958)\ge574$. El enlace de 304 capas contiene un intervalo de 298 capas entre cortes pequeños consecutivos con saldo $A=-61296$. Es un coste de tramo dentro de una palabra con capas de cierre grandes.

## 7. Reproducción y alcance

En una carpeta independiente con Lean 4.37.1 y Python 3, ejecutar

~~~sh
sha256sum -c SHA256SUMS
python3 controls109.py
sh reproduce109.sh
~~~

El paquete contiene 42 módulos de prueba, de los que 23 son nuevos. La recompilación limpia verifica las 83 consultas de axiomas con `propext`, `Classical.choice` y `Quot.sound`. Los ejemplos independientes en Python comprueban las ventanas y los contactos sobre los ciclos completos en cuatro rangos. No son premisas de los teoremas. Se incluyen las fuentes necesarias de las notas anteriores y la exposición de VII. La equivalencia con grafos citada al principio se mantiene como referencia externa.

La obstrucción permite una dirección de investigación concreta. En las progresiones cortas el corte de salida tiene anchura izquierda $q-p+1$ y se reemplaza por una de anchura izquierda uno con la misma diferencia. Una prueba que conserve ambas anchuras puede distinguir esos cortes. También se puede recurrir a un reparto que incorpore los tramos vecinos. Las cotas del periodo no excluyen palabras largas. Los rangos de la nota C y las limitaciones de CI siguen vigentes. Esta nota no ofrece la demostración analítica completa de la clasificación ni cambia el resultado computacional previo.
