# Erdős 612(ii) · Transporte a través de todas las sumas 27 y 28

**Ivaj · Nota LXII.** Investigación, cálculo, formalización y exposición con asistencia de IA. Los resultados siguientes se demuestran simbólicamente en Lean 4.37.1. La nota LXI incluida en el paquete aporta el reparto común de la reserva exterior.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 62`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 62 --export nota-62` y entre en `nota-62`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sea $r\ge16$ entero, $d=27r-9$. Sean $a_i,u_i$ enteros positivos de periodo común $n>0$, con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad a_i/u_i+a_{i+1}/u_{i+1}\le2r .
$$
Los contactos enteros originales implican estas desigualdades. Se cuentan ambas posiciones vecinas incluso si coinciden. Se marca $X_i=(a_{i+1},a_i)=(A,B)$ cuando
$$
 A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d.
$$
Un paso entre marcas une $X_i=(x,L)$ con $X_{i+3}=(R,z)$ y recorre las cinco anchuras $L,x,y,z,R$ con excesos $p,q,w$ en las tres interiores. Escribimos
$$
 m=p+q+w-27,\qquad c=rm+9-q,\qquad D(A,B)=A-B .
$$
En una excursión de $k$ pasos marcados consecutivos, sean $U$ el corte inicial y $V$ el **reflejo** del final. Si el corte final es $(R,z)$, entonces $V=(z,R)$. Definimos
$$
 E=\sum [m]_+,\qquad L_-=\sum[-m]_+,\qquad M=E-L_-,\qquad C=\sum c.
$$
En esta nota los sumatorios de una excursión se toman cada tres capas, recorriendo sus pasos una vez cada uno.

Sean $\mathcal R$ la reserva de LXI, $Q=2\max(0,\min(r-4,3r-78))$ y
$$
 K(A,B)=d-2A-B,\qquad K_+(A,B)=K(A,B)+3[B-2r+6]_+,
$$
$$
 I=K_+(U)+K_+(V)+2(3r-1)(M-7).
$$

**Teorema.** Se cumple
$$
 \boxed{\mathcal R(U)+C+\mathcal R(V)\ge0\quad
       \text{si}\quad 25L_-\le Q\quad\text{o bien}\quad I\ge30 .}\tag{1}
$$
Se admite toda longitud, cualquier número de cambios de patrón y todo valor positivo de $m$. Las comparaciones de (1) se hacen en excursiones con los dos extremos marcados. Las reservas se emplean en el ciclo únicamente en las excursiones abiertas maximales, para que no se reutilicen. En particular quedan cubiertas **todas** las mezclas con $p+q+w\ge27$. El primer test admite hasta una unidad de pérdida en $r=32$, dos en $r=39$ y 39 en $r=500$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

**Consecuencia para el problema.** Si $\sum_i a_i<9rn$ con los contactos completos, hay una excursión testigo en la que se cumplen simultáneamente
$$
 C<0,\quad \mathcal R(U)+C+\mathcal R(V)<0,\quad
 25L_->Q,\quad M\le7,\quad I\le29 .
$$
Es maximal, $k<n$, y satisface también
$$
 31(3r-1)k<(15r+4)(D(U)+D(V))\le(15r+4)(27r-12).
$$
La prueba usa LX y LXI para el paso al periodo y para los recorridos totalmente marcados. **Abierto.** Las excursiones que cumplen simultáneamente esas condiciones siguen pendientes. No se ha obtenido la demostración analítica general para nueve ni la clasificación completa.

## 2. Identidades y estimaciones de un paso

Las igualdades $L+q=z+p$, $R+q=x+w$ dan
$$
 3C=(3r-1)M-D(U)-D(V).\tag{2}
$$
La reserva de LXI cumple, con $h=d-2A-2B$,
$$
 \mathcal R(A,B)\ge P(B)=[r-3-B/2]_+,\qquad
 8\mathcal R(A,B)\ge(r-1)(h-29).\tag{3}
$$
Para la segunda basta considerar $h>29$. El máximo de las provisiones contiene $(r-1)[h/2-71/5+4/r]_+/4$ y la otra rama del mínimo de LXI contiene $(r-1)[h+B-23]_+/2$. Ambas cumplen la cota.

Como $6P(B)-2D(A,B)=-21r-9+K_+(A,B)$, se obtiene
$$
 I-32=6(P(U_2)+C+P(V_2)).
$$
Es múltiplo de tres, ya que $C$ es entero y los dos precios son semienteros. Por tanto $I\ge30$ implica $I\ge32$. Esto prueba el segundo criterio de (1), incluido todo $M\ge8$ porque $K\ge0$.

Para el primero se introduce
$$
 T=h+\min(B,r+1),\qquad G_0=\min(2r+118,4r+41),\qquad
 J=[G_0-T]_+ .
$$
Las desigualdades de pareja se escriben
$$
 qx\le p(2rq-y),\quad qz\le w(2rq-y),\quad y=d+q-x-z.
$$
Para $m\le0$, por LX se tiene $14\le q\le25$, $p,w\le q-2$. De las parejas,
$$
 q(x+z)\le(27-q)(2rq-y),\qquad
 qx\le(26-q)(x+L+(2q-27)r+9-(26-q)).
$$
La segunda cota permite sustituir $p$ por $26-q$ porque $x\ge q-w+1$ y $r\ge16$. En $q=14$ dan $x+L\le13r-67$, $x\le12r-60$. En $q=15$ dan $x+L\le12r-28$, $x\le11r-22$. Para $q\ge16$ dan $x+L\le11r-21$, $x\le10r-14$, y para $q\ge17$ incluso $x+L\le10r-20$. Al sustituir se obtiene $T(x,L)\ge G_0$, así como $T(z,R)\ge G_0$ por inversión.

Para $m\ge1$ se cumple
$$
 T(R,z)-T(x,L)\le25m,\qquad J(x,L)-J(R,z)\le25m.\tag{4}
$$
En efecto, $K(R,z)-K(x,L)=27+m-3w\le25m$. Si $L>r+1$ se necesita la cota $2(p-w)\le25m$ para el incremento de $h$. Solo podrían escapar los tipos $(15,12,1)$ y $(14,13,1)$, por los mínimos de LX. En ambos $y\ge13r+1$, $qz\le2rq-y$, $L=z+p-q$ dan $L\le r+1$.

En particular, si $C<0$,
$$
 J(U)+J(V)\le25E.\tag{5}
$$
En el primer paso con $m\le0$ se anulan $J$ en su entrada y en su salida reflejada. Se aplica (4) al prefijo y su inversa al sufijo. En los otros pasos con $m\le0$ son válidas esas mismas cotas con coste cero, por la anulación correspondiente. Si todos los $m$ son positivos y hay coste negativo, necesariamente aparece $(1,26,1)$ con $r=16$. En esa ventana las parejas dan $J(x,L)=J(z,R)=0$. La prueba también la incluye.

## 3. Todos los rangos desde 26

Sea $f=\min(r-4,3r-78)$. Se cumple en cada extremo
$$
 75\mathcal R+(3r-1)J\ge25D+(3r-1)f .\tag{6}
$$
En efecto, $6\mathcal R-2D\ge-21r-9+T$ por (3). Mientras $T\le r+38$, la expresión $25(6\mathcal R-2D)+2(3r-1)J$ es por tanto al menos
$$
 25(-20r+29)+2(3r-1)(G_0-r-38).
$$
Si $T\ge r+38$ resulta $h\ge37$. Por la segunda cota de (3) se puede añadir $3(r-1)(h-37)/4$ a la cota básica de $6\mathcal R-2D$. Este aumento, multiplicado por 25, cubre $2(3r-1)(T-r-38)$, y por tanto vale el mismo límite. Finalmente
$$
 2(3r-1)(G_0-r-38-f)\ge25(20r-29)
$$
porque el factor entre paréntesis es al menos 81 en $26\le r\le38$ y al menos 84 desde 39. Esto prueba (6). Sumando (6) en los dos extremos y usando (2) y (5) obtenemos
$$
 75(\mathcal R(U)+C+\mathcal R(V))\ge(3r-1)(2f-25L_-).
$$
Solo se ha necesitado estudiar $C<0$. Esto concluye el primer criterio en estos rangos.

## 4. Dos pasos consecutivos de suma 27

La siguiente mejora usa que los excesos son enteros. Para dos pasos de suma 27 consecutivos, el primero de entrada $(x,L)$ y salida $(R,z)$, se tiene
$$
 \boxed{T(x,L)\ge r+110.}\tag{7}
$$
También se cumple en la salida reflejada del segundo paso. Escribimos $I',J',K'$ para los tres excesos del segundo paso y $z'$ para su nueva anchura derecha interior. Se cumple $z'=z+J'-I'$.

Supongamos que falla (7). La sección 2 excluye $q=14$. Si $q\ge16$, sustituyendo los enteros $16\le q\le25$ en las dos desigualdades allí indicadas solo queda
$$
 r=16,\quad q=16,\quad 144\le x\le146,\quad158\le x+z\le160.
$$
Así $R\ge129$ y $143\le R+z$, por lo que $J'=15$ o 16. Para ambas opciones $5z'\le K'(5r-7)$ por las parejas. Como $z\ge12$, se deduce $K'\ge2$ y $I'\le26-J'-1$. Entonces $J'R\le I'(R+z+(2J'-27)r+9-I')$ con $z\le16$ da $R\le126$, imposible.

Queda $q=15$. Pongamos $g=12(r-2)-x-z\ge0$. Entonces
$$
 p=12-w,\quad L=z-3-w,\quad R=x-15+w,\quad
 w(r-2)-(w+3)g/15\le z\le w(r-2).
$$
Al fallar (7) se tiene
$$
 3r+45+2w+2g+\min(L,r+1)<r+110.
$$
Sustituyendo el límite inferior de $L$ se obtiene $w\le7$, $g+w\le12$ y $g+w+r\le28$. En detalle, si el mínimo es $r+1$, basta $2(g+w)<64-3r$. Si es $L$, se usa
$$
 (2+w)r+42-w+(27-w)g/15<110 .
$$
En particular $z\ge w(r-2)-3$ ya que $(w+3)(12-w)\le56$ y $z$ es entero. Como $R+z=12r-39-g+w$, los límites de la sección 2 vuelven a dar $J'=15$ o 16.

En los dos casos $5z'\le K'(5r-7)$. De $z'\ge w(r-2)-3+2J'-27+K'$ se deduce $K'>w$, luego $K'\ge w+1$. Sea $P'=26-J'-w$. Como $I'\le P'$, la primera pareja del segundo paso implica
$$
 J'R\le P'(R+z+(2J'-27)r+9-P').
$$
Con $R\ge(12-w)(r-2)-g-15+w$ resulta, para $J'=15$,
$$
 15(r-17+w)+(11-w)(11-2w)\le(4+w)g.
$$
Es imposible, pues al sustituir $r=16$, $g=12-w$ la diferencia izquierda menos derecha es $3w^2-26w+58>0$. Para $J'=16$ se obtiene
$$
 (22+w)r-224-12w+2w^2\le(6+w)g,
$$
también imposible. Esto prueba (7) con solo restricciones de las dos ventanas vecinas.

## 5. Todos los rangos de 16 a 25

Aquí se exige $L_-=0$. Se retiran de cada extremo los tramos máximos formados por pasos con $m>0$ y $c\ge4m$. Si se agota la excursión, $C\ge0$. En otro caso los pasos extremos del tramo restante satisfacen $T\ge G_0$ en la orientación respectiva. Para $m=0$ ya se probó y la otra posibilidad es $m=1$, $22\le q\le26$. En este último caso basta $q(x+z)\le(28-q)(2rq-y)$ y su reflejada.

Sean $j,l$ las sumas de $m$ retiradas a izquierda y derecha. Por (4), $T(U)+25j\ge G_0$ y $T(V)+25l\ge G_0$. Para cada extremo definimos
$$
 W(A,B,j)=6\mathcal R(A,B)-2D(A,B)+2(3r-1)j .
$$
Bajo $T+25j\ge G_0=4r+41$ se tiene
$$
 \begin{array}{rl}
 W&\ge-33,\\
 W&\ge33\quad\text{si }j\le1\text{ o }j\ge4,\\
 W&\ge0\quad\text{si }T+25j\ge r+110 .
 \end{array}\tag{8}
$$
Damos las comparaciones para reproducir estas constantes. Para $j\ge4$ sirve $W\ge-21r-9+T+2(3r-1)j$, pues $T\ge0$, y cuando $j=4$ se tiene además $T\ge4r-59$. Para $j=3$ esta misma cota da $W\ge r-49$. Si $h\ge34$, se usa
$$
 4W\ge45(h-34)+15(r-1)-8(A-B)+8(3r-1)j
$$
por (3) y $3(r-16)(h-34)\ge0$. Sustituyendo $2D=d-h-4B$, $h\ge3r+40-25j$, $h+B\ge4r+41-25j$ se obtienen las dos primeras filas restantes para $j=0,1,2$. Para la tercera fila en $j=2,3$ se usan $h\ge109-25j$, $h+B\ge r+110-25j$ y $B\ge1$. La prueba de estas comparaciones está en `Hill.margin`.

Usamos por fin la identidad exacta
$$
 6(\mathcal R(U)+C+\mathcal R(V))
 =W(U,j)+W(V,l)+2(3r-1)(E-j-l).\tag{9}
$$
Si el centro conserva alguna unidad positiva, su aportación es al menos 94 y paga las dos pérdidas máximas de 33. Si el centro solo contiene pasos de suma 27 y hay al menos dos, (7) en ambas orientaciones y (4) a lo largo de los extremos retirados dan la tercera fila de (8) en los dos extremos. Si queda un paso único, tiene $c\ge-16$. Como los tramos retirados aportan al menos $4(j+l)$, solo puede haber $C<0$ si $j+l\le3$. Uno de los dos extremos tiene entonces índice a lo sumo 1 y paga el otro por (8). Esto prueba (1).

## 6. Ejemplo, reproducibilidad y alcance

En la palabra de 157 capas de LXI para $r=32$ se verifica en la excursión de 49 pasos
$$
 E=22,\quad L_-=15,\quad M=7,\quad Q=36,\quad I=44 .
$$
El primer test falla ampliamente y el segundo da $(44-32)/6=2$. Las reservas reales de LXI dan igualdad en esta cota. El superávit total en el periodo es 871. `Hill.forkBill` demuestra que no se puede exigir universalmente el primer test, aun con contactos enteros completos.

`Hill.cover` verifica el primer criterio en toda excursión y `Hill.byNet` el segundo. `Hill.allNine` usa el primero en el periodo. `Hill.witness` prueba con ambos la consecuencia necesaria de la sección 1, incluido el empalme de las excursiones en la palabra. Los ensamblajes son `HillDivide`, `HillBlock`, `HillFinal`, `HillNet` y `HillCycle`. Los 13 módulos nuevos se añaden a los 74 de LXI. Se consultan 51 teoremas nuevos y solo aparecen los axiomas estándar `propext`, `Classical.choice` y en 50 de los casos `Quot.sound`. El control independiente conserva el ejemplo negativo de multiplicador diez y rango 500. Ninguna demostración en Lean llama a Python.

Con Lean 4.37.1 y Python 3 con aserciones activas se ejecuta desde el directorio extraído

```sh
sha256sum -c SHA256SUMS
sh reproduce69.sh
```

La auditoría comprueba los módulos desde las fuentes y compara las consultas de axiomas y controles racionales. No usa la clasificación v30. El enunciado establecido es (1) y su consecuencia necesaria para toda palabra deficitaria, con las hipótesis de esta nota. Faltaría compensar o excluir las excursiones testigo y completar los demás rangos y multiplicadores.
