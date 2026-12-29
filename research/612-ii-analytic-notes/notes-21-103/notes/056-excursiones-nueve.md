# Erdős 612(ii) · Cuándo puede terminar con pérdida una excursión marcada

**Ivaj · Nota LVI.** Investigación, redacción y formalización con asistencia de IA. La demostración de las dos equivalencias es aritmética y uniforme, con las dos implicaciones comprobadas en Lean. La conclusión sobre los precios de frontera es condicional.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 56`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 56 --export nota-56` y entre en `nota-56`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué se clasifica

Sean $r\ge16,\ t=9,\ d=27r-9$. En una palabra periódica de enteros $1\le a_i\le2d$ exigimos
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Cada vecino se cuenta una vez por posición incluso si coinciden módulo el periodo. Se tiene $[v]_+=\max(0,v)$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

En cinco anchuras consecutivas $L,x,y,z,R$ denotemos por $p,q,w$ los excesos en $x,y,z$. Un paso va del corte $(x,L)$ al $(R,z)$. El siguiente comienza tres índices más adelante. Los cortes de la cadena, incluidos los dos extremos, satisfacen $x+L+9<14r$. Esta marca débil es necesaria para la de XLIII. Se permite girar más de una vez alrededor del periodo. El saldo es $m=p+q+w-27$ y el de una cadena es la suma de sus pasos. La suma de todos los $u_i-9$ del periodo es tres veces el exceso de anchura total sobre $9rn$.

Sean
$$
 E=(14,13,1),\quad F=(9,16,1),\qquad
 S=\{14a+18b+75c:a,b,c\in\mathbb Z_{\ge0}\}.
$$
Los pasos $E,F$ tienen saldos $1,-1$, respectivamente.

* **Empalme.** Existe una palabra con dos pasos marcados consecutivos $E,F$ si y solo si $r-188\in S$.
* **Excursión.** Para cualquier entero $k\ge0$, existe una palabra que contiene una cadena marcada de uno o más pasos terminada en $E$, de saldo a lo sumo $-k$, si y solo si
$$
 \boxed{r-674-336k\in S.}
$$

No hay condición sobre los tipos ni el número de los pasos precedentes. En particular, la primera pérdida es posible en $r=1010$, deja de ser posible en $1179$ y es posible en todo $r\ge1180$. Para decidir $v\in S$ basta poner $e=v\bmod 2$, $b=(2(v-75e))\bmod 7$ y exigir $v\ge75e+18b$. En efecto, $150=3\cdot14+6\cdot18$ permite reducir $c$ a $e$, y la congruencia determina $b$ módulo siete. Todo par $\ge96$ está en $S$ por esta regla, así como todo entero $\ge170$. El último hueco es $169$. Véanse `touchSharp`, `sharp`, `criterion` y `finalGap` en `E612.Channel`.

## 2. Potenciales enteros y necesidad

Los contactos implican $a_i/u_i+a_j/u_j\le2r$ para vecinos. Se orienta el par de modo que $u_i\le u_j$ y se divide la contribución eventual de $j$ a la desigualdad en $i$ por $u_j$. Resulta
$$
 x+y+z=d+q,\quad R=x-q+w,\quad z=L+q-p,\qquad
 qx\le p(2rq-y),\quad qz\le w(2rq-y).
$$
Eliminando $y$ y usando la marca, se obtiene $q\ge7$ y para $q=7,8,9,10$ las cotas $p+w\ge99,38,26,21$ respectivamente. Basta usar $q(x+z)\le(p+w)(2rq-y)$ con $x+z<14r+q-1$. La misma comparación da $m\le1\Rightarrow q\ge12$ y $m\le0\Rightarrow q\ge14$.

Sean $U=x-2L,\ V=14x-18L$ y sea $\delta$ el valor de entrada menos el de salida. Entonces
$$
 \delta U+3m=5q-54+m+w\ge0,\qquad
 \delta V+23m=50q-486+5m+4w\ge8.
$$
Si $m\le1$ se tiene además $\delta V\ge100$. En una pérdida se cumplen
$$
 (q-p-w)x\le p((2q-27)r+9-q),\qquad
 (q-p)x\le p((2q-27)r+9-p+L).
$$
La primera sale al eliminar $z$ entre las dos condiciones de pareja, pues $q>w$. Se deduce la disyunción
$$
 U\le6r-2\quad\text{o}\quad V\le88r\quad\text{o}\quad
 (p,q,w)=F,\ V\le90r.
$$
Para reproducir la pequeña separación algebraica, $14\le q\le24$, $q-p-w\ge2q-26$. Si $p=25-q$, entonces $w=1$, y se sustituye este $p$ en las dos desigualdades. En el resto basta reemplazar $p$ por $24-q$ a la derecha de la primera y usar $qx\le(24-q)(x+L+(2q-27)r+8)$. La separación por los valores de $q$ no depende del rango. Véanse `splitLoss`, `unit` y `slope`.

En la salida $(C,D)$ de $E$ se tiene por las dos parejas
$$
 C-12D\ge r-8,\quad C+14D\ge14r+44,\quad
 U(C,D)\ge6r+12,\quad V(C,D)\ge89r+188.
$$
Por telescopado, si una cadena de saldo $h<5$ comienza con pérdida y acaba en $E$, la pérdida inicial debe ser $F$. De hecho las otras dos alternativas no alcanzan los mínimos de salida aun sumando $3h$ o $23h$.

Para toda cadena terminada en $E$, sea $J$ la diferencia $V_{\rm inicial}-V_{\rm final}$. Se verifica
$$
 J+336h-486\in S.
$$
Para el paso $E$ solo, el miembro izquierdo es cero. Si $h\ge5$ se trata de un par $\ge96$ por la cota de $\delta V+23m$. Si $h<5$ y se antepone una pérdida, necesariamente es $F$ y aporta $336-336=0$. Si se antepone un paso de saldo no negativo, aporta un par $\ge96$, incluso para $m=0$. Esto prueba la inducción `transport`.

En la entrada $(X,Y)$ de $F$ el contacto entero de $X$ aporta un entero $K$ con
$$
 X\le9K,\qquad 7K\le5r+Y .
$$
Comparándolo con la salida $(C,D)$ de un paso $E$, sean $a=9K-X,\ b=5r+Y-7K,\ f=C-12D-r+8,\ j=2D-r-4$. Se tiene $a,b,f,f+13j\ge0$ y
$$
 r-188-(V(X,Y)-V(C,D))=14(a+f)+18b+75j\in S.
$$
Si $j<0$ se usan los coeficientes $(a+f+12j,b-j,-j)$, todos no negativos. Esto prueba la necesidad en el empalme al usar el mismo corte. Para la excursión de saldo $\le-k$ se descarta el prefijo anterior a la primera pérdida. El sufijo tiene saldo $h\le-k$ y empieza en $F$. Sumando las dos pertenencias resulta $r-674+336h\in S$. Añadir $336(-k-h)$ concluye. La prueba admite cualquier mezcla intermedia.

## 3. Construcciones y cierre del periodo

Escribamos
$$
 r=188+14u+18v+14a+18b+75e,\quad e\in\{0,1\},
 \qquad D=(r+4+e)/2,\quad C=r-8+12D,\quad K=(C+u+a)/9.
$$
Todos son enteros y $7K=5r+D-v-b$. En el empalme usamos $u=v=0$ y la palabra de nueve anchuras
$$
 (D+1,C+12,27r-8-C-D),\quad
 (D,C,27r-C-D),\quad (D+7,C-15,d).
$$
En la excursión tomamos $n=k+1$, $u=12+15n,\ v=7n-1$, de modo que $188+14u+18v=674+336k$. Para $j=n,\ldots,1$, escribimos primero
$$
 (L_j,X_j,27r-X_j-L_j),\qquad
 L_j=D+1-7j,\quad X_j=C+12+15j.
$$
Completamos el periodo con $(D+1,C+12,27r-8-C-D)$ y $(D,C,d)$. Los pasos son $n$ copias de $F$ y una de $E$, con saldo $1-n=-k$.

Se comprueban también los contactos en la vuelta. Para el centro de una terna de anchuras $x,y,z$ con excesos $p,q,w$, basta encontrar $\ell\in[1,2r]$ entero tal que
$$
 y\le\ell q,\quad x+y\le\ell q+(2r-\ell)p,\quad
 y+z\le\ell q+(2r-\ell)w,\quad
 x+y+z\le\ell q+(2r-\ell)(p+w).
$$
Esta es la regla `Boxes.exactRelax` de la nota anterior sobre contactos. Impuestas en todo el ciclo, estas desigualdades dan la condición de cada pareja al usar la posición de menor exceso. Para volver de $\ell$ al techo mínimo $k$ en una desigualdad con vecinos de exceso total $P$, el miembro derecho $2rP+k(q-P)$ crece al disminuir $k$ si $P\ge q$. Si $P<q$, basta la suma de las condiciones de pareja para ese conjunto de vecinos y $y\le kq$. En las filas $F$ usamos $K,2r-z$ para la segunda y tercera anchura, donde $z$ es la primera anchura de la fila siguiente. En las de $E$ usamos $D,2r-D$. Las primeras anchuras de cada fila tienen exceso uno y usan su propia anchura, salvo la inicial que tiene exceso igual a la suma de las dos primeras anchuras y usa uno. Las dos últimas anchuras del periodo usan $1,32$. Las cuatro desigualdades resultan por sustitución a partir de las cotas de $D,C,K$ y $r\ge338+336n$ para la excursión, o $r\ge188$ para el empalme. `ChannelRows` prueba los empalmes, `ChannelGrid` la periodicidad y el paso a los techos exactos y `ChannelBuild`, `ChannelSharp` y `ChannelSeries` las dos familias.

El superávit de anchura total respecto al valor objetivo es $C+D-12$ en el empalme y $C+D-4$ en la excursión, sumando las filas. Ambos son positivos. Estas construcciones separan pérdida local y pérdida cíclica.

## 4. Qué pasos positivos afectan al transporte

La siguiente forma de la prueba se refiere a $t=7,8,9$ y $r\ge16$. Para siete y ocho, la marca es $2(x+L)<t(3r-1)$. Se sustituye $27$ por $3t$ en el saldo. Para un precio de gradiente $(-c,-b)$, interesa
$$
 (q-w)c+(p-q)b\le m,\qquad
 -\tfrac12\le c\le1/N,\quad \max(0,c)\le b\le\tfrac12,\quad N=9,11,12
$$
respectivamente. Para $m\ge1$ se puede comprobar la primera desigualdad en los vértices de este polígono. Con $\alpha=q-w,\ \gamma=p-q$ las cuatro restricciones no triviales son
$$
 -\alpha\le2m,\quad\gamma-\alpha\le2m,\quad
 \alpha+\gamma\le Nm,\quad 2\alpha+N\gamma\le2Nm.
$$
Llamemos especiales a los pasos con $m\ge1,\ w\le q,\ m+w\le3t-2q+1$. También usamos sus reflejos, que intercambian $p,w$. El lado especial exige $q\ge t$, pues en caso contrario $p+w\le6t-3q$ contradice las dos parejas y la marca. Para $w\le q$ las parejas dan
$$
 p((3t-2q)r+q-t)\le(p+w-q)x .
$$
Junto con $p\ge q+2m-1$ en el caso especial, esto implica que $2\min(x,R)$ es al menos $11r+15,14r+1,17r-5$ respectivamente, salvo $E$ en nueve. En cambio en pérdida $x,z$ son a lo sumo $21r/4,32r/5,(15r-21)/2$ respectivamente. Las cuatro restricciones se verifican en todo punto de un segmento de pérdida atravesado por un paso positivo, salvo que para $E$ hace falta comprobar $12c+b\le1$. Se usa `safe`, que permite el reflejo de $E$. En nueve, un punto $(A,B)$ del segmento de $E$ en anchuras originales satisface
$$
 A\ge7r+16,\quad A-12B\ge r-8,\quad
 A+14B\ge14r+44,\quad B\le r-1.
$$
Para que pertenezca a un segmento de pérdida se requiere $F$ y $7A-9B\le45r$. En efecto, `shapes` da para las otras pérdidas $x\le7r$ o $x-2L\le6r-2$. Las cotas se conservan a lo largo del paso. Se deduce $r\ge188$ y a igualdad solo queda el punto $(1332,96)$. La declaración `localRate` trata puntos racionales de segmentos.

## 5. Separación de los dos flancos en nueve

Volvamos a $t=9$. Escribamos $T_i$ para el saldo acumulado hasta el corte $i$ y $D_i$ para su primera coordenada menos la segunda. Se cumple
$$
 5(D_i-D_{i+1})+6(T_{i+1}-T_i)\ge0
$$
por las cotas para $q$ pequeño. La entrada de una pérdida satisface $4D_i\le27r$ por las cotas de la sección 2 y `redGap`. Por tanto todo tramo de saldo negativo acaba con $4D_{\rm fin}<27r$, tomando su sufijo desde la primera pérdida.

Para un paso especial distinto de $E$, $4(R-z)\ge27r$. En efecto, las parejas y $q\ge2w$ dan
$$
 (p+w-q)(x-z)\ge(p-w)((27-2q)r+q-9).
$$
En este caso $9\le q\le12$ y $1\le w\le4$. Se compara el miembro derecho con $(p+w-q)(27r/4+q-w)$ en $r=16$ y en el coeficiente de $r$. `highGap` verifica las dos comparaciones. Ningún tramo terminado en ese paso puede tener saldo negativo. Para $E$ el resultado de la sección 1 extiende la misma prohibición a $r<1010$. Invirtiendo el recorrido se obtiene el enunciado simétrico al comenzar por un reflejo.

Esto da un corte sin duplicar reservas en cualquier cadena de longitud $n$, para $16\le r<1010$. Tomamos $l$ inmediatamente después del último paso especial, o $0$ si no existe. A partir de $l$ tomamos $d'$ inmediatamente antes del primer reflejo especial, o $n$ en su ausencia. Entonces
$$
 l\le d',\qquad T_j\le T_l\ (j\le l),\qquad T_j\ge T_{d'}\ (j\ge d').
$$
En $[l,d')$ todo paso positivo satisface las cuatro restricciones anteriores para $N=12$, sin hipótesis de posición. Los lemas `parts` y `middle` prueban estos extremos. Para un precio $P_i$ en los cortes basta ahora justificar

* $P_l\le h_0+T_l-T_0$ y $-P_{d'}\le h_n+T_n-T_{d'}$ en los cortes de los tipos indicados,
* $P_{i+1}-P_i\le T_{i+1}-T_i$ en los pasos de saldo no positivo,
* en cada paso positivo central, una cota del incremento por $\alpha c+\gamma b$ con un par del polígono.

Entonces $h_0+h_n+T_n-T_0\ge0$ por cancelación del precio. `assembleBill` da este criterio formal, exigiendo las hipótesis donde indican sus cuantificadores. `toLine` construye las cadenas desde las palabras. El criterio está probado, las hipótesis sobre $P$ siguen pendientes en general. En XLIII se necesitaría usar $h_0=H(X_0)/(4(3r-1))$ y $h_n=H(X_n^*)/(4(3r-1))$ con la marca fuerte. Dichas reservas pueden ser negativas. El saldo no negativo de un flanco por sí solo no garantiza la desigualdad correspondiente de frontera.

## 6. Reproducción y límite

El paquete contiene 19 módulos nuevos, tres dependencias y 85 consultas de axiomas. `litStart` no usa axiomas y los otros 84 resultados solo usan `propext`, `Classical.choice` y `Quot.sound`. Con Lean 4.37.1 y Python 3, desde la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce63.sh
```

El script recompila en una carpeta temporal y coteja las consultas y los ejemplos. `controls63.py` comprueba por separado los contactos de palabras de muestra y el superávit de cada periodo. Las muestras no intervienen en la prueba. La distinción entre las dos escalas importa. El nuevo umbral exacto de las excursiones no es un nuevo umbral de la clasificación de grafos. Queda por cerrar el transporte conjunto de los pasos de saldo no positivo y las condiciones de frontera. El resultado uniforme de XLIII desde 500 utiliza además comparaciones racionales externas.
