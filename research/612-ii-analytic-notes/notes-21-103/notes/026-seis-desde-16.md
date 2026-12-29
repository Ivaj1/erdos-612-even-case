# Erdős 612(ii) · El sexto multiplicador desde el rango 16

**Ivaj · Nota XXVI.** Investigación y redacción asistidas por IA. Se utilizan la reducción previa de Ivaj y los repartos de las notas XII, XIII, XXIII y XXIV. La elección de las pendientes se apoyó en experimentos de optimización. Las fórmulas siguientes permiten reproducir el argumento sin esos experimentos.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 26`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 26 --export nota-26` y entre en `nota-26`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para $t=6$ sustituimos el umbral $64$ de la nota XXIV por $16$. Sean $r\ge16$, $d=18r-6$ y $a_i,u_i$ enteros positivos con periodo común $n>0$. Se prueba
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le2r
 \quad(\forall i)
 \quad\Longrightarrow\quad
 \boxed{\sum_{i=0}^{n-1}a_i\ge6rn}.
$$
Hay igualdad para $a_i=6r$. `E612.Hex.mean` es la implicación anterior. `E612.Hex.six` la prueba desde los contactos exactos, es decir, $k_i=\lceil a_i/u_i\rceil\le2r$ y $a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i$. Aquí $[b]_+=\max(0,b)$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Hay dos mejoras principales. La primera aprovecha la variación de una curva cóncava en todo el intervalo que recorre cada anchura. La segunda extrae una reserva de entrada mayor gracias a la ausencia de sumas enteras entre 18 y 19.

## 2. Potencial explícito

Se marca $(A,B)=(a_{i+1},a_i)$ si $2(A+B)<d$. En cinco capas consecutivas $L,x,y,z,R$ sean $p,q,w$ los excesos en $x,y,z$. Usamos
$$
 \alpha=q-w,\quad \beta=q-p,\quad m=p+q+w-18,\quad c=rm+6-q.
$$
Las ecuaciones y las parejas dan
$$
 x+y+z=d+q,\quad R=x-\alpha,\quad L=z-\beta,\quad
 qx\le p(2rq-y),\quad qz\le w(2rq-y). \tag{1}
$$
Sea $F(0)=0$ con $F$ continua lineal a trozos y $N=r-2$. Damos dos expresiones con pendientes decrecientes.

**Para $16\le r\le20$** los puntos de cambio son
$$
 N/4,\quad N/2,\quad 2N/3,\quad 4N/3,\quad 2N,\quad 5N/2,\quad 10N/3.
$$
Las pendientes consecutivas y el plano de recorte son
$$
 \frac{38}{100},\quad \frac{278}{1000},\quad\frac{241}{1000},\quad
 \frac3{17},\quad\frac2{17},\quad\frac1{16},\quad\frac1{68},\quad0,
 \qquad T(A,B)=\frac{90r-323}{100}-\frac{A+3B}{11}.
$$

**Para $r\ge21$** los puntos de cambio son
$$
 N/4,\quad N/2,\quad 2N/3,\quad 4N/3,\quad (8r-10)/5,\quad 2N,\quad 5N/2,\quad 8N/3 .
$$
Las pendientes y el plano son
$$
 \frac13,\quad\frac{11}{35},\quad\frac{29}{105},\quad\frac15,\quad\frac17,\quad
 \frac1{10},\quad\frac1{16},\quad\frac2{35},\quad0,
 \qquad T(A,B)=\frac{80r-259}{100}-\frac{A+3B}{13}.
$$

Para $A\ge B$ definimos
$$
 \begin{aligned}
 G(A,B)&=\min(F(A)-F(B),[T(A,B)]_+),\\
 V(A,B)&=\frac{r-2}{9}[9r-10-A-B]_+,\\
 P(A,B)&=\min\left(\frac{A-B}{3}+(r-1/3)G(A,B),V(A,B)\right).
 \end{aligned}\tag{2}
$$
Extendemos $G,P$ por antisimetría. En Lean, `curve` y `plane` son $612612000$ veces $F,T$, y `tent` y `reserve` son $1837836000$ veces $P,V$.

## 3. Dos marcas y la variación de la curva

Cuando $(x,L),(R,z)$ están marcados se tiene
$$
 P(R,z)-P(x,L)\le c. \tag{3}
$$
La variación de $(A-B)/3$ es $(m+18-3q)/3$. Así, para la primera cara de (2) basta que $G$ aumente a lo sumo $m$.

Escribimos $s=x+z,\ W=2rq-y=s+(2q-18)r+6-q$. Se tiene $W>0,\ y>d/2+\max(p,w),\ qs\le(p+w)W$. Al sustituir los correspondientes máximos de $p+w$ se deduce
$$
 q\ge5,\quad m\le5\Rightarrow q\ge7,\quad
 m\le1\Rightarrow q\ge8,\quad m\le0\Rightarrow q\ge10.
$$
Para $m\le0$, poniendo $E=(2q-18)r+6-q,\ D=q-p-w$, obtenemos
$$
 Dx\le pE,\quad Dz\le wE,\quad (q-p)x\le p((2q-18)r+6-p+L). \tag{4}
$$
La eliminación para las dos primeras cotas se hace combinando $qx\le p(s+E)$ y $qz\le w(s+E)$. Se usa también la tercera con las letras invertidas. Con $10\le q\le16,\ 1\le p,w\le7,\ p+w\le18-q$, resulta
$$
 s\le8r-16,\quad x\le7r,\quad \beta\ge3,\quad\alpha\le3\beta,\quad
 (5x-6L\le24r\ \text{o}\ 3x-7L\le14r-7).
$$
Por lo tanto, en ambos cortes, tras ordenar $A\ge B$, se tiene $A+B\le8r-19,\ A\le7r$ y la misma disyunción con $A,B$. El límite $V$ no recorta la primera cara. Para $T\le0$ basta $(r-2)(r+9)/9\ge7r/3$. Para $T\ge0$ se usa
$$
 (A-B)/3+(r-1/3)T(A,B)\le(r-2)(9r-10-A-B)/9 .
$$
Para comprobarla se sustituye $A$ por $(24r+6B)/5$ o $(14r-7+7B)/3$ en la diferencia derecha menos izquierda, que decrece en $A$. En cada caso el resultado crece con $B$ para los rangos correspondientes. Basta $B=1$ y expandir en potencias de $r-16$ o $r-21$, respectivamente para las dos fórmulas de $T$. Véanse `Hex.basic`, `coverPlane` y `clear`.

### Pasos con $m<0$

En cada corte ordenado se cumplen
$$
\begin{aligned}
 & A\le4r-5,\quad r<20\ \Longrightarrow\ A\le4r-6,\quad 5(A+B)\le24r-60,\\
 & B\le2r-4\quad\text{o}\quad5B\le12r-55,\\
 & B\le2r-8\quad\text{o}\quad5(A+B)\le24r-70,\\
 & 6A-5B\le20r+5\quad\text{o}\quad2A-3B\le6r .
\end{aligned}\tag{5}
$$
Son consecuencias de (4) con $10\le q\le15,\ p+w\le17-q$ y de sus reflejadas. La integridad aporta información. Por ejemplo, para $(5,11,1)$ el extremo $x=4r-5$ exige $5z=4r-5$, imposible para $16\le r<20$. Además, para $16\le r\le20$ las dos cotas de $5(A+B)$ implican respectivamente $A+B\le5r-16$ y $A+B\le5r-18$ cuando son aplicables.

En (5) se verifica $F(A)-F(B)\le T(A,B)$. Es una comparación lineal por trozos. Se puede usar para cada argumento el mínimo de las prolongaciones afines de los tramos de $F$. La verificación está en `Hex.plate` y `Hex.slope`. Con ello la primera cara no sufre recorte en los pasos con pérdida.

Para el pago queda
$$
 F(x)-F(x-\alpha)+F(z)-F(z-\beta)\ \ge\ 18-p-q-w. \tag{6}
$$
Indicamos una regla corta para verificarla. Sean $\ell_i$ las prolongaciones afines y $b_i$ el extremo derecho de su intervalo, con $b_i=+\infty$ en el último. Para $d_0>0,\ i\le j$ y $u\le b_j$,
$$
 F(u)-F(u-d_0)\ge \min_{i\le h\le j}\ell_h(u)-\ell_i(u-d_0).
$$
Si $u$ pertenece a uno de los tramos de $i$ a $j$, se usa $F(u-d_0)\le\ell_i(u-d_0)$. Si está más a la izquierda basta la pendiente del tramo $i$. Basta aplicar esta regla con $j=i,i+1$, añadiendo $i=2,j=4$ en la curva pequeña, numerando desde uno. Se usan $u=x,z$ y $d_0=\alpha,\beta$ respectivamente. La comprobación aritmética de (6) usa simetría para tomar $1\le w\le p\le6,\ w\le3,\ 10\le q\le15,\ p+w\le17-q$ y las cotas (1), (4), con $L,R\ge1$. Los módulos `HexGain` y `HexFines` verifican estas implicaciones en los dos rangos. La prueba distingue los valores posibles de los excesos, sin enumerar palabras, anchuras o rangos. La igualdad de (6) puede darse, por ejemplo, para $r=20$ y $p=w=3,\ q=11,\ x=z=45$.

### Pasos con $m\ge0$

Si $m=0$, la curva es creciente en sentido débil y el plano no aumenta porque $\alpha\le3\beta$. Se refleja el argumento para el lado negativo. El único cruce de signo posible no aumenta $G$.

Para $m\ge1$ las cotas de $q$ dan
$$
 2([R-x]_++[L-z]_+)\le5m,\quad \alpha-3\beta\le13m,
 \quad [p-w]_+\le9m,\quad14[p-w]_+\le9(16m+6-q).
$$
La última pareja implica $(r-2)[p-w]_+\le9c$, que controla la subida de $V$. La curva tiene pendiente máxima $38/100$ y por tanto su diferencia sube a lo sumo $m$. En $16\le r\le20$ vale $\alpha-3\beta\le11m$, excepto en $(p,q,w)=(10,8,1)$. En ese caso $s\ge22(r+1)/3$ y $4z\ge 10r+10-s$. Por ello $R+3z=s+2z-7\ge(26r+5)/3$ y $T(R,z)\le0$ en el rango considerado. Así el plano truncado sube a lo sumo $m$ en todos los casos.

Estas estimaciones pasan al mínimo y por reflexión al signo opuesto. En el cruce ascendente se usa $|P(A,B)|\le(1/3+(r-1/3)38/100)|A-B|$ y $(R-z)-(x-L)=m+18-3q$. El cruce descendente es inmediato porque $c\ge0$. Queda probada (3).

## 4. Una marca y la mejora de la reserva

Tomamos $e=1/r,\ X=ex,\ Y=ey,\ Z=ez,\ g=1-X/p,\ h=Y/q-1,\ b=1-Z/w,\ v=Y-9+3e$. Si el único corte marcado es $(R,z)$, entonces
$$
 we\le v\le pe,\quad -1\le h\le\min(g,b)\le1,\quad q\ge5,\quad
 X+Y+Z=18+(q-6)e .
$$
Denotemos por $J$ el coste de entrada,
$$
 J=pg^2/2+(X+v)(g-h)+M+2w(1+e+h)(b-h),\qquad
 M=(3q/2+2w)h^2-2(v-we)h.
$$
Vamos a probar $J\ge\max(0,2(p-8)/9)$. Sea
$$
 \delta=p(g-h)+w(b-h)=(p+w-q)(1-h)+2q-18-(q-6)e\ge0 .
$$
Como $0\le g-h\le1-h$, se tiene $J\ge M$ y $2J\ge ph^2+(1+h)\delta+2M$. Desarrollando esta última cota se obtiene
$$
 2J\ge p+w+q-18-(q-6)e+(18-2q+(4w-q-6)e)h+3wh^2. \tag{7}
$$

* Si $h\le0$ entonces $M\ge0$ y $q\ge9$. La parte de (7) en $w-1$ es no negativa porque $1+4eh\ge0$. Para $w=1$ el coeficiente de $h$ es no positivo. Por ello $2J\ge p-8-3e$, suficiente para $p\ge9$.
* Para $h>0$ y $q\le8$ se tiene $v-we\le qh+q-9+2e$. La desigualdad $2J\ge ph^2+2M$ da $2J\ge-3h^2+(4-8e)h\ge0$. También $qh\ge9-q-2e$ obliga a $h\ge7/64$. Si $p+w+q\le18$, entonces $\delta\le-(18-2q)h-(q-6)e<0$. Por integridad $p+w+q\ge19$. Para aplicar (7) se puede usar
$$
 2J\ge \max(1,p+q-17)-2e+(18-2q-10e)h+3h^2.
$$
Para $q=8$ basta la cota $h\ge7/64$ con $p\le10$ o $p\ge11$. Para $q=7$ se usa $h\ge15/56$ y para $q\le6$ se usa $h\ge23/48$. En cada caso resulta $2J\ge4(p-8)/9$.
* Para $h>0,\ q\ge9,\ p\le8$, de $v\le pe$ se sigue $q=9$, $h\le5e/9$ y, por $\delta\ge0$, $p+w\ge10$. En consecuencia $\delta\ge1-h-3e$ y $M\ge-2peh$, lo que basta.
* Para $h>0,\ q\ge9,\ p\ge9$, (7) da
$$
 2J\ge p-8-3e-11eh+3h^2+(q-9)(1-e-(2+e)h).
$$
Si $h\le2/5$ el último término es no negativo y $3e+11eh\le 7.4/16<5/9$. Si $h>2/5$, entonces $q-9\le pe$ y $pe\ge qh>18/5$. Usando $h\le1$ la cota inferior es al menos $p-8-14/16-9p/128$, suficiente porque $p>57$.

La prueba racional se encuentra en `Hex.bound`. Dado que $9r-10-R-z\le p-8$, concluimos
$$
 2(1+e)e V(R,z)=\frac{2(1-e-2e^2)}9[9r-10-R-z]_+\le J .
$$
Para la salida se refleja la misma estimación.

## 5. Reparto y reproducción

Con $T_0(x,p;y)=pg^2+(2(X+Y)-18+6e)g$, $U(x,p)=2(1+e)(p-X)$, $E_0(x,y)=T_0(x,p;y)+T_0(y,q;x)$ se tiene $T_0(x,p;L)+T_0(x,p;y)=U(x,p)$ y $E_0\ge0$ fuera de los cortes marcados. Esto último se deduce de las parejas y de $2(x+y)\ge d$.

Asignamos $2(1+e)e P$ a cada corte marcado y cero al resto. Con dos marcas se paga la variación del precio con $U(x,p)+U(y,q)+U(z,w)$ por (3). En la entrada se paga con $J=E_0(x,y)/2+T_0(y,q;z)+U(z,w)$ y en la salida con su reflejo. Sin marcas extremas el coste asignado es cero. Una marca impide marcar las dos posiciones siguientes. Así cada corte marcado entrega sus dos contribuciones una sola vez, un vecino entrega su coste una vez y los restantes entregan como máximo dos mitades. Las sobras son no negativas. Al sumar sobre el ciclo desaparecen los precios y
$$
 0\le\sum_i E_0(a_i,a_{i+1})=
 2(1+e)(3-e)\left(\sum_i a_i-6rn\right).
$$
`HexStep`, `HexLedger`, `HexCycle` y `HexFinal` formalizan la transferencia, el reparto, la suma periódica y la conclusión a partir de los contactos. No hay hipótesis sobre la mezcla de los pasos.

El paquete incluye dos módulos auxiliares anteriores y quince nuevos, con 47 consultas de axiomas sobre los teoremas nuevos. Solo se utilizan `propext`, `Classical.choice` y `Quot.sound`. Se reproduce desde la carpeta extraída con Lean 4.37.1 y Python 3.

```sh
sha256sum -c SHA256SUMS
sh reproduce30.sh
```

La reproducción recompila en un directorio temporal y compara los resultados. Los ejemplos se calculan aparte con aritmética racional. Para $r=16$ la palabra de contactos $(14,119,159,12,112,282,282)$ contiene el paso excepcional $(10,8,1)$ y alcanza la igualdad en (3). La palabra $(37,45,275,45,37,354,354)$ de $r=20$ alcanza (3) con pérdida.

La conclusión se limita a $t=6,\ r\ge16$. Se emplean comparaciones afines y alternativas aritméticas sobre excesos acotados. La prueba no requiere el inventario de certificados de la clasificación y no presupone monotonía entre multiplicadores.
