# Erdős 612(ii) · Transporte entre marcas de anchura variable

**Ivaj · Nota CXVII.** Con asistencia de IA en investigación matemática, programación, verificación y exposición. [CXV y CXVI](../../notes-115-116/README.md) contienen la reducción a reservas compartidas. Se usa la misma ley de contactos. Los ejemplos de diez y los recorridos de control proceden de [CI](../../notes-21-103/notes/101-tres-precios-en-doce.md).

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## Resultado y alcance

Escribimos $d=(3r-1)t$ y $m=rt$. Sea $a$ una palabra admisible de periodo $N>0$. Llamamos marca a una posición con $a_i\le D$. No se fija su clase módulo tres. **En cada una de las condiciones siguientes se prueba que $\sum_{i=0}^{N-1}a_i\ge mN$.** La frecuencia se exige en cada ventana consecutiva de la longitud indicada, con todos los inicios de la prolongación periódica. Se permiten varias marcas en una misma ventana.

| Multiplicador y rango | Cota $D$ | Frecuencia suficiente | Teorema de `E612.Ivy` |
|---|---:|---|---|
| $t=2s+1,\ s\ge1,\ r\ge s+1$ | $r-1$ | Una marca en cada tres capas | `oddAll` |
| $t=2s,\ s\ge1,\ r\ge2,\ 2r\ge3s-1$ | $s$ | Una marca en cada tres capas | `evenAll` |
| $t=9,\ r\ge16$ | $r-6$ | Una marca en cada cuatro capas | `nineFour` |
| $(r,t)=(12,10)$ | $5$ | Una marca en cada cuatro capas | `twelveFour` |

En nueve se pueden usar ambas condiciones por separado. Al pasar de tres a cuatro cambia la anchura admitida. Para siete la primera fila se inicia en cuatro y para ocho la segunda en seis. Se admite cualquier periodo y cualquier mezcla de separaciones permitidas.

Hay además una desigualdad para **toda la vuelta** si existen marcas pero pueden estar arbitrariamente separadas. Un precio explícito en dos anchuras reduce la cuenta a los huecos entre marcas consecutivas de distancia al menos cuatro. Se conserva una reserva a la entrada de los tramos cortos. El precio admite redondeos con fase común. En los dos diseños de cuatro capas, con los parámetros de las dos últimas filas, cada hueco de distancia cuatro tiene cuenta no negativa para toda fase. Por ello, en una palabra deficitaria con alguna marca, la suma de las cuentas de los huecos de distancia al menos cinco tendría que ser negativa para **cada** fase. Los huecos pueden compartir extremos.

**Límite.** Quedan los ciclos sin marcas y la suma sobre huecos largos. Un ejemplo de nueve muestra por qué no se puede combinar sin más la anchura más amplia con el nuevo argumento de distancia cuatro. No se concluye que valga la desigualdad para toda palabra de los parámetros de la tabla. La demostración puramente analítica de toda la clasificación sigue abierta.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Hipótesis y giro de tres capas

Los parámetros $r\ge2,t\ge1$ son enteros. Escribimos
$$
 1\le a_i\le2d,\quad u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\qquad
 k_i=\lceil a_i/u_i\rceil\le 2r .
$$
Se exige
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Los vecinos se toman con multiplicidad. Son los datos de `Ivy.Input`. Se reconstruye la capa de cada índice a partir de los contactos en `inputWalk`. De CXV se usa la desigualdad de parejas
$$
       a_i u_{i+1}+a_{i+1}u_i\le 2r u_i u_{i+1}.
$$
Consideremos cinco anchuras consecutivas $x,a,b,y,z$ con excesos interiores $p,q,v$. Escribimos
$$
 T=2r-1,\qquad d=TQ+M,\qquad C=T(Q+1).
$$
Tomamos $Q\ge\max(t,2)$, $1\le M\le2r$ y $x,y\le M$. Introducimos $h=M-x,\ g=M-y$. Las relaciones básicas son
$$
 0\le h,g\le T,\quad h-g=q-p,\quad a+b=TQ+q+g=TQ+p+h,\quad z=a+v-q.
$$
La pareja central da
$$
 \mathcal S=(T+1)pq-aq-bp\ge0,\qquad
 a(q-p)\le p\{T(q-Q)-g\},\quad
 b(p-q)\le q\{T(p-Q)-h\}.                                      \tag{1}
$$

### Transporte cuadrático

Sea
$$
 \phi(a,h)=[a-h]_+^2-a^2.
$$
Para $a,h\ge0$ se tiene $-2ah\le\phi(a,h)\le0$ y $\phi(a,h)\le h^2-2ah$, con igualdad en la última si $a\ge h$. La función es no creciente en las dos variables. Se prueba
$$
 \boxed{\phi(z,g)-\phi(a,h)+g+|h-g|\le 2C(q-Q).}                    \tag{2}
$$
En esta desigualdad basta $z\ge0$. No interviene un límite sobre la variación de las anchuras aparte de los datos escritos.

Sin el truncamiento se tiene la identidad
$$
 (g^2-2zg)-(h^2-2ah)
 =2Tp(q-Q)-2vg-(h-g)^2-2\mathcal S .                           \tag{3}
$$
Si $q\le Q$, (1) implica $p\ge q$. Si también $p\le Q$, se deduce $p=q=Q$ y $g=h=0$. En cualquier otro caso con $q\le Q$ se tiene $p\ge Q+1$. Además $h\le a$, ya que $a<h\le g$ contradiría $a(p-q)\ge pg$. En (3) el truncamiento sólo puede bajar la diferencia. Sirven $p(q-Q)\le(Q+1)(q-Q)$ y $(h-g)^2\ge|h-g|$, la última por integridad.

Si $q>Q$, con $h\le a$ y $p\le Q+1$ se aplica de nuevo (3). Para las otras posibilidades usamos las siguientes cotas.

* Si $a\le h$ o $p\ge q$, el aumento de $\phi$ no supera $2(q-1)h$. Para $p\ge q$ se tiene $g\ge h$, y bajar la primera variable a lo sumo $j=q-1$ aumenta $\phi$ a lo sumo $2jh$. Esto se obtiene de las expresiones $-a^2$ y $h^2-2ah$ a ambos lados de $a=h$. Si $a\le h$ y $j\le a$, se pueden bajar las dos variables a $a-j,h-j$, pues $z\ge a-j,\ g\ge h-j$. La diferencia vale $2ja-j^2$. Si $j>a$ basta $\phi(z,g)\le0$. Ahora $q-1\le Q(q-Q)$ y $g+|h-g|\le2T$ dan (2).
* Si $h\le a$ y $Q<p\le q$, la diferencia entre $2C(q-Q)$ y el lado izquierdo de (3) es
$$
 2\{C(p-Q)-(p-1)h\}+2(b-1)(h-g)+2(v-1)g+(h-g)(2T-h-g).
$$
El primer término aporta al menos $2T$ porque $p-1\le Q(p-Q)$. Los demás son no negativos. Con el truncamiento sigue valiendo (2).

Las pruebas son `threshold`, `contactFormula`, `paid`, `forward` y `transport`. En una secuencia de estos giros, (2) conserva íntegro el término de los extremos y penaliza los cambios de anchura. No se requiere monotonía.

## 2. Precio entero para las reservas compartidas

Sea $c\in\mathbb Z$ y $A=[a]_+$. Se toma
$$
 F_c(a,x)=\left\lfloor
 \frac{2C((Q-t)A+c)-(t-1)\phi(A,M-x)}{2C(Q-1)}
 \right\rfloor .
$$
Para $1\le x\le M$ es no decreciente en $a$. Si $1\le x,y\le M$ y se dan las dos pruebas interiores de $x,a,b,y$, para **todo** $z\ge a+1-q$ se cumple
$$
             F_c(a,x)-F_c(z,y)\le q-t.                            \tag{4}
$$
En (2) se usa $v=[z]_++q-a\ge1$ y como anchura de llegada $[z]_+$. Antes de redondear, la diferencia de numeradores más
$$
        (t-1)(g+|h-g|)+2C(Q-t)(v-1)
$$
no supera $2C(Q-1)(q-t)$. Como la cota del cociente es entera, se pueden redondear ambos valores por defecto. Son `surplus` y `passage`.

En el extremo de CXV con anchura de frontera $x$ y primera anchura interior $a$, definimos
$$
              G(x,a)=F_c(a,x)-F_c(d+1-x-a,x).
$$
En un paso $x,a,b,y$ de coste $p+q-2t$ se usa (4) en los dos sentidos, con $z=d+1-y-b=a+1-q$ en la ida. Por tanto
$$
         G(x,a)+G(y,b)\le p+q-2t.
$$
Dos extremos compatibles en la misma anchura $x$ tienen primeras anchuras $a,a'$ con $a+a'\ge d+1-x$. Por monotonía, $G(x,a)+G(x,a')\ge0$. Un extremo reflejable tiene así precio no negativo. Esto verifica las desigualdades de reserva, transferencia y demanda de CXV en la franja $x,y\le M$ (`hinge`, `safeCost`, `edgeCost`, `stepCost`, `needCost`). Se entiende el precio en unidades ordinarias. **Esta comprobación no cubre una cadena que pase por fronteras mayores que $M$.** Para cambiar la posición de la marca usamos ahora la anchura acumulada directamente.

## 3. Un saldo que admite cambios de posición

Elegimos $D\le M$ y enteros positivos $U,V,W$ con $V\ge U$, $2CW=3U-V$. En el índice $i$ usamos
$$
 \begin{aligned}
 L_i&=3U\sum_{k=1}^i(a_k-m),\\
 P(x,a)&=Va-W\phi(a,M-x),\\
 B_i&=L_i+P(a_i,a_{i+1}),\\
 R_i&=\begin{cases}
 \min\{B_i,L_{i+2}+V(D+1)\},&a_{i+2}\le D,\\
 B_i,&a_{i+2}>D .
 \end{cases}
 \end{aligned}                                                    \tag{5}
$$
El término con anticipación de dos capas evita gastar dos veces una misma reserva. Un índice marcado está preparado para el nivel $b$ si $R_i\ge b$.

Los parámetros comprobados son los siguientes. Siempre $T=2r-1$, $C=T(Q+1)$.

| Caso | $Q$ | $M$ | $D$ | $U$ | $V$ | $W$ |
|---|---:|---:|---:|---:|---:|---:|
| Impar $2s+1$ | $3s+1$ | $r+s$ | $r-1$ | $2C$ | $2C$ | $2$ |
| Par $2s$ | $3s$ | $s$ | $s$ | $4rC$ | $2(2r+1)C$ | $4r-1$ |
| Nueve desde 16 | $13$ | $r+4$ | $r-6$ | $2C$ | $2C$ | $2$ |
| Doce con diez | $15$ | $5$ | $5$ | $10304$ | $11040$ | $27$ |

La última fila es una elección adicional en el mismo rango, con $V/(3U)=5/14$. Las condiciones de las dos primeras filas son las del enunciado. Los cuatro conjuntos de desigualdades polinómicas se verifican en `odd`, `even`, `nineWide` y `perfect`. No se recorre una lista de rangos.

### Tres reglas

Para los cuatro diseños se prueban las siguientes reglas.

**Distancia tres.** Si $i,i+3$ son marcas, incluso con otras marcas interiores,
$$
                       B_{i+3}\ge B_i+V(u_{i+3}-1).                 \tag{6}
$$
En las letras de (2), $L_{i+3}-L_i=3U(q-t)$ y $z-a=v-q$. Se usa (2) multiplicada por $W$ y $(3U-V)Q+V\ge3Ut$. El sobrante incluye $W(g+|h-g|)$. Es `payThree`.

**Distancia uno.** Si $i,i+1$ son marcas, $B_{i+1}\ge B_i$. Para $x=a_i,y=a_{i+1},z=a_{i+2}$ tenemos $z\ge d+1-x-y$, $h=M-x,\ g=M-y$. Definamos
$$
 J=U-2WD,\qquad K=W(2(d+1-2D)-(M-1))-U.
$$
Ambos son no negativos. Usando $\phi(z,g)\le g^2-2zg$ y $\phi(y,h)\ge-2yh$ se obtiene
$$
 B_{i+1}-B_i\ge U(1-t)+(V-U)(d+1-3D)+Jh+Kg.
$$
Basta sustituir $h,g\ge M-D$. La cota resultante es no negativa por la condición `singles` de `Design`. Véase `payOne`.

**Distancia dos.** Si $i,i+2$ son marcas con anchuras $x,y$ y capa intermedia de anchura $a$ y exceso $p$, entonces $p\ge Q$. En efecto, $d-2D\le a-p\le Tp$ y $d-2D>T(Q-1)$. Además
$$
 L_{i+2}-L_i=3U(m-x+p-t)\ge0 .
$$
Si la anchura anterior a $x$ es mayor que $D$, se tiene
$$
          B_i\le L_{i+2}+V(D+1)+V(u_i-1).                          \tag{7}
$$
Para verlo, se usa $D+1-a+u_i-1\ge 2D+1-d+x$. Restando $B_i$ al lado derecho y aplicando $-\phi(a,h)\le2ah$, $a\le d+p$, la diferencia se acota por abajo mediante
$$
 U(3p-2t+1-2(M-D))-(V-U)d-2WMp+2(U-Wd)h.
$$
En los cuatro diseños $U\ge Wd$, $3U\ge2WM$ y el resultado es no negativo en $p=Q$ aun omitiendo el último sumando. La primera opción de `intake` usa la cota suficiente $4WM\le U$. La otra conserva el coeficiente exacto, necesario para el diseño especial de doce. Son `high` y `startTwo`.

### Por qué no hay doble cómputo

Supongamos que $i\le j$ son marcas, $a_{j+1}>D$ y la distancia entre marcas sucesivas de $[i,j]$ es a lo sumo tres. Entonces
$$
                              B_j\ge R_i .                         \tag{8}
$$
Fijemos $b=R_i$. Si se da un salto de tres desde un índice con $B\ge b$ y la penúltima capa del salto tiene anchura mayor que $D$, la llegada está preparada. En efecto, (6) aporta el término que consume (7) si se necesita la segunda condición de (5).

Se procede por inducción en la distancia pendiente desde una marca preparada.

* Si hay otra marca a distancia uno, a distancia dos no la hay, pues $3D\le d$. Podemos terminar en la primera por la regla de distancia uno. Si hay una marca a distancia tres, se salta directamente a ella. En otro caso se avanza uno y después tres. La hipótesis sobre separaciones asegura la existencia de ese último salto si aún no se ha terminado.
* Sin marca a distancia uno, si tampoco hay marca a distancia dos se avanza tres.
* Con marca a distancia dos y ninguna a distancia tres, la segunda condición de (5) da $B_{i+2}\ge b$, pues $P(a_{i+2},a_{i+3})\ge V(D+1)$. Si hiciera falta la segunda condición en $i+2$, basta $L_{i+4}\ge L_{i+2}$ por la regla de distancia dos.
* Con marcas a distancias dos y tres, la de distancia dos no puede ser la última, ya que a $j$ sigue una capa mayor que $D$. Saltamos tres por (6). Si hay marca en $i+5$, se necesita $L_{i+5}+V(D+1)\ge b$. Se conserva la segunda condición anterior, porque $L_{i+5}-L_{i+2}=3U(u_{i+4}-t)\ge0$ por $u_{i+4}\ge Q$.

Esto demuestra (8) para cadenas de cualquier longitud, incluyendo separaciones consecutivas de dos y alternancias de una y dos. En Lean son `clear`, `byTwo`, `byBoth` y `route`. Si toda terna contiene marca, elegimos una a la que sigue una capa mayor que $D$. Siempre existe, pues no puede haber tres marcas consecutivas. Se empieza allí y se termina en el mismo lugar tras $k$ vueltas. El único gasto inicial posible $B_i-R_i$ es fijo, mientras que un déficit se repetiría $k$ veces. Así se obtiene la primera parte de la tabla.

## 4. Suma de los huecos largos en una sola vuelta

Sean $i<j$ marcas consecutivas con $j-i\ge4$. Para un desplazamiento entero común $c$ definimos
$$
 \Gamma_c(i,j)=
  \left\lfloor\frac{R_j+c}{3U}\right\rfloor-
  \left\lfloor\frac{B_i+c}{3U}\right\rfloor .
$$
Si hay al menos uno de esos huecos, se tiene en una vuelta
$$
 \boxed{\displaystyle\sum_{j-i\ge4}\Gamma_c(i,j)\ \le\
        \sum_{\ell=0}^{N-1}a_\ell-mN \qquad(c\in\mathbb Z).}       \tag{9}
$$
Entre la llegada $j$ y el inicio $i'$ del hueco largo siguiente se aplica (8). Siempre se cumple $a_{i'+1}>D$. El tramo intermedio puede ser vacío. El redondeo común conserva $R_j\le B_{i'}$. Empezamos en la salida de un hueco largo, donde $R_i=B_i$ porque $i+2$ no está marcado. A la vuelta todos los precios de anchura se repiten y el incremento de $L$ es exactamente $3U(\sum a_\ell-mN)$. Esto justifica el redondeo incluso con valores negativos. Los teoremas `firstSpace` y `splitAll` construyen los tramos por el primer fallo de cobertura. `jointBound` conserva la suma sin redondear, `whole` y `oneLoop` dan (9). El teorema `debtLoop` enuncia la obstrucción en toda palabra deficitaria con al menos una marca. El índice inicial sirve simultáneamente para todos los $c$.

Una cuenta negativa aislada no refuta la cota. El miembro izquierdo es una cota inferior. Por ejemplo, para $r=30,t=9,D=29$ la palabra admisible
$$
 1602,1602,733,29,40,736,40,29,733,1602,1602
$$
tiene superávit $5778$. Entre las dos marcas de anchura 29, a distancia cuatro, se tiene $R_j-B_i=-5964$ y $3U=4956$. La cuenta redondeada con $c=0$ vale $-1$. El otro hueco aporta $5779$. El control en `controls124.py` se complementa con `sampleInput`, `sampleGap` y `sampleSigns` en [AuditDensity.lean](../checks/AuditDensity.lean). Para la regla de cuatro capas de la tabla se usaría $D=24$. Esta misma palabra no tiene marcas con ese umbral.

## 5. Pago de todos los huecos de distancia cuatro en los dos diseños de cuatro capas

En las dos últimas filas de la tabla usamos las seis anchuras $x,a,b,z,y,f$, con marcas en $x,y$ y ninguna entre ellas. Sean $p,q,s,v$ los excesos de $a,b,z,y$. Tenemos
$$
 a=y+q-s,\qquad z=x+q-p,\qquad
 b=d-x-y-q+p+s,\qquad f=d+v-z-y.
$$
La tercera capa $b$ obedece $b\le2rq$ y
$$
 q(a+z)\le(p+s)(2rq-b).                                          \tag{10}
$$
La ganancia de altura hasta $y$ es $3U(q+y-t-m)$. Vamos a demostrar
$$
                 B_{i+4}-B_i\ge V(v-1).                           \tag{11}
$$
La capa $z$ supera $D$, así que (7) convierte (11) en $R_{i+4}\ge B_i$. De aquí $\Gamma_c(i,i+4)\ge0$ para toda fase.

### Nueve

Sea $r\ge16$, $D=r-6$, $M=r+4$, $C=14(2r-1)$, $U=V=2C$, $W=2$. Primero $p+q+s\ge19$. Si $p+s\le18-q$, por $a,z\ge r-5$ y (10) se tendría
$$
 q(2r-10)\le(18-q)(2rq+q-25r-5).
$$
La diferencia del miembro izquierdo y el derecho es
$$
 (r-16)\big((q-15)(2q-29)+15\big)+(q-15)(33q-482)+60>0 .
$$
Los dos productos de factores lineales son no negativos en los enteros. Esta es la prueba de `belowNine`.

Sean $h=M-x,\ g=M-y$, ambos al menos diez. Al restar $V(v-1)$ de la ganancia de $B$ y dividir por dos queda
$$
 C(p+q+s-35+h-g)+\phi(a,h)-\phi(f,g).
$$
Si $q\le10r$, esto se acota por abajo mediante
$$
 C(p+q+s-35)+(C-2a)h+(2f-g-C)g.
$$
Se tiene $2f-g\ge50r-2q$, $2a\le 2r-14+2q$. Los dos coeficientes de $h,g$ son no negativos. Poniendo diez en ambos lugares basta
$$
 C(p+q+s-35)+10(48r+14-4q)\ge0.
$$
Como $q\le p+q+s-2$ y $C>40$, basta usar $p+q+s=19,\ q=17$ en el miembro derecho de la estimación, que da $32r-316>0$.

Si $q>10r$, bastan $\phi(f,g)\le0,\ \phi(a,h)\ge-2ah$, $a\le2d$ y $h\le r+3$. Se obtiene como cota inferior
$$
 C(9r-36)-108r(r+3)>0\qquad(r\ge16).
$$
Estas comparaciones se prueban en `jumpNine`.

### Doce con diez

Ponemos $D=M=5$, $U=10304,V=11040,W=27$. De $b\le24q$ se obtiene $q\ge14$. Si $15(p+s)+12q<210$ necesariamente $q=14,\ p=s=1$. La pareja $a,b$ exigiría $14a+b\le336$, imposible con $a>5$ y $b=350-x-y-q+p+s$. De aquí
$$
                  15(p+s)+12q\ge210 .
$$
Escribimos $h=5-x,g=5-y$. Al restar $V(v-1)$ de la ganancia de $B$ queda
$$
 736\big(15(p+s)+12q-210+h+2g\big)
 +10304(h-g)+27\big(\phi(a,h)-\phi(f,g)\big).
$$
Si $q\le40$ sirven $10304-54a\ge0$ y $54f-27g-10304\ge0$, junto con las dos desigualdades básicas para $\phi$. Si $q>40$ se aplican $a\le700$, $0\le h,g\le4$, $\phi(f,g)\le0$ y $\phi(a,h)\ge-2ah$. Son `belowTen` y `jumpTwelve`.

Finalmente, `payFour` verifica el empalme con (7), `shortBill` el signo tras redondear, y `longer` extrae un hueco de distancia al menos cinco en cualquier vuelta con suma negativa en (9). Esto demuestra las dos últimas filas de la tabla. La prueba conserva los signos al cambiar de clase módulo tres.

## 6. Los redondeos en doce y los ciclos vecinos

En el diseño especial de doce, $3U=30912=14\cdot2208$ y $V=5\cdot2208$. Cuando $a_i=5$, para $c=2208(e-5\cdot173)$ el precio redondeado de $B_i$ menos la anchura acumulada ordinaria es exactamente
$$
                       P_e(x)=\left\lfloor\frac{5(x-173)+e}{14}\right\rfloor ,
      \qquad x=a_{i+1}.
$$
Esto vale para todo entero $e$ por `markPhase`. La cuenta de un hueco entre dos marcas de cinco con $a_{j+2}>5$ se reduce a su coste en anchuras más $P_e(a_{j+1})-P_e(a_{i+1})$ por `cleanCharge`. Con $e=3,10$ la suma de los dos precios es la expresión $U_3$ de CI en su dominio $160\le x\le173$. Los precios $P_e$ del presente cálculo están definidos para todo entero $x$.

En la palabra de 122 capas de CI se obtienen los dos huecos siguientes.

| Distancia | Anchura siguiente inicial | Anchura siguiente final | Coste en anchuras | Cuenta para $e=3$ | Cuenta para $e=10$ |
|---:|---:|---:|---:|---:|---:|
| 16 | 62 | 284 | $-79$ | 0 | 0 |
| 28 | 102 | 244 | $-51$ | 0 | 0 |

Las dos restas se verifican en `equalityPair`. En los tramos entre estos huecos hay trece giros por tramo con $p=q=15,\ v=1$ y anchura de marca cinco. La anchura siguiente baja catorce en cada uno y el precio baja cinco. Esto explica la igualdad de los dos empalmes. La identificación de los huecos concretos, los contactos y el recorrido de los ejemplos se comprueban en Python. Esta constatación no es una prueba universal para los huecos largos de doce.

Los dos precios dan las doce igualdades de los grupos de CI y un solo sobrante de una unidad en sus seis conexiones. En las palabras negativas de diez de CI para $r=10,11,13,14,15,16$, al evaluar la misma fórmula de fase en los extremos de cinco, la suma de las cuentas de los huecos largos es $-1$ en los seis casos y con ambos redondeos. Fuera de doce esto es un control numérico de esos ejemplos. No se usa la validez de `perfect` en ningún otro rango.

**Precisión sobre CI, sección 3.** En el orden de conexiones de aquella exposición, los costes directos son $-3,2,-1,4,4,-1$. Para $173\to168$ y $161\to164$ deben leerse $2$ y $-1$, respectivamente. Son los valores de [SlateTests2](../../notes-21-103/src/S/SlateTests2.lean) que usa [SlateSix](../../notes-21-103/src/S/SlateSix.lean). Al sumar $P_3(y)-P_3(x)$ se obtiene una unidad en la última conexión y cero en las demás. Con $P_{10}$ la unidad está en $168\to171$. Véase la [reconstrucción de las rutas](../checks/phases.py).

## 7. Alcance y reproducción

La parte general sobre palabras está formalizada para los cuatro diseños. En particular, para $t=9,r\ge16$ un hipotético déficit exigiría cuatro anchuras consecutivas de al menos $r-5$ y también tres consecutivas de al menos $r$, posiblemente en otra posición. En doce con diez exige cuatro consecutivas de al menos seis. En presencia de marcas del diseño de cuatro capas, el saldo total de los huecos restantes debe ser negativo en todas las fases. La aparición de una sola de esas configuraciones no es suficiente para deducir un déficit. En particular siguen pendientes las palabras sin marcas y el pago de la suma restante. Los casos de multiplicadores inferiores quedan sujetos a las condiciones de la primera tabla salvo donde ya se disponga de otros argumentos.

La exportación contiene 78 módulos de prueba para Lean 4.37.1 con biblioteca estándar, 29 de ellos nuevos, el fichero de consultas, su salida y los controles en Python. Desde `notes-117-118`, con Lean en la ruta de ejecución, Python 3.10 o posterior y una consola POSIX, se ejecuta

~~~sh
set -e
python3 verify.py --export 117 nota-117
cd nota-117
sha256sum --quiet -c SHA256SUMS
sh reproduce124.sh
~~~

Se recompilan las fuentes en un directorio temporal vacío. Se contrastan 95 consultas de axiomas, 92 con sólo `propext`, `Classical.choice` y `Quot.sound`, una con sólo `propext` y dos sin axiomas. `controls124.py` comprueba los contactos de los siete ciclos de CI, los dieciocho recorridos de fase y cuatro ejemplos de nueve. No se usan estos cálculos como premisas en Lean. La equivalencia anterior con los grafos se cita en el primer apartado. No se ha recompilado la certificación global.

La [nota CXVIII](118-densidad-de-ventanas.md) cuantifica el papel de las ventanas sin marca cuando $t=9$ y $r\ge16$.
