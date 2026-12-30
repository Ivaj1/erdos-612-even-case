# Erdős 612(ii) · Ocho desde el rango 200

**Ivaj · Nota CXXVII · Adenda a CXXV.** Con asistencia de IA en investigación, búsqueda de parámetros, formalización, controles y exposición.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultado

Sean $r\ge200$ entero, $d=24r-8$, $a_i,u_i$ enteros positivos con periodo común $N>0$ y
$$
 a_{i-1}+a_i+a_{i+1}=d+u_i,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le2r .
$$
Entonces
$$
                     \boxed{\sum_{i=0}^{N-1} a_i\ge8rN.}
$$
La palabra constante $a_i=8r,u_i=8$ alcanza la cota. El teorema de parejas es `E612.Aspen.byPairs`. Para los contactos originales, donde $1\le a_i\le 2d$, $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i ,
$$
se aplica `E612.Aspen.eight`. Se cuentan ambas posiciones vecinas con multiplicidad. Los contactos implican las parejas por `HalfCore.fromChecks`.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Para precisar la aplicación, en el código citado `eventual_iff` identifica la cota eventual con `Claim`. Una negación daría por `Scalar.width_iff` un periodo positivo, con un límite superior explícito de longitud que aquí no se necesita, y una palabra natural con suma estrictamente menor que $8rN$. El lema `Word.contacts` da el contacto en cada centro. Para $q>0,y>0$ la expresión natural $(y-1)\mathbin{/}q+1$, con división entera, es $\lceil y/q\rceil$. Como el techo $m$ satisface $m\le2r$, el producto $(2r-m)p$ se conserva al pasar a enteros y la resta natural de cada lado se convierte en la parte positiva correspondiente. La periodicidad y las ecuaciones de las ternas pasan a enteros sin truncamiento. Esto da las hipótesis exactas de `Aspen.eight`, que contradice el déficit. Al sustituir $d=8(3r-1)$ el coeficiente $(3r-1)/(rd)$ se reduce a $1/(8r)$. El lema de auditoría [`HeightAudit.words`](../checks/AuditHeight.lean) formaliza este paso desde las hipótesis naturales de la palabra hasta la cota para su suma. La identificación de estas hipótesis y de la suma con el código de grafos se comprueba por lectura. No se vuelve a compilar la parte de grafos.

Se reduce en cincuenta el rango suficiente de CXXV. La mejora tiene el coste de una recurrencia uniforme más larga. La demostración anterior se conserva en [CXXV](125-ocho-precio-de-altura.md) y se exporta por separado. Los nuevos módulos se agrupan en `E612.Aspen` y adaptan los 21 módulos de `E612.Alder` de CXXV. No se necesita CXXVI para esta mejora.

## 2. Cambio de la altura

Usamos las definiciones de CXXV, secciones 2 y 3, con $J=10000$, $D=J(A-B)$, $I=J(A+4B)-3000[A-8r]_+$ y
$$
 \begin{aligned}
 K(j)&=\min(3900j,\ 3000j+12600000r,\ 1800j+46200000r),\\
 H&=I+K(D)/3000.
 \end{aligned}
$$
Ahora los cambios de pendiente se producen en $14000r$ y $28000r$. Las pendientes son las mismas. Para escribir $K(j)=300(kj+100\ell r)$ se toman $(k,\ell)=(13,0),(10,420),(6,1540)$ sucesivamente.

Para los incrementos $u=q-w$, $v=q-p$, $s=u+v$ de CXXV, se sustituye la cota de la pareja en (4) por
$$
 B(p,q,w)=Jp(2q-24)+50\max(0,p(8-p),p(8-q)-uv).
$$
El cambio absorbe el error de ambos extremos porque $50r\ge J$. Se hace la misma sustitución en la otra pareja por reflexión. Los umbrales de los excesos y las dos desigualdades que definen la pendiente en (5) de CXXV no cambian. Se utiliza el mismo precio (6)–(7), incluida la corrección en $A>8r$ y el recorte por $W$.

El paso entre dos cortes, la división del coste en el cruce de la diagonal y la concatenación cíclica sólo emplean las pendientes, la concavidad, la representación entera de $H$ y las cotas de las parejas. La cota $H\le180000r$ en un extremo orientado de una pérdida sigue resultando de $5(A+B)\le36r$ y $K(D)\le3900D$. Todas estas afirmaciones se han vuelto a comprobar en los módulos de la variante.

## 3. Presupuesto

El objetivo de área se reduce a
$$
       3000h+F(h,56000r)\le547500000r\qquad (0\le h\le180000r).
$$
En $D_*=56000r$ se tiene ahora $K(D_*)=147000000r$. Por tanto en la sección 5 de CXXV se sustituye $402000000$ por $400500000$ y $547800000$ por $547500000$. La pérdida debida al menor rango aparece en el límite del recorte. Para $V=396W/(r-4)$ las comparaciones por tramos de `Aspen.rebate` dan
$$
 33Q\le37500000V,\qquad
 495000D+6589Q\le7350000000V
$$
en la salida superior de un paso de saldo $m\le0$ bajo las cotas anteriores. El máximo nulo se trata directamente en `openCap`. Al multiplicar la primera desigualdad por $r-200$ y añadir la segunda queda exactamente
$$
 495000D+11(3r-1)Q\le37500000(r-4)V.
$$
Esto mantiene el precio bruto bajo el límite en cada salida que lo requiere. El límite en la llegada inferior se comprueba por reflexión. La desigualdad para $m\ge1$ ya se verificaba desde 200.

Al proyectar las cinco restricciones en la sección 6 de CXXV se sustituye $10000\ell$ por $100\ell$ en la última fila de (14), según la nueva convención. Escribiendo $A(b)$ para la suma de las mayores pendientes exigidas en las celdas proyectadas, se itera
$$
        b_0=0,\qquad b_{i+1}=182500-\lceil A(b_i)/3000\rceil .
$$
Si una altura violara el presupuesto, $b_i r\le h$ implicaría $b_{i+1}r\le h$. La evaluación exacta da $b_{67}=180903>180000$, contradicción. La aritmética se divide en nueve grupos consecutivos por memoria. Los valores finales de los grupos son $83710,87703,101140,108806,114400,125111,148576,167489,180903$. Cada grupo usa la misma fórmula para los 431 candidatos previos a la proyección, independientemente de la longitud de la palabra y del rango.

El programa separado de Python verifica la misma suma por dos procedimientos y obtiene un incremento mínimo de 432. También comprueba una ampliación conservadora, que alcanza 180789 con incremento mínimo de 429. El programa auxiliar no interviene en el enunciado de Lean.

## 4. Por qué esta fórmula concreta no se puede prolongar hasta 150

Sea $r=150$, $d=3592$. Tomamos la palabra cíclica de periodo nueve
$$
 (7184,\ 7184,\ 1,\ 1080,\ 2520,\ 6,\ 1067,\ 7184,\ 7184).
$$
Sus excesos son $(17960,10777,4673,9,14,1,4665,11843,17960)$ y los techos de las razones son $(1,1,1,120,180,6,1,1,1)$. Cumple los contactos, con las dos contribuciones laterales, y el superávit es **22610**. Son `Aspen.whole` y `Aspen.surplus`.

Los cortes $S=(1080,1)$ y $T=(1067,6)$ están marcados. Sus tres excesos interiores son $(9,14,1)$, así que $m=0$ y el coste exigido es $c=-6$. Aplicamos, sin cambiar los coeficientes, la definición del precio de esta adenda. Se tiene
$$
 P(S)\le W(S)=205495/22,\qquad W(T)=103003/11 .
$$
En la llegada, $D=10610000,\ H=19586000$ y la altura $h=12900000$ está disponible. Basta un solo candidato de la envolvente para obtener
$$
 \begin{aligned}
 F(h,D)&\ge47196273582,\\
 Q(T)&\ge47196273582+3000(12900000-19586000)=27138273582,\\
 P_0(T)&\ge2110422473053/225000000>W(T).
 \end{aligned}
$$
Para la primera línea, `AspenPieces.lean` da 18 subintervalos. En los primeros 17 se exhibe una terna y un testigo racional $Y$ afín en $j$, que satisface (4) de CXXV con el nuevo presupuesto de parejas en todo el subintervalo. Se aplica (5) de CXXV a ese testigo. En el último basta la pendiente 1800. `Aspen.ascent` suma los 18 límites inferiores por telescopaje. El control independiente de Python obtiene 43218273582 antes de la cola y suma $1800(10610000-8400000)$ en ella.

Por el recorte $P(T)=W(T)$ y, por tanto,
$$
                    P(T)-P(S)-c\ge643/22>0.
$$
El teorema `Aspen.obstacle` lo expresa en las unidades enteras del precio. La definición se ha evaluado fuera del rango donde se demostró la transferencia. La palabra demuestra que **el precio concreto** falla incluso en un paso neutro admisible. Por su superávit, satisface holgadamente la cota de media. El ejemplo tampoco fija el primer rango donde podría funcionar el precio.

## 5. Reproducción

Desde `notes-125-127`, con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, ejecutar en un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 127 nota-127
cd nota-127
sha256sum --quiet -c SHA256SUMS
sh reproduce134.sh
sh reproduceLimit134.sh
~~~

La primera sesión comprueba el resultado desde 200. Recompila 32 módulos, 21 de ellos adaptaciones de CXXV. De las 97 consultas de axiomas, nueve no usan axiomas, una usa sólo `propext` y 87 usan `propext`, `Classical.choice` y `Quot.sound`. La segunda prueba el límite de la fórmula. Recompila 23 dependencias compartidas y dos módulos adicionales. De las 26 consultas, 25 usan los tres axiomas estándar y una sólo los dos primeros. Las dos sesiones comprueban también las salidas de los programas racionales. Véanse [LVII](../../notes-21-103/notes/057-siete-150.md), [CXXV](125-ocho-precio-de-altura.md) y [CXXVI](126-union-de-precios-por-niveles.md). Los módulos comunes entre los guiones de esta entrega mantienen exactamente los mismos bytes.

La prueba de ocho es uniforme con aritmética finita explícita. No se afirma un umbral necesario en 200. La clasificación desde 2000 por combinación de lemas ya descrita en CXXV se mantiene. Para nueve, la unión por niveles de CXXVI conserva su rango. Los rangos inferiores, las excepciones de diez y la eliminación de toda la aritmética finita restante siguen abiertos en el objetivo puramente analítico.
