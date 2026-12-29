# Erdős 612(ii) · Transporte de precios verificado en el núcleo de Lean

**Ivaj · Nota XCIX.** Asistencia de IA en investigación, formulación, programación, formalización y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 99`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 99 --export nota-99` y entre en `nota-99`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Teorema y dependencia lógica

Para $r\ge10000$ entero y $t=9$, toda palabra admisible de periodo $N>0$ cumple
$$
 \boxed{\sum_{i=0}^{N-1}a_i\ge9rN.}
$$
Hay igualdad para $a_i=9r$, $u_i=9$. El teorema formal es `E612.Tarn.nineWords`. Las hipótesis que se consultan con `#check` son la periodicidad y positividad de las dos sucesiones, la relación de las ternas y `HalfCore.Checks`. Se admite cualquier longitud. El coste del paso de cruce se reparte como en XCIII y XCVII. No hay hipótesis de cobertura, precio ni comportamiento de los pasos de suma 27 o 28.

Se cierra en Lean la premisa `Headland.scalar` de XCVIII. El argumento emplea una fórmula uniforme con sumas finitas y redondeos enteros que el núcleo evalúa sobre ocho intervalos fijos y una semirrecta. No hay datos externos, ni certificados por rango, ni un bucle hasta un parámetro de la clasificación. **Sí hay comprobación aritmética finita** de ternas y sumas de niveles. Por ello se distingue este resultado de una prueba analítica que prescinda incluso de esa enumeración. No se resuelve aquí la clasificación completa.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Trabajamos con $d=27r-9$ y enteros positivos $a_i,u_i$ de periodo $N>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad j_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{s=i\pm1}[a_s-(2r-j_i)u_s]_+\le j_i u_i.
$$
Los vecinos se cuentan con multiplicidad. El déficit sería $\sum_{i=0}^{N-1}a_i<9rN$.


## 2. Cobertura de todos los contactos

Se usan la notación y las secciones 2 y 3 de XCVIII. Allí se demostró que bastaba construir, para todo entero $\rho\ge10^9$ y entero $b$ con $a=b/\rho\ge-5/4$, dos primitivas con cotas locales y tres primitivas mayorantes. La variable $d$ recorre la malla $j/(1000\rho)$ de 0 a $8.5$. El precio es $\theta=51$ para $a\le3$ y $\theta=37$ para $a\ge3$, con ambas elecciones válidas en la igualdad.

En lo sucesivo $A,B$ designan los extremos **multiplicados por cuatro**. Para $A<B$ son consecutivos en
$$
 -5,\quad 4,\quad 12,\quad 24,\quad 32,\quad 48,\quad68,\quad96,\quad140.
$$
Se toma $u=B\rho-4b$, $v=4b-A\rho$, $n=B-A$. En la semirrecta $a\ge35$ se toma $A=B=140$, $u=\rho$, $v=0$, $n=1$. Siempre
$$
 u,v\ge0,\quad n>0,\quad u+v=n\rho,\qquad Au+Bv\le4nb
$$
con igualdad en la última para $A<B$. La posición de una caja $(l,h,L,H)$ se describe por
$$
 lu+Lv\le10nj\le hu+Hv.
$$
Los extremos nominales se miden en diezmilésimas. Una caja puede estar vacía en uno de los extremos del tramo. No se reemplaza una anchura negativa por su opuesta.

Se consideran los contactos `Headland.Fit` que admiten un múltiplo entero positivo $k$ de $(\rho,b,j)$ y una altura auxiliar $y\ge0$. Es esencial que la regla de cobro se aplique con **el mismo precio** para todos los múltiplos. Esta propiedad permite integrar sobre cada segmento, incluido el corte fraccionario final. Se tiene $p,w\ge1$, $11\le q$, $p+q+w\le30$. Con $m=p+q+w-27$ se exige $m\ge2$ si $q=11$ y $m\ge1$ si $q\le13$. Por tanto $s=2q-p-w>0$. Ponemos
$$
 g=\max(0,-\lfloor1000\theta m/s\rfloor),\qquad
 f=-\lfloor1000(\theta m-2(q-w)+13(q-p))/s\rfloor.
$$
Las diferencias $\Delta F\le-f$, $\Delta M\ge g$ pagan el contacto por simple multiplicación por $s$. Si $g=0$ y $f\le-3000$ bastan las cotas generales.

Los demás contactos contribuyen una caja. Las filas de la proyección son de la forma
$$
 i(10njk)+e(10ny)\le(c_Au+c_Bv)k .
$$
Para $y\ge0$ se toma $(0,-1,0,0)$. Para las dos parejas se usan $(q-p,q-2p,C_p,C_p)$ y $(-w,q-2w,C_w,C_w)$ con
$$
 C_z=10000z(2q-27)+
 \begin{cases}20&m\le0,\\1000&m>0.\end{cases}
$$
Se añaden para $A<B$ las filas $(i,e,c_A,c_B)$ definidas por las siguientes ternas $(i,e,c_T)$
$$
 (-7,-15,-490000+2500T),\quad(-24,-75,-2150000+12500T),
 \quad(-2,-15,-250000+2500T).
$$
Son las tres caras del máximo $Q$ de XCVIII. La identidad $Au+Bv=4nb$ prueba su validez. En la semirrecta se omiten.

Toda fila con $e=0$ da una desigualdad de una variable. Para $e>0$ y $e'<0$ se resta $e'$ veces la primera de $e$ veces la segunda. Cancelando $k>0$ se obtiene
$$
 i_0(10nj)\le c'_Au+c'_Bv .
$$
Si $i_0>0$ se redondean los cocientes $c'_T/i_0$ hacia arriba para la cota superior. Si $i_0<0$ se redondean hacia abajo para la inferior. Si $i_0=0$ y ambos lados derechos son negativos el contacto es imposible. Estas operaciones se prueban en `eliminate`, `vertical` y `addOk`.

Se empieza con $[0,85000]$. Se guarda la cota inferior con mayor suma de extremos y la superior con menor suma, desempatando con el valor en $A$. Independientemente se guarda el máximo de los mínimos de los dos extremos inferiores y el mínimo de los máximos de los extremos superiores. Si este último es menor que el anterior el contacto es imposible porque $u+v>0$. Este descarte y la cobertura completa sin exigencias de regularidad se prueban en `feasible` y `hullOk`.

Se añaden dos peticiones auxiliares. La primera es $(g,f)=(0,-1000)$ para $j\ge5251\rho$. La segunda es $(0,0)$ en la región `bend` de XCVIII. Se acota esta región por las tres rectas de la sección 6 de XCVIII con el mismo redondeo hacia abajo. En la semirrecta se toma $(0,0)$ en toda la banda. La cota auxiliar en $3.751$ que aparecía en XCVIII resulta innecesaria. `Tarn.demand` demuestra la cobertura para todo $j$ y todo contacto con estas dos peticiones y las cajas de las ternas. No se pierde el punto $j=8500\rho$ al pagar un contacto.

## 3. Integrar tres mayorantes y reconstruir los dos precios

Para $(c,K)\in\{(49,5000),(43,2800),(25,0)\}$ cada petición pide un nivel $\max(f,g-K)$ en su caja. Empezamos con la base $z=-\min(3000,K)$ o $z=0$ en la semirrecta. Por encima de la base se ordenan los niveles distintos de menor a mayor. En cada nivel se agrupan como en XCVIII las cajas de nivel al menos igual al actual. Al grupo se asigna la caja envolvente, con mínimos independientes a la izquierda y máximos a la derecha, y como peso $e$ el incremento respecto al nivel anterior. Se usa la base como nivel anterior al primero. La función resultante es
$$
 W_K(j)=z+\sum e\,\mathbf1_{\rm caja}(j).
$$
Las sumas de cajas pueden solaparse. La prueba solo necesita que para cada petición la suma de pesos de las cajas que la contienen, más la base, alcance el nivel exigido. `ready` comprueba directamente esta desigualdad para todas las peticiones y ambas comparaciones de coste que se dan más abajo. No se presupone que el método de agrupación sea óptimo. `Box.map` y `protect` prueban la implicación en cualquier punto del tramo.

Los dos precios se reconstruyen punto a punto mediante
$$
 \Delta F_j=\max(-11000,\max_K(-W_K(j))),\qquad
 \Delta M_j=\min(16000,\min_K(W_K(j)+K)).
$$
Cada petición tiene $f\le11000$, $g\le16000$, comprobaciones también incluidas en `check`. Se obtiene $\Delta F_j\le-f$, $\Delta M_j\ge g$ en cada caja. Se tienen las cotas generales $\Delta F_j\le3000$ y $\Delta M_j\ge0$ por las bases, y simultáneamente
$$
 \max(-\Delta F_j,\Delta M_j-K)\le W_K(j)
$$
para las tres rectas. Son `claim`, `bounds` y `localPay`.

Para una caja de peso $e\ge0$ se pone
$$
 P_j=e\,[\min(10nj,hu+Hv+10n)-lu-Lv]_+ .
$$
El incremento $P_{j+1}-P_j$ es al menos $10ne$ si el índice está en la caja y no negativo en otro caso. La inclusión del extremo derecho requiere el término $10n$. Como $1000n\le u+v$,
$$
 100(P_x-P_0)\le e(100[h-l]_++1)u+e(100[H-L]_++1)v .
$$
Se suman las dos desigualdades sin distinguir la posición de $x$ en cada caja. Las comparaciones de coste necesarias son, para $T=A,B$,
$$
 250000000(4c-T)+8500000z+\sum e(100[\mathrm{ancho}_T]_++1)
 \ \le\ 10^9 C_\theta ,
$$
con $C_{51}=40.1$, $C_{37}=35.6$. La primera anchura es $h-l$ y la segunda $H-L$. Multiplicando las comparaciones por $u$ y $v$ respectivamente y usando $Au+Bv\le4nb$ se llega a
$$
 10^6(c\rho-b)+\sum_{j=0}^{8500\rho-1}W_K(j)
 \ \le\ 10^6 C_\theta\rho .
$$
Se verifica en `tileStep`, `tilePay`, `listStep`, `listPay` y `Tarn.length`. Las primitivas se definen por suma desde cero. `make` ensambla las tres y los dos precios para obtener `Headland.Rule`.

## 4. Qué se calcula y qué se demuestra por inducción

La fórmula `sky` recorre $1\le p\le18$, $1\le w\le19-p$, $11\le q\le30-p-w$. Son $\binom{20}{3}=1140$ ternas antes de los descartes. Las cotas del siguiente párrafo no dependen de la longitud de la palabra. La prueba de cobertura del dominio de contactos es simbólica, igual que la eliminación de la altura, la interpolación de las longitudes y el ensamblaje sobre el ciclo. Solo las comparaciones de las peticiones y las sumas se especializan en los extremos del apartado 2.

`TarnCost0` a `TarnCost8` prueban cada uno una igualdad booleana mediante `decide +kernel`. En todos los casos el término es la misma expresión con distintos extremos y uno de dos precios. El programa de contraste `controls106.py` calcula además el margen de los mayores costes, con mínimo $155573999/10^9$ en $[6,8]$ para la recta $(43,2800)$. Lean verifica que el margen es no negativo. El valor exacto mínimo es información de diagnóstico del programa auxiliar. No se importan en Lean ni sus salidas ni una lista de cajas calculada previamente.

`allSlices` da la regla para todo desplazamiento, incluidos $a=3$ con cualquiera de los dos precios y $a=35$. `Tarn.verified` demuestra `Headland.scalar` y `Tarn.nineWords` aplica `Headland.nineWords`. La zona $a<-5/4$ ya quedó tratada por la reducción a `Moor.below`. La reserva se emplea una sola vez en la entrada del camino. Las dos primitivas se aplican antes y después del máximo, como en la sección 3 de XCVIII. En particular se permiten secuencias arbitrarias de contactos y retornos. En ningún paso se compara la validez de multiplicadores vecinos.

## 5. Reproducción y límites

Tras extraer el archivo en una carpeta independiente con Lean 4.37.1 y Python 3 se ejecuta

~~~sh
sha256sum -c SHA256SUMS
python3 controls106.py
sh reproduce106.sh
~~~

El guion permite compilar los 507 módulos desde las fuentes. Se han recompilado los 21 nuevos en una carpeta temporal con las 486 dependencias verificadas por sus huellas. De 56 consultas de axiomas, 55 enumeran `propext`, `Classical.choice` y `Quot.sound`. La consulta de `readyGuard` enumera solo `propext` y `Quot.sound`. El paquete contiene `Audit106.lean`, la salida de referencia y los controles enteros de contraste. La verificación de Lean es independiente de Python.

La conclusión formal comienza en las palabras. Las equivalencias citadas en la sección 1 se usan para la lectura en términos de grafos. La nota XLIII llega a 500 por otra prueba, que sigue dependiendo de cálculos geométricos externos. El paso a los rangos bajos requiere en particular controlar las pérdidas constantes en la entrada de XCIII y los errores de proyección a escala finita. Esta nota no ofrece una justificación de las excepciones de los multiplicadores pequeños ni del par $(12,10)$.
