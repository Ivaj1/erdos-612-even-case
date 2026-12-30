# Auditoría de CXVII y CXVIII

**Ivaj · Comprobación asistida por IA.** Los dos resultados principales son válidos para palabras admisibles bajo las condiciones indicadas. La extensión de la prueba analítica a todos los ciclos sigue abierta. [Guía](README.md) · [CXVII](notes/117-transporte-entre-marcas.md) · [CXVIII](notes/118-densidad-de-ventanas.md)

## Dominio y reducción previa

Fijados $r\ge2$, $t\ge1$ enteros, sea $d=t(3r-1)$. En [`Eventual`](../../../lean/Odd/Eventual.lean) las constantes $C,N_0$ preceden al cuantificador sobre grafos simples finitos. Se exige orden $n\ge N_0$, conexidad, ausencia de $K_{2r+1}$ y grado mínimo igual a $d$. Sustituir $d$ convierte el coeficiente de $n$ en $1/(rt)$.

[`Scalar.width_iff`](../../../lean/Odd/ScalarWord.lean) da, ante un fallo, una palabra deficitaria con anchuras a lo sumo $2d$. Para el sentido inverso basta `Word.refute` con cualquier periodo positivo. [`list_iff`](../../../lean/Odd/Contacts.lean) permite leer los contactos sobre una vuelta. Esta conexión es una aplicación escrita de resultados previos. Las fuentes anteriores están [identificadas por hash](checks/comparison.sha256). En esta ejecución se compila la parte sobre palabras, sin recompilar el proyecto de grafos ni cargar certificados de v30.

El punto de partida nuevo es [`Ivy.Input`](src/IvyOriginal.lean). El periodo $N>0$ se refiere a las capas. Las funciones enteras periódicas $a,u$ satisfacen $1\le a_i\le 2d$ y $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$. La regla `HalfCore.Contact` determina $k_i=\lceil a_i/u_i\rceil$ por $(k_i-1)u_i<a_i\le k_iu_i$ y exige

$$
k_i\le2r,\qquad
a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_++[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i.
$$

Al pasar de naturales a enteros, la positividad de $u_i$ evita truncar el exceso y las dos partes positivas reproducen sendas restas naturales. Los vecinos se cuentan dos veces si coinciden. `inputWalk` recupera el dato de capa en cualquier índice, incluido el origen. No se exige que el periodo sea mínimo, que las capas sean distintas ni que las marcas estén en una clase fija módulo tres.

## CXVII · La cuenta de los huecos

* [`narrow`](src/IvyGlobal.lean) usa tres posiciones y [`frequent`](src/IvyFinal.lean) usa cuatro, siempre desde **cada** índice. La [tabla de hipótesis](README.md) distingue los cuatro diseños. Al pasar de tres a cuatro capas con $t=9$ cambia el umbral de $r-1$ a $r-6$. En $(12,10)$ se mantiene $D=5$. En ambos casos de cuatro capas la prueba da $\sum a_i\ge rtN$. La contrapositiva para doce en [`WindowAudit.twelve`](checks/AuditDensity.lean) extrae un inicio $i<N$ con cuatro anchuras $\ge6$ si hay déficit.
* El precio entero de la sección 2 se usa con $1\le x,y\le M$. [`increasing`](src/IvyPrice.lean) requiere $x\le M$. El argumento de reservas de [`IvyPlate`](src/IvyPlate.lean) queda limitado a las fronteras admitidas. Los parámetros para el transporte acumulado cumplen las condiciones adicionales de [`Design`](src/IvyDesign.lean).
* [`long`](src/IvyBook.lean) pide marcas en $i,j$, distancia $j-i\ge4$ y **ninguna** marca estrictamente intermedia. [`Covered`](src/IvyRoute.lean) impone una marca en las tres posiciones siguientes siempre que quepan en el tramo. Entre extremos marcados, un hueco largo violaría esa condición al salir de su primer extremo. A la inversa, al fallar la condición, las marcas que delimitan la terna vacía distan al menos cuatro.
* [`Invoice`](src/IvyRound.lean) registra la suma por inducción. `done` sólo deja un tramo cubierto. `addGap` deja un prefijo cubierto, cobra el siguiente hueco y continúa desde su extremo final. De ahí se identifica por escrito la cuenta con la enumeración de todos los huecos largos de la vuelta, cada uno una vez. El final de un hueco puede ser el inicio del siguiente. En la salida inicial $i$, $i+2$ está sin marcar y $R_i=B_i$. El incremento al volver es un múltiplo de $3U$, de modo que también se conserva al redondear por defecto con una fase común.
* [`oneLoop` y `debtLoop`](src/IvyLap.lean) dan $\sum\Gamma_c\le\sum a_i-rtN$. Si hay déficit y alguna marca se puede fijar el inicio antes de elegir $c\in\mathbb Z$. En los dos diseños de cuatro capas [`shortBill`](src/IvySettle.lean) paga cada distancia cuatro y `longer` extrae una distancia al menos cinco con cuenta negativa. Al retirar sumandos no negativos queda una suma negativa para cada fase. El hueco negativo puede depender de la fase.

### Dos verificaciones de alcance

En $r=30,t=9$ y con la marca ancha $D=29$, la palabra de once capas de CXVII tiene un hueco $3\to7$ de saldo $-5964$ antes de dividir por $4956$. Con fase cero los dos cobros son $-1$ y $5779$. El superávit total es $5778$. [`sampleInput`, `sampleGap` y `sampleSigns`](checks/AuditDensity.lean) verifican contactos, hueco y cuentas en Lean. Para $D=24$ esa misma palabra carece de marcas. El ejemplo impide extender ese pago individual de distancia cuatro al umbral ancho.

Para doce, [`markPhase` y `cleanCharge`](src/IvyPhase.lean) dan el precio de fase con extremos de anchura cinco y, para la cuenta simplificada, con $a_{j+2}>5$. `equalityPair` verifica las dos restas. [`phases.py`](checks/phases.py) lee los datos de CI de los ficheros Lean, reconstruye las anchuras por la identidad de ternas, comprueba los contactos y recupera los dos huecos de distancias 16 y 28 con costes $-79$ y $-51$. Hay trece pasos de distancia tres en cada unión, y $16+28+2\cdot39=122$. Las fases 3 y 10 dejan ambos cobros en cero. Se comprobaron las 30 912 clases de fase de esta vuelta. Los seis ciclos vecinos de CI tienen saldo $-1$ con ambos redondeos. Son comprobaciones de ejemplos, sin extender el diseño de doce a otros rangos.

**Precisión sobre [CI, sección 3](../notes-21-103/notes/101-tres-precios-en-doce.md).** La prosa anterior da $1,0$ en las conexiones $173\to168$ y $161\to164$. La [reconstrucción](evidence/phases.txt) por suma de anchuras menos $120$ por capa y menos $115$ da $2,-1$, como [`SlateTests2`](../notes-21-103/src/S/SlateTests2.lean). Los seis costes en el orden del texto son $-3,2,-1,4,4,-1$. Con $P_3$ las holguras son $0,0,0,0,0,1$. Con $P_{10}$ son $0,0,1,0,0,0$. Las doce rutas internas tienen holgura cero en ambas fases. [`SlateSix.form`](../notes-21-103/src/S/SlateSix.lean) usa las cifras correctas. Se deja intacta la publicación anterior.

## CXVIII · Signo, ventanas y periodicidad

Para $t=9,\ r\ge16$, el umbral es $D=r-6$. [`blank`](src/CanopyCount.lean) cuenta una unidad si **las cuatro** anchuras desde $i$ superan $D$. `tick` empieza en $i+1$. `blankTick`, `blankPeriod` y `chartLaps` justifican que al sumar una vuelta completa se obtiene el mismo $W$. [`countEq`](checks/AuditDensity.lean) identifica esa suma con la longitud de la lista de inicios de $0$ a $N-1$ que pasan el filtro. Con marcas, cada distancia $\ell$ contribuye $\max(0,\ell-4)$ y sin marcas $W=N$.

Para un hueco de distancia $\ell\ge5$, sumar [`flow`](src/CanopyClose.lean) deja, además de los tres excesos en $i+2,j-2,j$, un coeficiente de $U$ de al menos
$$
(\ell-3)-9\ell+60(\ell-4)=52\ell-243.
$$
Las tres posiciones son distintas ya para $\ell=5$. En ese extremo quedan $17U-5\lambda\ge16U$. El margen crece con $\ell$. [`bulk`](src/CanopyRoll.lean) prueba la estimación final separando el caso mínimo. [`jumpBig` y `journey`](src/CanopyWhole.lean) reservan lo necesario para el paso siguiente. En [`sumValue`](src/CanopyPeriod.lean) basta el menor de los dos niveles iniciales incluso cuando el segundo no es exigible. Tras $k$ vueltas una pérdida entera por vuelta acabaría por agotar cualquier diferencia inicial fija. `noMarks` trata aparte la ausencia de marcas.

En [`gain`](src/CanopyDensity.lean) se obtiene $\lambda N\le3U(E+20W)$, donde $E=\sum a_i-9rN$, $U=28(2r-1)$ y $\lambda=\lfloor(2r-8)/3\rfloor$. Como $\lambda N>0$, es **la suma** $E+20W$ la que es positiva. De $U\le120\lambda$ se deduce $N\le360E+7200W$ sin suponer el signo de $E$. [`WindowAudit`](checks/AuditDensity.lean) prueba además

* $7200W\le N\Rightarrow E\ge0$, incluida la igualdad,
* $W=0\Rightarrow E\ge\lceil N/360\rceil>0$,
* $E=-b<0\Rightarrow7200W\ge N+360b>N$.

Esto permite huecos sin cota uniforme y deja sin decidir por sí solo el signo general cuando $7200W>N$. La palabra constante $a_i=9r$ tiene $W=N$ y $E=0$. La estimación se refiere únicamente a $t=9$.

### Familias escritas y controles independientes

En la primera familia de CXVIII, subir en una unidad la primera capa de $k$ ternas consecutivas deja excesos 14 o 15, con $13r+6\le14r$. Los conteos no superan $r$. De las $7200k$ ternas, cada una aporta cinco al superávit antes de subir capas. La única separación larga mide $3k+3$ y aporta $3k-1$ ventanas. Así $E=36001k$ y $7200W<N$.

En la segunda familia, $k\ge5$, $r=26k$, las dos marcas de anchura $H=r-6$ distan $3k+1$ en una dirección y siete en la otra. Las ternas interiores tienen excesos $4,15,4$. Junto a la capa central basta acotar la suma de techos por $(115r+121k+39)/60\le2r$. Las capas exteriores de conteo uno y las de exceso uno junto a la marca también cumplen los contactos. El cargo de CXVII sin penalización en el primer hueco es
$$
U(-4k-8)+40(24r+10-22k)<U(-4k+10)<0.
$$
Aquí $M-H=10$ en ambos extremos, y la segunda capa tras la llegada no es marca. En toda la palabra se tiene $E=196r-76-16k>0$. La pérdida local dividida por $3U$ puede crecer sin cota. Sólo se invalida la exigencia de signo individual con ese precio. `cliffSigns` certifica la comparación aritmética y los signos tras la sustitución. La construcción paramétrica, sus contactos y la identificación de las expresiones son argumentos escritos de la sección 6.

* [`windows.py`](checks/windows.py) comprueba los 8 190 patrones binarios de periodos 1 a 12 por índices modulares, por separaciones y tras desplazar o duplicar la vuelta. Ensaya [9 846 palabras admisibles](evidence/windows.txt). La prueba de contactos comprueba las cuatro posibles sumas de cobros de los dos vecinos.
* [`gaps.py`](checks/gaps.py) comprueba [casos de las dos familias](evidence/gaps.txt) y las dos anchuras de marca en los ejemplos de once capas. Para las ternas usa además $2400W$ ternas y varía la cantidad en una unidad, de modo que $N-7200W$ vale $-3,0,3$.
* [`phases.py`](checks/phases.py) usa los mismos testigos de CI y la reconstrucción por excesos de la auditoría anterior. Los tres programas comparten la comprobación de contactos. Se ejecutan sin importar [`controls124.py`](checks/controls124.py) ni [`controls125.py`](checks/controls125.py). Comparten las definiciones matemáticas y estas pruebas finitas no establecen los enunciados universales.

## Evidencia de ejecución

La [ejecución conjunta](evidence/run.txt) con Lean 4.37.1 y `Std` parte de fuentes en un directorio temporal vacío. Los [49 módulos heredados](checks/inherited.json), 29 de `Ivy`, 14 de `Canopy` y tres de auditoría dan [95 módulos reproducidos por leanchecker](evidence/replay.txt). Las salidas se cotejaron byte a byte. Los dos guiones originales se ejecutaron también por separado en directorios limpios.

| Entrada | Módulos de prueba de la entrada | Consultas de axiomas | Firmas | Evidencia |
|---|---:|---:|---:|---|
| [CXVII](src/Audit124.lean) | 78 | 95 | 12 | [Lean](evidence/audit124.txt) · [ejemplos](evidence/examples124.txt) · [guion](evidence/reproduce124.txt) |
| [CXVIII](src/Audit125.lean) | 92, incluidos los 78 | 47 | 9 | [Lean](evidence/audit125.txt) · [ejemplos](evidence/examples125.txt) · [guion](evidence/reproduce125.txt) |
| [Auditoría adicional](checks/AuditDensity.lean) | usa los anteriores | 11 | 11 | [Lean](evidence/bridge.txt) |

Las primeras 142 consultas incluyen 137 nombres diferentes y cubren los 133 teoremas nuevos de ambas notas. De las 153 consultas totales, 147 dan sólo `propext`, `Classical.choice` y `Quot.sound`, dos los dos primeros, dos sólo `propext` y dos ningún axioma. El [verificador](verify.py) comprueba los nombres y firmas, busca entre otros `sorry`, `admit`, `axiom`, `unsafe` y `native_decide` y exige que las dependencias axiomáticas pertenezcan a las listas indicadas. Las decisiones concretas del módulo adicional usan `decide +kernel`.

## Integridad y reproducción

Se conservaron los 108 ficheros anteriores del acumulado, 54 manuscritos y sus 54 ZIP. Se contrastaron los 56 pares actuales, sus manifiestos y sus copias interiores. La edición pública de CXVII y CXVIII añade enlaces, las precisiones sobre límites, costes y signos y las instrucciones de exportación. El [registro](evidence/archives.txt) se puede reproducir opcionalmente con [`archives.py`](checks/archives.py) pasando los ZIP acumulados XI–CXVI y XI–CXVIII en ese orden. Para recompilar basta el clon. Los manifiestos [124](checks/inputs124.sha256) y [125](checks/inputs125.sha256) preservan los 83 y 97 ficheros ejecutables o de evidencia de cada paquete fuente, sin incluir los manuscritos ni el manifiesto de origen. Véanse la [guía conjunta](README.md) y las instrucciones de exportación al final de cada nota.

| Original | SHA-256 |
|---|---|
| XI–CXVI, ZIP | `51b91cce3acde8000efde0acf4f879a12897dd8bef3ead3cb3a2974519922b11` |
| XI–CXVIII, ZIP | `d8ef97cd05e256ae4b95c28c7b9976eaf1b9179d7cd54fc352f000e0bd689044` |
| CXVII, manuscrito | `b8d6445d22d2a754fe6eadfd97342c9aeff94769c1370afb309fe815fface137` |
| CXVII, ZIP | `400fd47114cb7c709b5809ac79fa6fd71827170989edcb994c5bbabc6fc8a497` |
| CXVIII, manuscrito | `a78284c15f1987fefe5e4e259319c066f81a22a86c49e848cdda03428669f858` |
| CXVIII, ZIP | `c8cdd2103bf0e3febc7d1d38146e412d7254bca3912ed6045fe552f28aec7685` |
