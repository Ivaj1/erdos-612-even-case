# Auditoría de las notas CX y CXI

**Ivaj · Edición con asistencia de IA.** [Resultados y reproducción](README.md) · [CX](notes/110-obstruccion-y-pagos-paralelos.md) · [CXI](notes/111-cuatro-desde-32.md)

| Conclusión | Verificación en Lean | Parte escrita o externa |
|---|---|---|
| Imposibilidad en CX para $t=9$, $r\ge10^{65}$ | [Willow.noProfile](src/WillowFinal.lean) excluye un perfil entero que cumple las hipótesis de `Profile`. | La construcción del perfil desde un potencial real, incluida la estimación de promedios, se justifica en CX, §§2–5. |
| Intercambio simultáneo | [Willow.preserve](src/WillowRestore.lean), [stop](src/WillowPass.lean) y [depth](src/WillowTail.lean) tratan saldos y pagos enteros. | La comparación con asignaciones fraccionarias usa la misma desigualdad de pérdidas en papel. |
| Ciclo de CXI | [Yew.negative](src/YewAll.lean) da el signo negativo en palabras para todo entero $t\ge32$. [NoteCX.fortyOne](checks/AuditCycle.lean) prueba longitud, cierre y déficit. | La estimación del margen, el límite, la comprobación afín independiente y el desglose de cobertura están fuera de estas conclusiones Lean. |

El enlace a grafos usa la [formulación eventual](../../../lean/Odd/Eventual.lean) y la [reducción publicada](../../../lean/Odd/ScalarWord.lean). Se fijan $r\ge2$, $t\ge1$, $d=(3r-1)t$ antes de las constantes y de los grafos. El coeficiente $(3r-1)/(rd)$ se simplifica a $1/(rt)$. El fallo de la cota para grafos conexos sin $K_{2r+1}$ con mínimo exactamente $d$ equivale a una palabra deficitaria. Los [contactos](../../../lean/Odd/Contacts.lean) cuentan los dos lados incluso en períodos cortos. En [Large.Counter](../notes-21-103/src/L/LargeCounter.lean) la condición de déficit usa `<` estricto. El paso entre formulaciones se cotejó por lectura. Las pruebas nuevas no importan esa biblioteca de grafos ni los certificados de v30.

## CX · Obstrucción para las tres condiciones de CIX

Se fija un único potencial por rango que debe funcionar en **todas** las palabras admisibles. Se permite dependencia arbitraria de las dos anchuras ordenadas y valores reales. Un coeficiente positivo delante del saldo original se absorbe dividiendo el potencial por ese coeficiente. La conclusión excluye este criterio conjunto sobre el saldo inicial. La regla de CVIII y los criterios para saldos posteriores a las pasadas tienen otras hipótesis.

### Del precio al perfil

Estas son las comprobaciones de los pasos escritos de [CX, §§2–3](notes/110-obstruccion-y-pagos-paralelos.md).

1. **Linealización.** En centros bajos, la primera condición deja inactiva la tercera. Si el centro es alto y su exceso domina, ambos vecinos son bajos. Cuando el saldo central es no positivo la suma de los tres ya lo es. Se puede imponer la desigualdad de la terna en todo centro alto de exceso dominante. El sistema resultante es lineal y se conserva al promediar el precio con su reflejo de signo opuesto.
2. **Cierre.** Se separan las dos anchuras exteriores con dos copias de $d$. Cada exterior tiene exceso igual a su anchura más la anchura interior adyacente. En cada copia de $d$ el exceso supera o iguala $d$. Los cuatro conteos valen uno. Con los topes de CX las parejas interiores y los empalmes suman a lo sumo $2r$ en conteos, de modo que ambos cobros son cero. El cierre permite aplicar condiciones sobre palabras completas a las ventanas locales.
3. **Oscilación.** En la caja de CX los desplazamientos de prueba mantienen las anchuras positivas e inferiores a $2d$. Las capas auxiliares de exceso 30 o 31 son bajas. Las cuatro ternas de §2 dan los dos signos de cada paso unitario. Por ejemplo, desde $F(x,z+30)$ se llega a $T(x,z)$ y de ahí por $U(x-30,z+30)$ se vuelve a $F(x,z+30)$. El ciclo que pasa por $U(x,z)$ parte de $F(x+30,z)$. Esto basta para (2) sin regularidad del precio.
4. **Traslaciones.** Al trasladar una suma de diferencias por $k$ unidades se pierden y se ganan como máximo $|k|L$ términos por lado. Para una traslación $b<0$ las distancias son $1,\ldots,|b|$. El error normalizado, incluidas las dos bandas de $G-F$, está acotado por $(100|b|(|b|+1)+20000|b|)/L<10^{-14}$. El error de anchuras es como máximo $4L/r<10^{-20}$. Aquí $L=10^{42}$, $|b|\le10^{12}$ y $r\ge10^{65}$. En las comparaciones de parejas se divide por el mayor exceso antes de aplicar el margen $10^{-8}$.
5. **Signos e índices.** Al pasar al cuadrado trasladado, la diferencia en $x$ tiene suma $D-N$ y la de $z$ tiene suma $B$. En la pareja, los dos saldos sumados sobre el cuadrado tienen términos principales $A-q(2N+B-D)$ y $Z-hD$. Al ponderar por $h,q$, el término en $D$ desaparece. Para la terna marcada el término principal es $(25-2Q)N+(Q-W)D-(Q-2)B$. Se obtienen los signos de (5) y (6). Los márgenes de cocientes dejan más de dos unidades tras desplazar el cuadrado, pues $(e-8L)/32>2$. Con $Q+W\le25$ se obtiene $z<Wr$ y $2+W<Q$. Los extremos son bajos, como exige la reducción por signos.
6. **Extremos.** Se tiene $F(x,x)=0$ y $U(x,z)=-U(x,d-x-z)$. En la última caja $|2z+x-d|\le4L$, también si $r$ es impar. Así se justifica (7) con $10000(400L+10000)<r$. No se presupone una cota absoluta del precio en toda la retícula.
7. **Escala racional.** Para cada rango el alfabeto de anchuras es finito. Aunque se cuantifiquen períodos arbitrarios solo aparecen finitas restricciones distintas de ventana. Se conservan las igualdades de antisimetría. La eliminación y sustitución hacia atrás en semiespacios racionales cerrados da una solución racional si existe una real. Un denominador común escala las masas, errores y sumas, preservando todos los coeficientes e índices de las bandas. Fuera del intervalo de sumas usado, la función entera puede extenderse por cero.

### Aritmética formalizada y contraste

[Site](src/WillowSlope.lean) recoge la suma $27N$, la cota de $X$ y $0\le10^8E\le N$ con $N>0$. [Panel](src/WillowDomain.lean) pide la baja de exceso $l$, ambas orientaciones de (5) y (6) en los dominios indicados. [Profile](src/WillowFinal.lean) añade los extremos, el control inferior de pendientes y un panel por índice. En esta parte $r\ge10^{12}$ basta. Este umbral aritmético no reemplaza a $10^{65}$ en la deducción desde el precio.

La [suma por bandas](src/WillowSpan.lean) usa una cota inferior de 100. [NoteCX.netValue](checks/AuditCycle.lean) comprueba el valor exacto $1152-2\cdot125-14\cdot57=104$. Para $B<0$ se usa el límite inferior 13 al multiplicar $B$, evitando suponer el signo de $2N+B$. El control [bands.py](checks/bands.py) vuelve a eliminar las tres variables por combinaciones de filas racionales, comprueba los márgenes de error y ensaya el cierre en [5.632 ventanas](evidence/bands.txt) de cuatro rangos, incluidos ambos extremos recortados de las 24 bandas. Son controles de la prueba escrita. No se recorren todos los índices de un rango grande.

## CX · Pagos simultáneos

* [Fit y shield](src/WillowFlow.lean) expresan capacidades y pagos seguros en un ciclo de período positivo. La reserva situada entre dos demandas se gasta una sola vez. Los pagos nuevos se aplican simultáneamente sobre el saldo anterior. Para cada pago derecho elevado, a lo sumo una de las dos pérdidas candidatas es positiva. [improves](src/WillowDrop.lean) suma las pérdidas y [preserve](src/WillowRestore.lean) da ambas direcciones para todo límite entero sobre el impagado. [partialPass](checks/AuditCycle.lean) explicita que cualquier selección periódica de enteros entre cero y los máximos es segura. Para repartos reales, las mismas operaciones de mínimo y máximo prueban la comparación en papel.
* [stop](src/WillowPass.lean) limita el número de pasadas **completas** por la demanda inicial total. Una pasada efectiva disminuye esa magnitud entera al menos en uno. El ciclo de altura uno de CX, §7, requiere $m-1$ pasadas para quedar inmóvil. Para $m=1$ parte ya inmóvil. Por tanto la altura por sí sola no da una constante independiente del período.
* [trace](src/WillowRun.lean) retrocede desde una posición que incumple (9) y mantiene positivos los prefijos. [depth](src/WillowTail.lean) permite calcular el óptimo tras $j$ pasadas si no había una cadena de longitud $j+1$. No es necesario que todos los pagos siguientes sean cero. Los índices de la cadena se toman módulo el período. En Lean el saldo gira tres posiciones por pasada.
* [height](src/WillowPrice.lean) usa el precio entero regular sobre todo el dominio de ternas bajas y la cota unilateral en la segunda coordenada. Requiere $H\ge0$, $3t\le2H$ y $H\le r+t+1$. Da $nH$ pasadas como máximo, por ejemplo $14n$ para $t=9$, $r\ge16$ y $15n$ en $(12,10)$. [criterion](src/WillowApply.lean) requiere además las dos desigualdades finales sobre saldos transformados y excesos girados. [symbolic](src/WillowJoin.lean) requiere, con precio común, que cada palabra admita una profundidad sin cadena más larga y sin impagado local. Ninguna de estas implicaciones construye el precio.
* Bajo el signo en las bajas, cada prefijo positivo de (10) genera por los contactos efectivos de la palabra una deuda de [CVIII](../notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md). La correspondencia se usa en esa dirección. El ejemplo de seis saldos con ceros en los extremos aísla una cadena. No evalúa el precio en un cierre nuevo. La comparación con los tres casos de CVIII remite a sus controles externos. No se han vuelto a generar esos precios aquí.

El programa [payments.py](checks/payments.py) contrasta la programación dinámica de [controls117.py](checks/controls117.py) por otra vía. Conectando cada demanda a sus reservas adyacentes, el teorema de flujo máximo y corte mínimo da el impagado como el máximo, sobre subconjuntos de demandas, de la demanda elegida menos la reserva de la unión de sus vecinos. Una reserva común cuenta una vez, también en períodos uno y dos. Se enumeraron todos los subconjuntos en [19.530 ciclos](evidence/payments.txt) de longitudes 1 a 6 con saldos de $-2$ a $2$. Las 74.856 elecciones de pago en pasos de media unidad incluyen 36.333 con algún pago estrictamente parcial. La prueba negativa $(-1,1,-1,1,0)$ muestra que forzar una unidad no autorizada en la arista disputada aumenta el impagado de cero a uno.

## CXI · Verificación de las 41 capas

[Los cuatro patrones de alturas](src/YewAll.lean) cubren los siete restos de $11t$ módulo siete. Su cálculo se reduce a [Yew.formula](src/YewFormula.lean). [Yew.guard](src/YewGuard.lean) prueba la comparación central y el signo, incluyendo los redondeos. [Yew.pairSpan](src/YewPair.lean) paga ambos sentidos dentro de cada pareja. Los otros contactos de cada miembro son libres. [Yew.chain](src/YewLong.lean) cierra el ciclo, suma el saldo de los excesos y aplica la conversión a `Large.Counter`.

El enunciado de `negative` cuantifica existencialmente el período. El módulo [AuditCycle](checks/AuditCycle.lean) añade una prueba sobre listas en el orden del manuscrito, empezando en la primera $A$ de $C$ y acabando en $H_0$. Lleva explícitamente la longitud y la suma de las anchuras. Utiliza `Long`, `pairSpan`, `clean` y los cuatro lemas de alturas. Verifica los dos empalmes con los enlaces, la pareja central $z,z$, el reflejo y el contacto final con el origen. `fortyOne` concluye `Strict41 t` y `strictCounter` recupera el enunciado de signo. Esta comprobación comparte los lemas de contacto del autor.

### Verificación independiente para todo el dominio

[affine41.py](checks/affine41.py) no importa la implementación que genera las palabras. Escribe $t=t_0+4032q$, con $32\le t_0\le4063$ y $q$ entero no negativo. Usa la tabla de residuos de CXI y comprueba también las ecuaciones originales de los techos $P_i$. En cada división entera exige que el incremento sea divisible por el divisor. En la definición de $v$ se verifica $d-5B-u+j\ge0$, de modo que basta el primer techo. Al aumentar $q$ en uno los incrementos son

| $B$ | $A$ | $a$ | $b$ | $u$ | $v$ | $\Delta$ |
|---:|---:|---:|---:|---:|---:|---:|
| 7728 | 11280 | 2617 | 406 | 3864 | 6748 | 545 |

El programa recalcula cada exceso desde las tres anchuras cíclicas. Para cada candidato a conteo $m=1,\ldots,8$ delimita el intervalo entero donde $(m-1)p<x\le mp$ y comprueba que los intervalos cubren exactamente $q\ge0$. Para las dos demandas brutas $a',b'$ comprueba que $mp-x$ domina cada una de $0,a',b',a'+b'$. Así se prueba la suma de partes positivas sin utilizar los topes de conteo propuestos en el manuscrito. En cada intervalo bastan sus extremos, o su extremo inferior y el signo de la pendiente si es ilimitado.

Pasaron los [165.312 centros](evidence/affine41.txt). Se verificaron el margen de (2), el de (5), $\Delta\ge1$ y $4032\Delta\ge545t-25360$. Los valores con déficit uno son exactamente $32,33,34,36,37,38,44$ para esta construcción. La identidad de incrementos da también el límite escrito en CXI. Este cálculo entero es externo al núcleo.

### Qué significa ampliar el umbral de 58 a 32

1. La comparación directa con [Delta.global58](../notes-21-103/src/D/DeltaGlobal.lean) da 26 multiplicadores en el intervalo $32,\ldots,57$.
2. [Loom.at4_17](../notes-21-103/src/L/LoomR4T17.lean) y [Cover.scale](../notes-21-103/src/C/Covered.lean) daban también $34$ y $51$. Al multiplicar por $k>0$ las anchuras, los excesos y el grado, los conteos no cambian y todos los cobros y el déficit se multiplican por $k$. El testigo de 165 capas da déficits 1, 2 y 3 en $17,34,51$. **Quedan 24 respecto de estos enunciados y sus múltiplos.**
3. Como contraste adicional, [coverage.py](checks/coverage.py) evalúa sin ajustar parámetros las fórmulas de [XXVIII, §2](../notes-21-103/notes/028-multiplicadores-grandes.md), [LXX, §2](../notes-21-103/notes/070-multiplicadores-103.md) y [LXXXI, §4](../notes-21-103/notes/081-multiplicadores-58.md) en $r=4$ para $1\le t<58$. Comprueba los contactos y el déficit desde cada lista. Solo la última da signos negativos en ese intervalo, en $40,44,45,47,49,50,51,52,53,54,55,56,57$. Esta evaluación fuera de los umbrales enunciados se hizo aquí y no se atribuye al teorema de LXXXI. Incluyendo el testigo de XCV y múltiplos, la [comparación ampliada](evidence/coverage.txt) deja doce valores fuera de esas familias concretas.

$$
32,\ 33,\ 35,\ 36,\ 37,\ 38,\ 39,\ 41,\ 42,\ 43,\ 46,\ 48.
$$

La comparación no pretende agotar todas las posibles especializaciones de construcciones anteriores. Los signos de la clasificación computacional ya estaban disponibles. La aportación de CXI es la misma fórmula de longitud fija sobre todo el intervalo infinito.

## Auditoría técnica y reproducción

Se verificaron los CRC y manifiestos internos de los tres ZIP. Cada manuscrito coincide entre la copia individual, el ZIP de la nota y el acumulado. El acumulado XI–CXI conserva sin cambios los 94 archivos de manuscritos y paquetes compartidos con XI–CIX. La edición pública mantiene los bytes de las fuentes, guiones y salidas de las dos entregas. Las modificaciones de exposición explicitan las hipótesis, el caso $m=1$ en CX, los solapamientos en CXI y los enlaces e instrucciones.

Las [21 dependencias heredadas](checks/inherited.json) se recuperan por ruta y hash desde esta misma rama, a partir de [9f495fc](https://github.com/Ivaj1/erdos-612-even-case/commit/9f495fca80a74d9e93aa3e8e17c91d9e0bbcc052). Una procede de XI–XX, tres de XXI–CIII, nueve de CIV–CV y ocho de CVIII–CIX. Las nuevas fuentes de demostración son los 16 módulos `Willow` y los diez `Yew`. Contando una sola vez las tres dependencias comunes a ambas notas, se compilaron 47 módulos de prueba y tres de auditoría en un directorio vacío, con Lean 4.37.1 y su biblioteca estándar.

| Comprobación | Firmas | Consultas de axiomas | Ningún axioma | Solo `propext` | `propext`, `Classical.choice` y `Quot.sound` |
|---|---:|---:|---:|---:|---:|
| [CX · Audit117](evidence/audit117.txt) | 13 | 70 | 2 | 0 | 68 |
| [CXI · Audit118](evidence/audit118.txt) | 6 | 16 | 1 | 0 | 15 |
| [AuditCycle](evidence/bridge.txt) | 2 | 7 | 1 | 2 | 4 |
| Total | 21 | 93 | 4 | 2 | 87 |

Las 86 consultas originales incluyen los 81 teoremas nuevos de `Willow` y `Yew`. El [guion conjunto](verify.py) verifica las fuentes, las firmas y las salidas. No se localizaron admisiones, `native_decide` ni axiomas añadidos. [Registro conjunto](evidence/run.txt) · [Módulos reproducidos con leanchecker](evidence/replay.txt) · [Control original CX](evidence/examples117.txt) · [Control original CXI](evidence/examples118.txt).

Los números internos 117 y 118 son los de los guiones originales. El [manifiesto de CX](checks/inputs117.sha256) contiene 41 entradas ejecutables o de referencia y el [de CXI](checks/inputs118.sha256) contiene 19. Las referencias históricas del [control de cobertura](checks/coverage.py) se fijan [aparte](checks/comparison.sha256). Los manuscritos de contexto se consultan mediante los enlaces de las notas. Para la ejecución conjunta seguir la [guía](README.md). Para reproducir las ejecuciones originales por separado, desde `notes-110-111` y con directorios de destino nuevos, ejecutar

~~~sh
set -e
python3 verify.py --export 110 nota-110
(cd nota-110 && sha256sum --quiet -c SHA256SUMS && sh reproduce117.sh)
python3 verify.py --export 111 nota-111
(cd nota-111 && sha256sum --quiet -c SHA256SUMS && sh reproduce118.sh)
~~~

Se ejecutaron ambos guiones originales y se cotejaron los archivos exportados con los originales. El [manifiesto de publicación](SHA256SUMS) fija las fuentes y los documentos de esta edición.

| Entrada original | SHA-256 |
|---|---|
| XI–CXI, ZIP | `3e15adb10d04229559d3334fdd74f1b9f5e0b430201243d56d116fa5d9c6e419` |
| CX, manuscrito | `ed9a57a39150828efa3b82813b3c1398350840ba83f114afd833531ec3bd445b` |
| CX, ZIP | `d53d774a932323994dcb6134145e8bd1565e15f45a09646e7bae4ba1b569c2d4` |
| CXI, manuscrito | `ad6c1df412d12caa7685ebce06b4cebcd77dba716de074085aac46c18024b6da` |
| CXI, ZIP | `c5192a09ef02ce322f523f96223c295bed909386d3212217504672762910b227` |
