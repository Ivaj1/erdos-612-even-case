# Auditoría de CXXV–CXXVII

**Ivaj** · Comprobaciones y exposición con asistencia de IA de OpenAI. [Guía de reproducción](README.md) · [Firmas y axiomas adicionales](evidence/bridge.txt)

## 1. Qué llega hasta el enunciado de grafos

La conclusión principal es incondicional en el dominio de [CXXVII](notes/127-ocho-desde-200.md). Para $t=8$, $r\ge200$ entero y cada periodo común $N>0$, basta imponer positividad entera, las ecuaciones de ternas y las desigualdades de parejas. Se permite que $N$ no sea el periodo mínimo. No se supone nada sobre la distribución de las marcas, la longitud de los tramos o el máximo de las anchuras.

* En [`HeightAudit.pairs`](checks/AuditHeight.lean) se ven todas las hipótesis sin abreviar la palabra. Multiplicar la desigualdad racional por $u_i u_{i+1}>0$ da exactamente el último campo de [`Harbor.Word`](../notes-21-103/src/H/HarborLedger.lean). La condición de multiplicador se cumple con ocho y el requisito $r\ge16$ queda absorbido. La igualdad constante se comprueba en `HeightAudit.equality`.
* [`Aspen.byPairs` y `Aspen.eight`](src/AspenEight.lean) usan `scalar`, demostrado en el mismo módulo. `Scalar r` es el [presupuesto de área](src/AspenProfile.lean). Las firmas finales no lo suponen. El segundo teorema pasa por `HalfCore.fromChecks` y [`Aspen.fromScalar`](src/AspenTotal.lean). Las dos contribuciones laterales se suman incluso cuando los vecinos coinciden módulo $N$.
* Para grafos, [`Eventual` y `eventual_iff`](../../../lean/Odd/Eventual.lean) cuantifican primero $C\in\mathbb R$ y $N_0\in\mathbb N$, después los grafos simples finitos conexos de orden $n\ge N_0$, libres de $K_{2r+1}$ y con grado mínimo igual a $d$. Para $d=8(3r-1)$, $(3r-1)/(rd)=1/(8r)$. El orden del grafo y el periodo de la palabra son variables distintas.
* Si fallara esa cota, [`Scalar.width_iff`](../../../lean/Odd/ScalarWord.lean) con $r\ge2$, $t=8>0$ produciría una palabra natural con `failed`, es decir, suma estrictamente menor que $8rN$. Se pueden olvidar las cotas superiores de longitud y de anchura que vienen con el testigo. [`Word.contacts`](../../../lean/Odd/Contacts.lean) proporciona exactamente los contactos naturales. En [`HeightAudit.convert`](checks/AuditHeight.lean), $m=(y-1)\mathbin{/}q+1$ para $y,q>0$ satisface $(m-1)q<y\le mq$. Como $m\le 2r$, la resta $2r-m$ es exacta y las otras dos restas naturales se convierten en partes positivas. `castSum` y `words` concluyen $8rN\le\sum_{i<N}a_i$, contradicción.

El puente nuevo formaliza la implicación desde los campos naturales de la palabra hasta la desigualdad. Se comprobó por lectura la correspondencia con `Word` y `contact`, y la identidad entre la suma recursiva y la suma sobre `Finset.range`, que se obtiene añadiendo el último término. La aplicación de los teoremas de grafos es una deducción escrita. Estos módulos de grafos no se importaron ni recompilaron en esta ejecución.

## 2. Transferencia en el ciclo

Usamos la notación de [CXXV](notes/125-ocho-precio-de-altura.md). Entre dos marcas separadas por tres posiciones, los cortes son $S=(x,L)$ y $T=(R,z)$. Las tres ternas dan $R=x+w-q$ y $z=L+q-p$. El coste es $c=r(p+q+w-24)+8-q$. El lema [`raw`](src/AspenTotal.lean) deduce las hipótesis locales de las ecuaciones, la positividad, las dos parejas y las dos marcas. [`transfer`](src/AspenTrade.lean) da $P(T)-P(S)\le c$ en la misma orientación y en los cambios de orientación, con reflexión en el semiplano inferior. Se incluyen los pasos de saldo cero.

La definición entera `price` representa $14\,850\,000\,000\,P$. `value` cambia el signo al pasar a la convención de `Harbor.Covered`. `safe` usa el recorte y la antisimetría para las dos reservas de extremo. [`Harbor.from_price`](../notes-21-103/src/H/HarborCycle.lean) cancela los términos de transferencia al sumar sobre el periodo entero. El desplazamiento por tres permuta los índices aunque tenga varias órbitas. No hay que suponer un único camino ni que 3 sea coprimo con $N$.

## 3. Por qué las 67 iteraciones son uniformes

En la variante de 200, $50r\ge10000$ absorbe los errores de los dos extremos. La función cóncava $K$ cambia de pendiente en $14000r$ y $28000r$. En el recorte, multiplicar $33Q\le37500000V$ por $r-200$ y sumar la segunda cota de [CXXVII, sección 3](notes/127-ocho-desde-200.md) da el coeficiente $33(r-200)+6589=11(3r-1)$, también en la frontera. Falta el presupuesto

$$
 3000h+F(h,56000r)\le547500000r,\qquad 0\le h\le180000r .
$$

1. Si $br\le h$, tomar $X=j/r$ y $Z=Y/r$ en (4) de CXXV. El término $10/r$ se acota por 1. Las tres bandas ahora terminan en 14000, 28000 y 56000. El límite por baja altura se aplica en todas cuando $b\le110000$. Las ternas positivas cumplen $p+q+w\le26$, $2q>p+w$, $q\ge10$ y los dos refuerzos para sumas a lo sumo 25 y 24. Hay **431** ternas ordenadas antes de consultar la altura.
2. [`listed` y `projected`](src/AspenShadow.lean), [`rows`](src/AspenPlanks.lean) y [`exactInterval`](src/AspenSort.lean) conservan las celdas que pueden aportar una pendiente. Para la proyección cerrada se admite desde el suelo del extremo izquierdo hasta el suelo del derecho, inclusive. Basta una sobreestimación. Cada celda $e=\lfloor j/r\rfloor$ contiene $r$ índices enteros. [`integral`](src/AspenArea.lean) demuestra $F(h,56000r)\le r\,A(b)$, donde $A(b)$ es [`due b`](src/AspenScan.lean).
3. Si falla el presupuesto, necesariamente $3000h>(547500000-A(b))r$. [`push`](src/AspenEight.lean) permite reemplazar $b$ por $182500+\lfloor-A(b)/3000\rfloor=182500-\lceil A(b)/3000\rceil$. Esto conserva $br\le h$. El nuevo entero sólo depende del anterior.
4. [`AspenExact`](src/AspenExact.lean) comprueba ocho bloques de ocho pasos y otro de tres mediante `decide +kernel`. Desde cero se llega sucesivamente a 83710, 87703, 101140, 108806, 114400, 125111, 148576, 167489 y **180903**. `HeightAudit.aspenClimb` los compone en una igualdad. El último valor excede 180000, imposible para $h/r$. La contradicción cubre todo $r\ge200$ con una sola cuenta que tampoco contiene $N$.

La [versión de 250](src/AlderEight.lean) usa el coeficiente 40, las divisiones 10000 y 30000 y la constante 182600 en la recurrencia. [Cinco bloques de ocho y uno de siete](src/AlderExact.lean) dan 180027. La prueba de 200 es autónoma respecto de `Alder` y `Spruce`.

**Contraste por otra implementación.** [`polygons.py`](checks/polygons.py) enumera el cubo $[1,26]^3$ y filtra por las desigualdades literales. Interseca cada par de rectas no paralelas y retiene los vértices factibles con aritmética exacta. La región está acotada por $X,Z\ge0$, $X+2Z\le120000$. Los extremos de proyección se alcanzan en vértices incluso para un segmento o un solo punto. Se divide la recta por todos los extremos y se toma el máximo directamente en cada tramo. Así se evitan la eliminación de $Z$ y la rutina de ordenación y recursión de Lean. Los parámetros y las desigualdades de partida son comunes. [`compare.py`](checks/compare.py) compara después los valores de entrada, áreas, cantidades de intervalos y salidas con los programas recibidos.

| Prueba | Filas coincidentes | Intervalos activos acumulados | Aumento mínimo | Último valor |
|---|---:|---:|---:|---:|
| CXXV | 47 | 3353 | 532 | 180027 |
| CXXVII | 67 | 4954 | 432 | 180903 |

[Detalle de las iteraciones](evidence/polygons.txt) · [Coincidencias](evidence/compare.txt). Los redondeos auxiliares más amplios de los programas recibidos terminan en 181305 y 180789 respectivamente. Ningún programa de Python interviene como premisa en Lean.

## 4. Qué falla en el rango 150

[`Aspen.whole`, `surplus` y `obstacle`](src/AspenLimit.lean) comprueban la palabra $(7184,7184,1,1080,2520,6,1067,7184,7184)$ y los dos cortes marcados. En la terna $(9,14,1)$, $m=0$ y $c=-6$. Con $h=12900000$ y $D=10610000$, los [18 tramos](src/AspenPieces.lean) dan un área de al menos $43218273582+1800(10610000-8400000)=47196273582$. Al sustituir $H=19586000$, el precio sin recortar en la llegada es al menos $2110422473053/225000000>103003/11$. Por el recorte,

$$
 P(T)-P(S)-c\ \ge\ 103003/11-205495/22+6=643/22>0.
$$

La transferencia falla para la misma fórmula prolongada a $r=150$. La palabra tiene superávit **22610**. No refuta la desigualdad de media y no prueba que 200 sea óptimo.

[`limit.py`](checks/limit.py) reconstruye excesos, techos y contactos con las dos posiciones vecinas. Comprueba los dos extremos enteros de cada tramo afín, su cobertura consecutiva y la cola. Recalcula también el área inicial por proyección en las coordenadas sin normalizar de $r=150$. Usa los testigos de Lean para la comprobación por tramos. Por separado verifica la palabra constante en periodos cortos y reconstruye desde los arcos de CI los [controles para diez](evidence/limit.txt). El periodo 122 en $(12,10)$ tiene saldo cero y los seis ejemplos en $r=10,11,13,14,15,16$ tienen saldo $-1$. El primer dato es un caso de igualdad aislado.

## 5. Unión de precios y aplicación a nueve

En [CXXVI](notes/126-union-de-precios-por-niveles.md), el paso de altura $x$ a altura $y$ y coste $e$ requiere contacto superior $A_x(S)\le B_x(S)$ y los dos incrementos acotados superiormente por $e$ en **cada** nivel compartido. Si el nivel que maximiza en la llegada excede $x$, el mínimo prefijo de $A$ hasta $x$ da una cota que se transporta por un nivel común. El contacto superior acota ese mínimo por el precio de partida. En los demás casos se transporta directamente el mínimo en el nivel elegido. Esto explica [`carry` y `cut`](src/SpruceTransfer.lean) sin ninguna hipótesis de monotonía entre niveles.

[`HeightAudit.minmax`](checks/AuditHeight.lean) formaliza también la igualdad con el mínimo sobre los cortes de entrada, incluido el índice cero. [`route` y `closed`](src/SprucePrice.lean) suman los costes en un camino o ciclo. Con $\theta_i>0$ y perfiles fijados, [`minimal`](src/SpruceOffset.lean) da el menor desplazamiento que cubre $M_i+F_i+K_i$ en todas las abscisas. Su optimalidad para estados realizables requiere que las cotas superiores se puedan alcanzar donde se necesita. [Los dos ejemplos](src/SpruceGain.lean) muestran tanto el fallo del máximo sin mínimos prefijos como una pérdida de $z$ al cobrar $2z$ en lugar de $z$ por máximos separados.

La **sección 4 es un ensamblaje escrito** con [C](../notes-21-103/notes/100-nueve-desde-2000.md), a partir de $r=2000$. [`SpruceNine`](src/SpruceNine.lean) comprueba las tres rectas del presupuesto, la normalización, la conversión de deuda y la rejilla. Se comprobaron los siguientes enlaces por lectura.

* Los pasos completos necesitan [`Bank.Window`](../notes-21-103/src/B/BankContact.lean) y ambos extremos en [`Crag.band`](../notes-21-103/src/C/CragDoor.lean). La corrección [`adjust`](../notes-21-103/src/S/SpirePack.lean) vale $2945B_*$. Con $u=675\cdot54!$ y $\rho=2945ur$, la desviación es [`Ness.mark`](../notes-21-103/src/N/NessChoose.lean) en la escala $u/675$. Es entera y usar $b_i=49\rho-i$ equivale a [`Floor`](../notes-21-103/src/N/NessBase.lean) en la banda.
* Para $0\le i\le63\rho$ se aplican [`Rill.verified`](../notes-21-103/src/R/RillNine.lean) y [`Ness.move`](../notes-21-103/src/N/NessStep.lean). Valen $\rho\ge10^9$ y $b_i\ge-14\rho$. Se elige 51 en $b_i\le3\rho$ y 37 por encima. Se resta la masa inicial en cada nivel. Las dos desigualdades de `Carry` tienen deuda $-\theta_i e$. Si existe el índice adicional, [`frozen`](../notes-21-103/src/N/NessLoss.lean) impide salir con pérdida. Por eso funcionan las dos funciones nulas en ese índice.
* [`ticket`](../notes-21-103/src/N/NessGate.lean) junto con `openKey` cubre la entrada con $k/2$. En el cruce final $R\le z$, si $m\ge0$ basta parar en el origen. Para $m<0$, [`Hill.lowTotal`](../notes-21-103/src/H/HillStep.lean) da $q\ge14$. Como $p+q+w\le26$ y $p,w\ge1$, resulta $16\le 2q-p-w\le46$, dentro de $[1,54]$. En particular $s=2q-p-w$ es positivo y divide $u$. Con $v=u/s$ la ordenada final es exactamente **15 veces** [`Burr.Last`](../notes-21-103/src/B/BurrEnd.lean). El caso `slice` de [`finalStep`](../notes-21-103/src/N/NessCross.lean) cobra $m(x-L)/s$. En la diagonal el precio es cero por normalización y contacto.
* La entrada y la reducción desde la palabra siguen usando [`Crag.cut`](../notes-21-103/src/C/CragRoad.lean) y [`Crag.nine`](../notes-21-103/src/C/CragLink.lean). La unión se aplica dentro de la banda. No da por sí sola el precio de todo el recorrido.

[`levels.py`](checks/levels.py) comprueba la igualdad de corte en 1023 estados binarios de hasta cinco niveles y 103422 comparaciones dirigidas de coste cero, un ejemplo racional, 108 cambios de coordenadas y 4617 normalizaciones fraccionarias. Son [controles finitos](evidence/levels.txt). Los teoremas abstractos son generales. La aplicación a nueve conserva las hipótesis y el umbral de C.

## 6. Comparación con las otras notas

Los resultados en [CXXIII](../notes-119-124/notes/123-ocho-reserva-por-tramo.md) y [CXXIV](../notes-119-124/notes/124-reservas-de-ocho-y-nueve.md) daban condiciones de saldo. No es preciso imponerlas para ocho desde 200. La bajada de 400 a 250 y después a 200 se compara con el método de [XLIX](../notes-21-103/notes/049-ocho-400.md).

Para $r\ge2000$, la unión **por casos** de [`Piers.throughSix`](../notes-21-103/src/P/PiersAll.lean), [`Mesa.seven`](../notes-21-103/src/M/MesaFinal.lean), `Aspen.eight`, [`Rill.nineWords`](../notes-21-103/src/R/RillNine.lean) y [`Chords.allFromTen`](../notes-21-103/src/A/Assemble500.lean) da ausencia de palabra deficitaria exactamente para $1\le t\le9$ entre los multiplicadores positivos. Se usa directamente el teorema por palabras de cada familia. Para $500\le r<2000$, la ruta citada para nueve en [XLIII](../notes-21-103/notes/043-nueve-500.md) conserva comparaciones geométricas externas. La combinación de los resultados anteriores se ha revisado por lectura, sin reconstruir todas sus dependencias. Los rangos inferiores y el objetivo de eliminar los cálculos finitos de toda la clasificación siguen fuera del alcance de estas tres notas.

## 7. Fuentes, comprobaciones y límites de la auditoría

Se verificaron los manifiestos y CRC de los dos acumulados y los 65 ZIP interiores de XI–CXXVII, incluidas las copias de los textos. Los **124 archivos anteriores** de contenido (62 textos y 62 ZIP) son idénticos byte a byte. El índice y el programa de cada acumulado son metadatos separados. Para quien disponga de ambos originales, [`archives.py`](checks/archives.py) permite repetir esta comparación con `python3 -I -B checks/archives.py ANTERIOR.zip ACTUAL.zip`. [Resultado](evidence/archives.txt).

| Archivo de procedencia | SHA-256 |
|---|---|
| XI–CXXIV | `4dba57d72a0c1aa3b9340b29321bafaa87fc3e062dfc0a64c6df825d32977913` |
| XI–CXXVII | `816648906f32c573bb55696985ddae9c45259611c5167e452e64a2c096aeb5c8` |

Los manuscritos se editaron para enlazar las fuentes, precisar las condiciones de altura, contacto y cruce, distinguir el factor 15 de `Last` y explicar la reproducción y el nuevo puente. El contenido ejecutable de las tres entregas se conserva byte a byte en las exportaciones de [37](checks/inputs132.sha256), [11](checks/inputs133.sha256) y [44](checks/inputs134.sha256) archivos, respectivamente. [Once módulos heredados](checks/inherited.json) se recuperan de directorios anteriores. Los textos y módulos [citados por comparación](checks/comparison.sha256) no se añaden al grafo de importaciones. Se aísla [`SprucePrice` de CXXVI](src/SprucePrice.lean) del [homónimo de CIX](../notes-108-109/src/SprucePrice.lean).

| Sesión de Lean 4.37.1 | Módulos de prueba incluidos, contando dependencias | Firmas | Consultas de axiomas |
|---|---:|---:|---:|
| [CXXV](evidence/audit132.txt) | 32 | 6 | 94 |
| [CXXVI](evidence/audit133.txt) | 6 | 10 | 35 |
| [CXXVII](evidence/audit134.txt) | 32 | 6 | 97 |
| [Obstrucción](evidence/auditLimit134.txt) | 25 | 2 | 26 |
| [Interfaces añadidas](evidence/bridge.txt) | 1 adicional | 13 | 13 |

Los cuatro guiones se ejecutaron por separado y coincidieron con sus salidas registradas. La [ejecución conjunta](evidence/run.txt) compiló en limpio y [reprodujo con `leanchecker`](evidence/replay.txt) 50 módulos de prueba nuevos, 11 importados, cuatro módulos de consultas y uno de auditoría. Las 252 consultas originales cubren 248 nombres distintos, incluidos los 244 teoremas públicos nuevos. Se añadieron 13 teoremas con sus 13 consultas. De las **265 consultas**, 19 no dependen de axiomas, 2 usan sólo `propext`, una añade `Classical.choice` y 243 usan también `Quot.sound`. No se detectaron `sorry`, `admit`, `native_decide` ni axiomas adicionales.

La reproducción de Lean vuelve a comprobar las mismas pruebas. Los controles aritméticos alternativos comparten las definiciones y, en las pruebas de testigos, los datos indicados. Esta auditoría con IA no acredita revisión humana ni una nueva compilación de la clasificación v30.
