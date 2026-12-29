# Auditoría de CVI y CVII

**Ivaj · Alcance de la comprobación.** Se reconstruyó el conjunto de dependencias de estas dos notas a partir de sus fuentes y se cotejaron los enunciados y los cálculos con los manuscritos. La elaboración y las comprobaciones recibieron asistencia de IA. Las pruebas Lean se refieren a palabras con anchuras y excesos enteros. Esta edición no reproduce la compilación global de v30.

## De los grafos a las palabras

Con $r\ge2$, $t\ge1$ y $d=t(3r-1)$, el coeficiente $(3r-1)/(rd)$ es $1/(rt)$. [Eventual y eventual_iff](../../../lean/Odd/Eventual.lean) fijan $C,N_0$ antes de cuantificar los grafos conexos sin $K_{2r+1}$ y de grado mínimo igual a $d$. El paso desde el fallo de la cota hasta una palabra de período acotado se cita de [Scalar.width_iff](../../../lean/Odd/ScalarWord.lean). En la dirección usada por CVI, `Word.refute` admite **cualquier** período positivo. [list_iff](../../../lean/Odd/Contacts.lean) expresa el contacto centrado por el conteo y los dos cobros.

La traducción a [Large.Counter](../notes-21-103/src/L/LargeCounter.lean) se lee directamente en las definiciones. Por periodicidad, la igualdad de tres anchuras determina el exceso en cada centro, incluido el primero. La positividad da el mismo techo en naturales y enteros. Con conteo a lo sumo $2r$, las restas truncadas de `contact` son las partes positivas en `HalfCore.Contact`. La suma estrictamente menor que $rtN$ es el déficit que se necesita. Esta identificación con las fuentes anteriores es una comparación escrita. Los módulos nuevos no importan el proyecto de grafos.

## CVI · Construcción y contactos

* En [Fir.beside](src/FirToll.lean), para $1\le p\le q$, el término de redondeo es $(p-1)(q-p)$. Ambos contactos de la pareja quedan cubiertos. Si falla el contacto conjunto en el centro de una terna con cada cobro admisible por separado, [Birch.shortage](../notes-104-105/src/BirchLoad.lean) obliga a $p+w\ge q+2$. En los doce tipos de [CVI, §7](notes/106-reparto-local-y-diez-desde-130.md) se tiene $p+w\le q$. Los extremos son bajos y dos extremos consecutivos no se cobran entre sí.
* [Fir.pick](src/FirPick.lean) fija los redondeos sucesivos con denominador común $100000^{12}$ para los errores. [FirForms](src/FirForms.lean), [FirPay](src/FirPay.lean) y [closingCost](src/FirCash12.lean) controlan las formas afines para todo entero $r\ge130$. [Fir.series](src/FirSeries.lean) incluye las repeticiones interiores. La condición $w\le p$ se usa en la primera mitad. [Lane.close](../notes-21-103/src/L/LaneJoin.lean) une el recorrido con su inverso en un corte de coordenadas iguales y añade el enlace periódico.
* Con $D,G$ definidos en CVI, §7, la identidad $D+14G=36(r+2)-21z_1$ garantiza que $k=(15r-12-D)/7=3z_1-3r-12+2G$ es entero. Se comprueban $k\ge0$, la ecuación de cierre y el tope de contacto con los cincos. El cierre permite $k=0$. La suma de excesos da $21\Delta=D+14G-15r+75\ge1$.
* [E612.Fir.ten](src/FirTen.lean) concluye `Large.Counter r 10` bajo la única hipótesis $130\le r$. [Cedar.noTen](src/CedarFinal.lean) excluye el reparto en esa región. La longitud $6\sum n_i+3k+1$ es la del período escrito. No se afirma minimalidad ni déficit exactamente uno en todo el semieje. La mejora frente al umbral 240 de [LXV](../notes-21-103/notes/065-diez-240.md) es $239-130+1=110$ valores de $r$. El recuento compara fórmulas uniformes, sin alterar el inventario de v30.

## CVI y CVII · Hipótesis del criterio

[Cedar.compatible](src/CedarOrder.lean) convierte dos cobros en una sola desigualdad de cargas bajo la hipótesis estricta $d<4r^2$. El caso de igualdad en la suma de conteos $2r+1$ se trata en [CedarTie](src/CedarTie.lean). Fuera del dominio, [Cedar.bothFail](src/CedarFinal.lean) exhibe dos empalmes que fallan al cruzarse para $(3,8)$. La suficiencia de [Cedar.Share](src/CedarBank.lean) vale para todo $r\ge2,t\ge1$. La equivalencia en [Cedar.sharing](src/CedarJoin.lean) usa la hipótesis estricta. Los umbrales 14 y 16 de [Cedar.critical y exceptional](src/CedarFinal.lean) se refieren al **exceso de una capa alta** a partir del cual puede omitirse su índice de presupuesto.

En [CVII](notes/107-precio-unico-y-deuda-acotada.md), para $r\ge2,t\ge1,d<4r^2$, [Juniper.onePrice](src/JuniperClose.lean) establece

$$
\neg\,\mathrm{Counter}(r,t)\quad\Longleftrightarrow\quad
\exists W,\quad \mathrm{smooth}(W)\ \land\
\mathrm{Clear}(r,t,\lceil3t/2\rceil,W).
$$

El precio entero cumple $W(a,x)-W(f,g)\le[f-a]_+ + [x-g]_+$ para todos los pares enteros. `Clear` incluye $|W|\le2d$ en anchuras admisibles. La identificación adicional con [Birch.Packing](../notes-104-105/src/BirchPack.lean) usa $r\ge3,\ t\le r+2$. Se cumplen las dos restricciones en las especializaciones de alturas **14** para nueve desde 16 y **15** en doce con diez.

1. **Necesidad.** Suponiendo el signo favorable, [Juniper.choose y extend](src/JuniperEnd.lean) y [floorMid](src/JuniperArc.lean) producen un precio con carga cuya sección central es $W$. En una alta, aumentar la anchura exterior en $\lceil x/r\rceil-p$ da una baja. [Juniper.general](src/JuniperLimit.lean) controla el aumento por $\lceil3t/2\rceil$. El [recorte](src/JuniperClip.lean) conserva la desigualdad de la pieza. [normalize](src/JuniperRank.lean) y [compress](src/JuniperHalf.lean) dejan solo los umbrales positivos.
2. **Presupuestos.** [needIff y splitBudget](src/JuniperInverse.lean) conservan la condición adicional de la cara de conteo $2r$. En un paso baja–alta con conteo alto $m=2r$ se exige que la anchura exterior derecha quepa en el resto $R$. En deuda cero se entra sin consultar el umbral. Para deuda positiva, una carga de entrada menor permite todos los pasos que permitía una mayor.
3. **Propagación.** [Reach y Clear](src/JuniperReach.lean) consideran todas las continuaciones permitidas. Alcanzar $j>h$ invalida el precio aunque ese estado no se expanda. [Juniper.remove](src/JuniperClose.lean) equivale a eliminar los umbrales de `Half`. Se toma la menor carga alcanzada para cada par y deuda positiva, con valor $B+1$ si no se alcanza. El centinela da presupuesto imposible porque exigiría una carga a lo sumo $-1$. La estimación finita del número de descensos en §3 es un argumento escrito sobre mínimo por estado.
4. **Ciclos arbitrarios.** [Juniper.transfer y totalCost](src/JuniperFinal.lean) suman la desigualdad de precio efectivo en cualquier sucesión de contactos completos. La suficiencia con `Half` no requiere suavidad del precio ni monotonía de sus umbrales. [AuditPeriods](checks/AuditPeriods.lean) añade `cycleFromClear`, que iguala las dos cuentas de los extremos mediante periodicidad para todo $N>0$, incluidos 1 y 2. También especializa la equivalencia en `nine` y `twelve`, descarta cualquier `Clear` de altura no negativa para diez desde 130 y comprueba la aritmética final del déficit condicionada al cierre, balance y margen. Estos cinco resultados reutilizan las demostraciones de base.

Las alturas 14 y 15 acotan la deuda que basta permitir. No se prueba que sean mínimas ni se acotan las longitudes de las cadenas. [JuniperLoss](src/JuniperLoss.lean) excluye la altura cero para nueve en 16 y desde 22, y para diez en 12. No se da esa exclusión para nueve en 17–21. Las proyecciones omiten contactos. El contraste con precios lineales es escrito. [JuniperLift](src/JuniperLift.lean) certifica el ejemplo que impide una dilatación indiscriminada.

## Qué se ejecutó

Se compilaron en limpio con Lean 4.37.1 y `Std` los módulos necesarios para estas dos notas. De los 97 módulos de prueba distintos, 59 proceden de [b375bed](https://github.com/Ivaj1/erdos-612-even-case/commit/b375bed7a58c2ed73211d82313c1f9dd03037b96) y coinciden byte a byte con los [archivos indicados](checks/inherited.json). Uno se lee del ZIP de XI, 26 de XXI–CIII y 32 de CIV–CV. Se incorporan 21 módulos de CVI y 17 de CVII. Las dependencias compartidas se construyen una sola vez en la ejecución conjunta.

| Registro | Módulos de prueba usados | Consultas de axiomas | Firmas `#check` |
|---|---:|---:|---:|
| [Audit113](evidence/audit113.txt) | 78 | 93 | 17 |
| [Audit114](evidence/audit114.txt) | 73 | 86 | 23 |
| [AuditPeriods](evidence/periods.txt) | Usa las dos cadenas | 5 | 0 |

Las 179 consultas originales incluyen 176 nombres distintos y cubren los 171 teoremas nuevos. Las 184 consultas totales devuelven únicamente `propext`, `Classical.choice` y `Quot.sound`. La inspección de fuentes y el [verificador](verify.py) comprueban, entre otros, la ausencia de `sorry`, `admit`, `native_decide` y axiomas añadidos. `leanchecker` reprodujo los [100 módulos](evidence/replay.txt), incluidos los tres módulos de auditoría. El listado se ordena para comparar ejecuciones. [Registro conjunto](evidence/run.txt).

Los [controles 113](evidence/examples113.txt) y [114](evidence/examples114.txt) comparten testigos y rutinas de lectura y comprobación de [CI](../notes-21-103/checks/controls108.py). Las comprobaciones adicionales siguientes se escribieron por separado, sin importar esos programas. Comparten los datos matemáticos de las notas. Ningún resultado de Python es premisa de las demostraciones Lean.

* [verify_ten.py](checks/verify_ten.py) coteja las tablas con las expresiones de Lean y evalúa las 75 formas en los 4.096 vértices de la caja de errores y sus pendientes. Reconstruye las anchuras mediante la recurrencia de excesos centrados, comprueba el retorno de ambas coordenadas y recorre cada centro con ambos cobros. En 130–239 verifica 107.336 centros y obtiene déficit uno en cada período. Comprueba también 240 y 1000. [Salida](evidence/ten.txt).
* [verify_debt.py](checks/verify_debt.py) contrasta la inversión de carga y el paso baja–alta con presupuestos explícitos en $(2,1)$ y $(2,3)$. En el primero compara además 115.611 pares de umbrales con todos los repartos y 533.723 pares de presupuestos enfrentados. El segundo incluye tanto aceptación como rechazo por la condición exterior de conteo $2r$. Se comprueban también los dos arcos que refutan el precio lineal en $(16,9)$ y $(12,10)$. [Salida](evidence/debt.txt).
* [verify_heights.py](checks/verify_heights.py) agrupa las ternas altas con pieza por anchura y exceso en cinco pares de parámetros. El máximo aumento para obtener una baja es 14 en $(16,9)$ y 15 en $(12,10)$. Las proyecciones de deuda cero tienen pérdidas 2 y 5, pero 17 y 13 parejas respectivamente incumplen $x+y\le2rq$. [Salida](evidence/heights.txt).

## Reproducción y procedencia

Para el control conjunto, seguir las [instrucciones en esta carpeta](README.md). El control de alturas se ejecuta por separado. Alternativamente, los manifiestos de [CVI](checks/inputs113.sha256) y [CVII](checks/inputs114.sha256) conservan las entradas ejecutables de cada entrega y las salidas esperadas. Desde aquí se pueden exportar a dos directorios nuevos y usar los guiones originales con `sh` y `diff`.

~~~sh
set -e
python3 verify.py --export 106 nota-106
(cd nota-106 && sha256sum --quiet -c SHA256SUMS && sh reproduce113.sh)
python3 verify.py --export 107 nota-107
(cd nota-107 && sha256sum --quiet -c SHA256SUMS && sh reproduce114.sh)
~~~

Se verificaron la integridad de los ZIP y los manifiestos originales. Las entradas individuales coincidieron con las del acumulado XI–CVII. Los 86 archivos compartidos de notas y paquetes de XI–CV permanecen idénticos. La edición pública añade enlaces, instrucciones y precisiones sobre hipótesis, inversión de los pasos y alcance de la existencia del precio. Se mantienen los bytes de las fuentes, controles y salidas originales. El [manifiesto público](SHA256SUMS) cubre esta edición. Las huellas de entrada antes de la edición son las siguientes.

| Entrada | SHA-256 |
|---|---|
| XI–CVII, ZIP | `9209196487a90f80c902018f84c59203f8fd9ce2fee1473d1132f28054e1d303` |
| CVI, manuscrito | `7769a427f9c9da2de476971315ee77964340caee9d9ab0b01ce8f638e53873fc` |
| CVI, ZIP | `5a5c84a4b29cde70f9c928988bcceb7cad5002e909e3e7c501bdc443f9f995d8` |
| CVII, manuscrito | `be4631451993f754abc6e89f1a07f8f28c84dab404ecaac19be4ee1faa319f90` |
| CVII, ZIP | `415f07e3ea6b4c9561ea5398335b0f2980dcaa36f1973a427d281e1042899d1c` |
