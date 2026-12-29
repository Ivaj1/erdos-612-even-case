# Qué se ha comprobado en CIV y CV

[Resumen](README.md) · [CIV](notes/104-empalmes-y-redistribucion.md) · [CV](notes/105-intervalos-disjuntos-y-niveles.md) · [Fuentes](src) · [Controles](checks) · [Salidas](evidence)

## Correspondencia matemática

* **Del grafo a la palabra.** Se cita [eventual_iff](../../../lean/Odd/Eventual.lean) con grado mínimo igual a $d$. [width_iff](../../../lean/Odd/ScalarWord.lean) da un testigo acotado si falla la cota. [list_iff](../../../lean/Odd/Contacts.lean) usa $(a_i-1)/u_i+1$ con división natural, igual a $\lceil a_i/u_i\rceil$ para datos positivos. La resta natural coincide con la parte positiva en los cobros de [Large.Counter](../notes-21-103/src/L/LargeCounter.lean). En la otra dirección `Word.refute` acepta cualquier período positivo. Así no se necesita verificar un límite de búsqueda para el período construido en CV. El enlace con los grafos es una identificación escrita con los teoremas previos. No se compiló la clasificación.
* **CIV.** [Beach.criterion](src/BeachPrice.lean) usa `Quoin.Clock`, disponible por [canonical](../notes-21-103/src/Q/QuoinBudget.lean) con el techo de CIV y $0\le2j<d$. La existencia del precio es condicional a la ausencia de déficit. [Beach.short](src/BeachShort.lean) permite sustituir un tramo por otros dos, cada uno estrictamente más corto, sin exigir que la longitud **total** disminuya. [Beach.trade](src/BeachTrade.lean) exige las condiciones de `Shift`, incluidos los flancos. La obstrucción de [Crest.family](src/CrestMain.lean) exige $10K\le11r$, $K$ entero no negativo y menos lecturas en total. Es compatible con partir el tramo conservando su longitud. [Knoll.uniform](src/KnollBend.lean) fuerza una diferencia de al menos dos que se anula para precios separables. La extensión a precios reales de CIV, §8, se justifica en papel.
* **CV, contacto.** [Birch.exactRepair](src/BirchShift.lean) y [criterion](src/BirchEquiv.lean) mantienen la alternativa de descenso del conteo y exigen incrementos periódicos enteros no negativos con cota $2d-a_i$. [pack](src/BirchPack.lean) utiliza $r\ge3$, $t\le r+2$ en el dominio $t\ge1$. Incluye $t=9$ desde $r=7$ y el par $(12,10)$. En [mark](src/BirchSave.lean) los índices representan inicio y longitud. Para $E>0$ se exige la marca de cinco, para $E>C$ ambas de cuatro y para $E>2C$ también la de tres. Las igualdades se quedan en la categoría anterior. Cubrir las marcas basta para incrementos enteros. La necesidad local para pagos binarios se deduce en papel de (3). No se identifica $\nu$ con el coste mínimo de reparación.
* **CV, equivalencia.** [Packed](src/BirchMean.lean) admite huecos y adyacencia, sin solapamiento. Un intervalo más largo que una vuelta no cabe en ella, aunque conserva su obligación de cobertura al levantar la palabra. Si no caben $\Delta>0$ marcas en ninguna vuelta, los incrementos del potencial de CV, §5, suman $N\Delta$ antes del recorte y cubren cada marca con masa al menos $N+1$. [El recorte](src/BirchSave.lean) conserva esta propiedad, incluso con $C=0$. [El redondeo de sumas acumuladas](src/BirchRound.lean) en $N+1$ vueltas conserva los topes y deja déficit al menos $(N+1)\Delta-N\Delta=\Delta$. En sentido contrario una palabra completa deficitaria carece de marcas. Para $\Delta\le0$ la desigualdad es automática.
* **CV, componentes.** [setUp y fieldFit](src/BriarPressure.lean) pasan de contactos completos a signos enteros a escala común y a las hipótesis de `Fit`. [component y nine33](src/BriarFinal.lean) se aplican ya a cualquier subcadena de $k>0$ altas alternantes de signo estricto con $G>0$, sin exigir maximalidad. La longitud es $2k+1$ e incluye las dos bajas de los extremos. Con $k=3m+1$, $G\ge1$ y $t=9$, resulta $m\le5$. [sixteen y twelve](src/BriarBound.lean) descartan $m\ge5$ en los dos pares especiales. La interpretación por niveles y el tratamiento de una alternancia cerrada por suma de (6) son argumentos escritos. [cycle](src/BriarFlux.lean) y [bounded](src/BriarLimits.lean) verifican directamente el balance entero y su cota para el ciclo, sin integrar ni suponer que cada componente tenga saldo favorable.

## Ejecución y límites

El [verificador](verify.py) recompila en un directorio vacío las dependencias de estas dos notas con Lean 4.37.1 y `Std`. [Trece entradas](checks/inherited.json) coinciden byte a byte con las de la rama en [8bfe456](https://github.com/Ivaj1/erdos-612-even-case/commit/8bfe4568b6858af3cd0829178688a8562cf36c2b). Doce están en `notes-21-103/src`. `HalfCore.lean` se lee del ZIP de XI–XX. Los manifiestos de [CIV](checks/inputs111.sha256) y [CV](checks/inputs112.sha256) fijan las entradas originales para ejecutar cada nota, salvo los manuscritos, que se leen en `notes/`. Se mantiene una sola copia de `BeachLift.lean`.

| Ejecución | Módulos de demostración usados | Consultas sin axiomas | Solo `propext` | `propext`, `Classical.choice` y `Quot.sound` |
|---|---:|---:|---:|---:|
| [CIV](evidence/audit111.txt) | 32, de ellos 19 nuevos | 1 | 3 | 87 |
| [CV](evidence/audit112.txt) | 43, de ellos 29 nuevos | 3 | 0 | 111 |
| [Comprobación adicional](evidence/implications.txt) | Usa las dos cadenas anteriores | 0 | 0 | 4 |

Los 205 `#print axioms` de las entregas cubren 203 declaraciones distintas, incluidos los 200 teoremas de los 48 módulos nuevos. Se cotejaron además 25 firmas. [AuditImplications.lean](checks/AuditImplications.lean) compone los lemas para exponer explícitamente la no separabilidad, las dos cotas de 27 desde `Field` y el período y déficit de la reparación. Utiliza las mismas demostraciones de base. En total [leanchecker reprodujo 64 módulos](evidence/replay.txt), los 61 módulos de prueba distintos y tres de auditoría. La lista se ordena para evitar diferencias en el orden de ejecución. [Registro](evidence/run.txt). Se comprobó además la ausencia de admisiones, `native_decide` y declaraciones axiomáticas añadidas en las fuentes compiladas.

Los [controles de CIV](evidence/examples111.txt) y [de CV](evidence/examples112.txt) son externos a Lean. Comparten los siete testigos, el decodificador y el control de admisibilidad de [CI](../notes-21-103/checks/controls108.py). En $t=10$ reproducen déficit cero para la palabra de rango 12 y déficit uno en los seis ejemplos de rangos 10, 11, 13, 14, 15 y 16. Una igualdad aislada no demuestra el signo universal.

El [control adicional](checks/crosscheck.py) se escribió por separado, sin importar los controles originales. [Resultados](evidence/crosscheck.txt).

* Evalúa los 10 000 pares de cortes para $(2,1)$ frente a todos los puentes de una capa.
* En $(3,5)$ contrasta 1 944 vectores con pagos de 0 a 2, incluidos $C=0$, $E=C$, $E=2C$. Cinco reparaciones válidas con pagos múltiples omiten alguna marca.
* Compara máscaras disjuntas con la iteración de CV y el redondeo en 10 131 familias de intervalos. Incluye todas las familias de longitudes 3, 4 y 5 para $1\le N\le4$ y las de hasta tres marcas para $5\le N\le8$.
* Comprueba períodos de una y dos posiciones y reconstruye la componente de 27 en $(5000,9)$ a nivel 1. Incluida la componente completa, 15 subcadenas con extremos bajos tienen pérdida positiva.

Son pruebas finitas de consistencia. La generalidad de los enunciados descansa en las demostraciones. No se ha repetido la auditoría de las demás series ni se ha obtenido un criterio de signo nuevo para los rangos pendientes.

## Comandos en esta carpeta

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

Para reproducir los dos procedimientos individuales se pueden exportar directorios nuevos con las fuentes y las salidas esperadas. Se necesita un intérprete POSIX y `diff`.

~~~sh
python3 verify.py --export 104 nota-104
(cd nota-104 && sha256sum --quiet -c SHA256SUMS && sh reproduce111.sh)
python3 verify.py --export 105 nota-105
(cd nota-105 && sha256sum --quiet -c SHA256SUMS && sh reproduce112.sh)
~~~

## Procedencia

Las notas y paquetes individuales coincidieron con los del archivo acumulado. Se comprobaron sus manifiestos, la integridad de los ZIP y la identidad de los archivos anteriores de notas y paquetes compartidos con XI–CIII. Para la edición pública se añadieron enlaces, instrucciones y precisiones sobre alcance y reproducción. Los módulos originales y sus controles se conservan sin cambios. Estas huellas identifican las entradas recibidas antes de la edición. El [manifiesto de publicación](SHA256SUMS) corresponde a este directorio.

| Entrada | SHA-256 |
|---|---|
| XI–CV, ZIP | `0a916b56fbf2f5e1c22ac0c77eae720cb7268bcf7abb888375c824ddc06ca4df` |
| CIV, manuscrito | `797353d7b20bb8a2f69fd38fb3fbef31ff1e783e5a89602d30bebc5f7c5455f3` |
| CIV, ZIP | `bf9f732982307f14f167b3b05e9900e4d6b23cb4bc584023b76928ea6dbdc44b` |
| CV, manuscrito | `b7084218f041eafb1a016896e655c3eb51352c658f0a202c0c2bc3c5ed79cf01` |
| CV, ZIP | `bf6fcbc3ea84d22c1147d2dcb3a2488080e93332d7a54bea25c09db9fc9fa19a` |
