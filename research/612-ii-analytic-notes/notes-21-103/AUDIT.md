# Alcance de la reproducción de XI–CIII

[Guía de resultados](README.md) · [Catálogo](CATALOG.md) · [Manifiesto SHA-256](SHA256SUMS) · [Entradas de cada nota](inventory.json) · [Registro de módulos](evidence/modules.tsv)

## Procedencia y edición

Se cotejaron los cuatro originales que se enumeran a continuación. Las huellas identifican la entrega previa a la edición para Git. Para comprobar este directorio se utiliza su propio manifiesto.

| Original | SHA-256 |
|---|---|
| `Erdos612-ii-XI-CIII.zip` | `e94d0155ba9c152cd367d5bf72339e224a53e00896007ae801bb3816b002b83f` |
| `Erdos612-ii-XI-CIII.md` | `0bd42a3744561a516a87235fcefdf44f7a873cef22f3a0eecd1d6932535b14d1` |
| `Erdos612-ii-criterio-alternante-Lean.zip` | `7cca97549d06cb895e84dfac362023caefdb2a50ad0c2cb70d831925cc4b9f0a` |
| `Erdos612-ii-criterio-alternante.md` | `1b86144425761dafda97d81249548bb37327feb253ecf9188d48d7f94916ddc5` |

Se comprobó el contenido de los siete ZIP acumulativos y los 89 paquetes individuales, incluidos sus manifiestos, la correspondencia de los textos internos y externos y la identidad de las dos copias de CIII. Cuatro notas de enlace (XXX, XL, XLVII y LIII) aportan fuentes directamente en los acumulativos. Los diez paquetes individuales de [XI–XX](../notes-11-20) ya publicados son idénticos a los recibidos. Su índice de aquella edición cambiaba el rótulo editorial.

La presente edición incorpora 79 notas individuales y los cuatro ensamblajes. Se han ordenado los ficheros por tipo y se han conservado los bytes de las fuentes Lean, los controles, los guiones individuales y las salidas de referencia. Se adaptaron cabeceras, enlaces e instrucciones de extracción, se indicaron actualizaciones de alcance y se sustituyeron los índices de empaquetado por un catálogo y una guía común. Se conservaron incluso los espacios finales de 29 líneas de los controles y fuentes. Las observaciones sobre cómo se verificó cada versión en su día son históricas. No se incluyen copias repetidas de los textos, ZIP anidados, objetos compilados ni cachés.

## Cómo reproducir

Se necesita Linux con enlaces simbólicos, Python 3.10 o posterior y la distribución de Lean [4.37.1](lean-toolchain), compilación `6be762c4573d467cf3159beda61a8e74cc269a36`. El único import externo de estas fuentes es `Std`. Conserve el árbol de la rama. El verificador usa los diez archivos de XI–XX y [PeriodBound](../PeriodBound.lean) de la carpeta superior, todos fijados por huella. Use una carpeta temporal con espacio libre y deje activas las aserciones de Python.

```sh
cd research/612-ii-analytic-notes/notes-21-103
sha256sum --quiet -c SHA256SUMS
python3 verify.py 11-103 --plan
python3 verify.py 103
python3 -B recheck103.py
python3 crosscheck.py | diff -u evidence/crosscheck.txt -
```

* [verify.py](verify.py) admite un número o un intervalo inclusivo. Con `--plan` resuelve importaciones y comprueba las huellas, las declaraciones de dependencias y las consultas esperadas, sin compilar. Con `--python-only` ejecuta los controles. Con `--lean-only` compila y coteja las salidas de Lean. Sin esas opciones ejecuta ambas comprobaciones.
* Para repetir **todo** use `python3 verify.py 11-103 --jobs 3`. Elija `21-103` para la ampliación con sus dependencias. Cada invocación parte de un directorio temporal nuevo. Por defecto se usa un proceso. Algunos módulos de aritmética pueden requerir varios GiB por proceso. Si los recursos son limitados reduzca `--jobs`. Un fallo detiene la comprobación.
* [recheck103.py](recheck103.py) recompila únicamente CIII y ejecuta `leanchecker --verbose` sobre los módulos locales, en lotes de hasta seis y con un hilo. Se comprueba la [lista de resultados](evidence/leanchecker103.txt). Es una repetición de las declaraciones de cada módulo sobre sus importaciones. No se invoca `--fresh` para reconstruir la biblioteca estándar.
* Para la vía de un guion individual, `python3 verify.py 103 --export nota-103` crea una carpeta nueva con las fuentes necesarias, los controles y un manifiesto local. En ella se puede ejecutar `sha256sum -c SHA256SUMS` y `sh reproduce110.sh`. El número del guion es el de la entrega técnica, que difiere del ordinal de la nota. Los cuatro ensamblajes usan directamente `verify.py`.

## Qué se compara

El inventario separa 1.432 combinaciones de nombre de módulo y contenido, incluidas las fuentes ya publicadas. En `src` hay 1.251 fuentes. Los nombres `BeamSlack`, `SeaWitness`, `QuayEnd` y `TideLimit` tienen dos versiones. El adaptador [ThreeTools](src/variants/ThreeTools.lean) de XLVII y LIII importa `Cycle` en lugar de declarar otra vez lemas de `Endpoint` y `Cycle`. Es la selección prevista en los guiones de integración originales. En una prueba adicional, combinar por nombre la versión autónoma de `ThreeTools` con `Cycle` hizo que Lean rechazara `JoinThousand` y `JoinFive` por la declaración duplicada `E612.Cycle.Period`. Con el adaptador previsto, ambos ensamblajes compilaron y reprodujeron los registros. El inventario selecciona el adaptador solo para XLVII y LIII.

La reproducción tomó las fuentes de los originales y reconstruyó cada entorno de importación. Se ejecutó `lean -j1 -o ...` en orden de dependencia, con varias tareas simultáneas y `LEAN_PATH` aislado. En una misma ejecución se comparte un resultado únicamente cuando coinciden el nombre, el texto y las dependencias transitivas ordenadas. El registro TSV da la clave de la tarea, la huella de la fuente, las claves de sus importaciones locales directas, el número de consultas de axiomas y la huella de la salida de texto. Estas huellas corresponden a la salida del compilador y de las consultas, no al binario `.olean`. El verificador reconstruye el plan y contrasta cada salida. Distintos nombres de notas pueden referirse a una misma tarea.

| Selección | Tareas Lean con dependencias compartidas | Consultas `#print axioms` |
|---|---:|---:|
| XI–CIII | 1.761 | 5.048 |
| XXI–CIII | 1.700 | 4.430 |
| CIII | 59 | 59 |

Son invocaciones de consulta. Una declaración puede figurar en varias auditorías. La suma por filas del catálogo cuenta de nuevo las dependencias compartidas. En XI–CIII se cotejaron 93 ejecuciones de controles Python (92 programas distintos, `controls13.py` se comparte). Se compararon sus salidas byte a byte con las suministradas. Los controles finitos complementan la argumentación. No se usaron como oráculos para Lean.

## Resultado de la ejecución

Se aceptaron todas las tareas del inventario seleccionado. Los 111 registros de Lean, incluidas las salidas de enlace, coincidieron byte a byte. En las 5.048 consultas, **66** no necesitaron ningún axioma. En las demás solo aparecieron `propext`, `Classical.choice` y `Quot.sound`, en distintos subconjuntos. La inspección de fuentes no encontró `sorry`, `admit`, `native_decide`, declaraciones de axiomas ni pasos de prueba inseguros. La compilación produjo [cuatro advertencias](evidence/compiler-warnings.txt) sobre un nombre de variable, un argumento de simplificación, sintaxis de estructura y un lema con nombre obsoleto. Se preservaron en la huella de salida de cada módulo afectado.

La ejecución acumulada se hizo directamente desde los archivos de origen, aislando las variantes y usando los guiones de las notas de enlace para obtener sus dependencias. Se cotejaron todos los archivos seleccionados con la edición de Git y cada tarea con el registro. También se probó el verificador de esta edición para [CIII](evidence/reader103.txt), con `--plan` para todo el acumulado y con [los 93 controles](evidence/python-run.txt) mediante `--python-only`. Las comprobaciones de `leanchecker` se limitan a CIII. No se presenta la reproducción como un segundo desarrollo independiente de las pruebas.

## Lectura matemática y controles independientes

* [CIII](notes/103-criterio-alternante.md) contiene 58 módulos de prueba y uno de consultas. El [registro](evidence/audit110.txt) incluye `Quoin.criterion`, `Quoin.sharp`, `Quoin.universal` y `Cant.necessary`. La prueba del criterio usa solo los trece módulos de la cadena hasta [QuoinTest](src/Q/QuoinTest.lean), sin hipótesis sobre las progresiones para nueve. La existencia del precio se obtiene tomando un mínimo entero. [Quoin.highest](src/Q/QuoinEnvelope.lean) da la comparación con cualquier precio que satisfaga ambas cotas y pague todos los tramos.
* [crosscheck.py](crosscheck.py) es un control finito adicional. Lee los datos de las siete listas de CI directamente de las fuentes Lean y reconstruye las anchuras, los contactos y los cortes sin usar la tabla de ejemplos del control original. Reproduce seis saldos $-1$ y uno nulo, y el reparto en 2 tramos de una capa y 40 de tres en rango 12. También recorre los tramos alternantes de longitudes 1, 3 y 5 para $(2,1)$, prueba los cierres y obtiene precios simultáneos en esa prueba finita. La [salida](evidence/crosscheck.txt) incluye el margen exacto en 288 y la pendiente positiva de la última desigualdad afín de CIII. El caso general usa los teoremas de la nota.
* La condición de [LX](notes/060-fronteras.md) falla en una palabra admisible de rango 32 con superávit 871 según [LXI](notes/061-reparto-variable.md). [LXXIII](notes/073-precio-cuadratico.md) descarta su condición de entrada en rangos pares desde 80. [LXXIV](notes/074-flujo-y-cuatro-direcciones.md) muestra un fallo de (4) en rango 30 en el modelo relajado. Ninguna de esas obstrucciones proporciona una palabra deficitaria para esos parámetros.
* [CII](notes/102-precio-y-diferencia.md) trabaja con intervalos **entre cortes pequeños consecutivos**, según la definición de esa nota. [Oblique.impossible](src/O/ObliqueEnd.lean) trata precios enteros de la diferencia. El paso a reales usa la parte entera y el coste entero. En CIII la cota cuantitativa real se argumenta directamente por suma de desigualdades.
* Para [XLIII](notes/043-nueve-500.md) se reprodujeron los cálculos de [2.715 celdas y 52 intervalos](evidence/examples50.txt). Para [XLIX](notes/049-ocho-400.md) se reprodujeron [los perfiles, 7.762 contrastes y la comparación exterior](evidence/examples56.txt). La propagación geométrica, el paso por fronteras y el ensamblaje con las hipótesis formales requieren los argumentos escritos. Repetir el código suministrado no constituye una segunda implementación de esa geometría. En [C](notes/100-nueve-desde-2000.md) las trece comprobaciones de `RillCost` están dentro de Lean.
* La [reducción a palabras](README.md) se cotejó con las fuentes anteriores, que coinciden con los tres archivos correspondientes de v30. No se ha reconstruido el proyecto de grafos, su inventario de certificados ni una biblioteca única que importe simultáneamente versiones incompatibles. Esta auditoría distingue los enunciados comprobados en Lean de las deducciones en papel, las comparaciones externas y los ejemplos. No certifica cada línea de la exposición matemática.

Ivaj · Elaboración y comprobación con asistencia de IA de OpenAI.
