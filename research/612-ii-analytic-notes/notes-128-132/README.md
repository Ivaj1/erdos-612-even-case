# Erdős 612(ii) · Notas CXXVIII–CXXXII

**Ivaj** · [Índice de la serie](../README.md) · [Auditoría y corrección en la diagonal](AUDIT.md) · [Manifiesto](SHA256SUMS)

## Resultado

Para enteros **$r\ge360$ y $t\ge1$**, con $d=t(3r-1)$, la cota eventual de diámetro vale **si y sólo si $t\le9$**. Para cada par fijo se piden constantes $C\in\mathbb R$ y $N_0\in\mathbb N$ que funcionen para todo grafo simple finito conexo, sin $K_{2r+1}$, con grado mínimo **exactamente** $d$ y $n=|V|\ge N_0$.

$$
\operatorname{diam}(G)\le \frac{n}{rt}+C .
$$

La [síntesis de CXXXI, `5](notes/131-clasificacion-360.md) combina los signos. La demostración usa argumentos escritos, lemas en Lean y aritmética exacta común a los rangos. Prescinde de los certificados por rango del inventario v30. Sigue abierta la demostración analítica de toda la clasificación, en particular la extensión uniforme para nueve hasta el rango 16.

| Nota | Alcance de la contribución | Evidencia principal |
|---|---|---|
| [CXXVIII](notes/128-perfiles-nueve-390.md) | $t=9$, positivo desde 390 | Contactos enteros, 98 actualizaciones de perfil y [partición corregida](checks/Crossing.lean) |
| [CXXIX](notes/129-ocho-115.md) | $t=8$, positivo desde 115 | Bastan las parejas, 80 actualizaciones |
| [CXXX](notes/130-negativos-360.md) | $t\ge10$, negativo desde 360 | [Once en Lean](src/MarshWhole.lean), ocho fórmulas con cálculo externo para 12–57 y resultados previos en 10 y desde 58 |
| [CXXXI](notes/131-clasificacion-360.md) | $t=9$, positivo desde 360 y clasificación de ambos signos desde 360 | Mejora de la entrada de CXXVIII, 111 actualizaciones |
| [CXXXII](notes/132-siete-40.md) | $t=7$, positivo desde 40 | 17 actualizaciones sobre $40\le r\le64$ y [LXXXVI](../notes-21-103/notes/086-siete-65.md) desde 65 |

Los resultados positivos tratan todo periodo positivo y permiten igualdad en la palabra constante. Los umbrales son suficientes. Los perfiles son cálculos racionales externos. En once, `E612.Marsh.eleven` produce la palabra cíclica completa para todo $r\ge360$ sin datos de Python. El enlace con grafos se justifica mediante los teoremas previos detallados en la [auditoría](AUDIT.md). La clasificación conjunta carece de una formalización integral en esta serie.

## Reproducción desde el repositorio

Usar un clon de esta rama o del commit, con las carpetas hermanas y `lean/Odd`. Se requiere Linux, Python 3.10 o posterior sin optimización, Lean 4.37.1 con `Std` y `leanchecker` de esa instalación. Con `elan` se puede seleccionar la versión mediante `export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1`. Desde `research/612-ii-analytic-notes/notes-128-132` ejecutar

~~~sh
set -eu
sha256sum --quiet -c SHA256SUMS
python3 -I -B verify.py --jobs 3 --replay
python3 -I -B checks/crossing.py
~~~

`verify.py` reconstruye 67 módulos en un directorio temporal nuevo, compara las firmas y los axiomas, repite los módulos con `leanchecker` y verifica todos los cálculos de perfiles y familias. `--jobs 1` reduce la memoria de compilación. `checks/crossing.py` compila y repite por separado el lema de partición. Para ejecutar sólo los controles numéricos usar `python3 -I -B verify.py --controls-only`. Véanse [salida general](evidence/run.txt), [módulos](evidence/replay.txt), [diagonal](evidence/cutcheck.txt), [perfiles](evidence/profiles.txt) y [familias](evidence/families.txt).

El control complementario de la nota C tiene un árbol anterior más grande y separado. El siguiente comando reconstruye sus 441 dependencias desde las fuentes y comprueba el módulo de especialización con `leanchecker`.

~~~sh
python3 -I -B checks/local360.py
~~~

Si se dispone de una compilación de confianza de C, `--lib DIRECTORIO` reutiliza los 441 archivos `.olean` y compila de nuevo únicamente `Local360`. Ésta es la modalidad ejecutada en la auditoría adicional. `--source Local360.lean` permite inspeccionar el texto generado guardándolo en un archivo nuevo. La [salida](evidence/extra.txt) identifica su SHA-256.

Para reproducir un solo paquete, las notas incluyen el comando correspondiente. Por ejemplo, desde este directorio y con `xargs -P` disponible

~~~sh
set -eu
python3 verify.py --export 130 nota-130
cd nota-130
sha256sum --quiet -c SHA256SUMS
sh reproduce137.sh
~~~

La exportación conserva las fuentes y los controles de la entrega. Los manuscritos revisados se leen en [notes](notes). La [relación de dependencias](checks/inherited.json) evita duplicar fuentes anteriores. El `CoveEnd.lean` de CXXXII y el homónimo de la serie anterior deben permanecer en entornos separados. Ningún comando requiere el inventario de v30 ni ejecutar `lake build`.

## Autoría y procedencia

Ivaj. Se emplearon ChatGPT y Codex de OpenAI para la investigación, las pruebas, la programación, la exposición y la comprobación adicional. Esta publicación documenta resultados asistidos por ordenador. El alcance exacto de los controles y los argumentos escritos se detalla en [AUDIT.md](AUDIT.md).
