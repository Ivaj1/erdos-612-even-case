# Erdős #612(ii) · Notas CXXV–CXXVII

**Ivaj** · Investigación, formalización, programación, auditoría y redacción con asistencia de modelos de IA de OpenAI.

[Índice de la serie](../README.md) · [Auditoría y dependencias](AUDIT.md) · [Prueba de ocho](src/AspenEight.lean) · [Hipótesis explícitas en Lean](checks/AuditHeight.lean) · [Manifiesto](SHA256SUMS)

## Resultado principal

Para enteros $r\ge200$ y $N\ge1$, sean $a_i,u_i$ enteros positivos de periodo común $N$. Si para todo $i$ se cumple

$$
 a_{i-1}+a_i+a_{i+1}=24r-8+u_i,\qquad
 \frac{a_i}{u_i}+\frac{a_{i+1}}{u_{i+1}}\le 2r,
$$

entonces $\sum_{i=0}^{N-1}a_i\ge8rN$. Se alcanza la igualdad con $a_i=8r$, $u_i=8$. La cota es **incondicional para toda palabra admisible** en este rango. Incluso bastan las hipótesis anteriores, más débiles que los contactos originales. No se exige una longitud mínima de las componentes, una cota adicional de anchura ni una condición de saldo.

Por la reducción de grafos citada en la [auditoría](AUDIT.md), para cada uno de estos $r$ existen $C,N_0$ independientes del grafo y su orden tales que todo grafo simple finito conexo, libre de $K_{2r+1}$, de grado mínimo **exactamente** $8(3r-1)$ y orden $n\ge N_0$ satisface $\operatorname{diam}(G)\le n/(8r)+C$.

| Nota | Qué se demuestra | Qué se conserva como límite |
|---|---|---|
| [CXXV · Precio por altura](notes/125-ocho-precio-de-altura.md) | $t=8$, $r\ge250$, con 47 iteraciones uniformes. | [XLIX](../notes-21-103/notes/049-ocho-400.md) partía de 400 y usaba comparaciones racionales externas. |
| [CXXVI · Unión de precios](notes/126-union-de-precios-por-niveles.md) | Una sola función para pasos entre niveles, un criterio de entrada y el desplazamiento mínimo para perfiles dados. | La aplicación escrita a $t=9$ usa [C](../notes-21-103/notes/100-nueve-desde-2000.md) y conserva $r\ge2000$. |
| [CXXVII · Ocho desde 200](notes/127-ocho-desde-200.md) | $t=8$, $r\ge200$, con 67 iteraciones uniformes. | El ejemplo en $r=150$ impide reutilizar directamente ese precio. Tiene saldo positivo. El umbral 200 es suficiente. |

En total se incorporan a esta demostración uniforme de ocho los 200 enteros entre 200 y 399 respecto de XLIX, incluidos los 50 entre 200 y 249 respecto de CXXV. El cambio se refiere al método de prueba. La [clasificación asistida v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es anterior y separada.

Aquí **analítica** significa que un argumento por desigualdades y potenciales se combina con aritmética finita uniforme comprobada en el núcleo de Lean. La misma recurrencia sirve para todos los rangos y periodos. No se importan certificados por rango ni se recorre el inventario de v30. Sigue abierta la demostración puramente analítica de la clasificación entera.

## Reproducción desde un clon de la rama analítica

Usar Lean **4.37.1** con `leanchecker` en `PATH`, Python 3.10 o posterior sin optimización, `sha256sum` y una consola POSIX. El paquete sólo requiere la biblioteca estándar de Lean y la de Python. Conservar las carpetas anteriores en su sitio. Desde la raíz del repositorio ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-125-127
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
python3 -I -B checks/compare.py
~~~

El [verificador](verify.py) comprueba los hashes, recompila 66 módulos con un `LEAN_PATH` temporal vacío al inicio, compara las firmas y los axiomas, reproduce los módulos con `leanchecker` y ejecuta los controles. Se puede reducir `--jobs` a 1. La última orden contrasta las 114 filas completas de las dos recurrencias con el cálculo por vértices. Véanse [ejecución](evidence/run.txt), [módulos](evidence/replay.txt), [puente](evidence/bridge.txt) y [comparación](evidence/compare.txt). Para ejecutar sólo los controles numéricos del verificador, usar `python3 verify.py --controls-only`.

Para aislar una nota se puede exportar a una carpeta inexistente. Por ejemplo, desde este directorio

~~~sh
set -e
python3 verify.py --export 127 nota-127
cd nota-127
sha256sum --quiet -c SHA256SUMS
sh reproduce134.sh
sh reproduceLimit134.sh
~~~

Los números internos 132, 133 y 134 identifican los guiones recibidos para las notas 125, 126 y 127. La exportación restaura las fuentes, programas y salidas originales de cada sesión. El texto y las comprobaciones adicionales de la auditoría se consultan en este directorio. Evitar reunir todos los módulos de la serie en una única ruta de importación. CIX y CXXVI contienen dos ficheros distintos llamados `SprucePrice.lean`.
