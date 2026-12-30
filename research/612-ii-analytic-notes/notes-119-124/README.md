# Erdős #612(ii) · Notas CXIX–CXXIV

**Ivaj** · [Índice de la serie](../README.md) · [Auditoría y límites](AUDIT.md) · [Enunciados comunes en Lean](checks/AuditIntervals.lean) · [Manifiesto](SHA256SUMS)

Estas seis notas dan criterios suficientes para palabras cíclicas y dos familias de palabras deficitarias. **Sigue abierta la clasificación completa por esta vía analítica.** La [clasificación asistida por ordenador de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es un resultado separado. Aquí se usan las reducciones anteriores y se prescinde del inventario de certificados por rango.

## Qué se demuestra

Fijados $r,t$ enteros positivos en los dominios indicados, ponemos $d=t(3r-1)$. En una palabra admisible de periodo $N>0$, el saldo es $E=\sum_{i=0}^{N-1}a_i-rtN$. Los índices se leen módulo $N$ y las condiciones exactas de admisibilidad figuran en la [auditoría](AUDIT.md). El objetivo para cada par positivo es demostrar $E\ge0$ en **todas** las palabras admisibles.

| Nota | Parámetros | Conclusión |
|---|---|---|
| [CXIX · Transporte en dos franjas](notes/119-transporte-en-franjas.md) | $t=9,\ r\ge16$ | Basta una progresión completa de paso tres con anchuras a lo sumo $r+4+\lfloor(2r-1)/6\rfloor$. También basta hallar una anchura $\le r-6$ en cada ventana de $3\lfloor(r+24)/64\rfloor$ capas. Esta segunda hipótesis sólo puede cumplirse desde $r=40$. |
| [CXX · Dos centros](notes/120-dos-centros-en-doce.md) | $(r,t)=(12,10)$ | Basta que toda ventana cíclica de ocho capas tenga una anchura $\le5$, o que una progresión de paso tres tenga todas sus anchuras $\le20$. Hay una regla de mezcla con fase común. |
| [CXXI · Giro central](notes/121-giro-central-doce-catorce.md) | $t=12m,\ r\ge57$ o $t=14m,\ r\ge58$ | Para todo entero $m\ge1$ se construye una palabra de saldo exactamente $-m$. Esto refuta la cota de diámetro en ambas familias por la reducción anterior. |
| [CXXII · Nueve y la franja ancha](notes/122-nueve-franja-ancha-y-balance-global.md) | $t=9,\ r\ge320$ | Se obtiene $E\ge0$ si todas las anchuras son $\ge r-5$. Basta exigirlo en los cuatro extremos de cada paso entre dos cortes marcados. La desigualdad de la sección 6 vale también para mezclas. |
| [CXXIII · Ocho y las reservas](notes/123-ocho-reserva-por-tramo.md) | $t=8,\ r\ge200$ | $(3r-1)E\ge r(r-4)M/198-rK$ con los recuentos de su sección 1. En particular basta $198K\le(r-4)M$. |
| [CXXIV · Saldo entre dos extremos](notes/124-reservas-de-ocho-y-nueve.md) | $t\in\{8,9\}$ | Balance con extremos orientados desde $r=16$ y cota uniforme por extremo desde $r=26$. |

## Cómo leer el balance de CXXIV

Se marca el corte $i$ cuando $2(a_i+a_{i+1})<d$. Avanzamos de tres en tres en **todas** las órbitas. Un paso va de un corte marcado al siguiente corte también marcado en ese avance. Su saldo interior es $m_i=u_{i+1}+u_{i+2}+u_{i+3}-3t$, con $u_i=a_{i-1}+a_i+a_{i+1}-d$.

En cada tramo abierto, guardamos desde el primer paso con $m_i\le\theta$ hasta el último de ellos, incluidos los dos y todos los pasos intermedios. Para ambos multiplicadores, $\theta=1$ si $r=16$ y $\theta=0$ si $r\ge17$. Los tramos sin esos pasos y las órbitas totalmente marcadas no aportan intervalos. Escribimos $M$ para el número total de intervalos guardados y $H$ para la suma **con signo** de los $m_i$ que contienen.

Desde $r=16$, [`Sorrel.transport`](src/SorrelTotal.lean) acota $(3r-1)E$ por abajo mediante $(r-1/3)H$ más un crédito por cada extremo, con el orden intercambiado en la salida. Desde $r=26$, [`Sorrel.uniform`](src/SorrelTotal.lean) da

$$
 (3r-1)E\ \ge\ (r-1/3)H+2C_t(r)M,\qquad
 C_8(r)=\frac{r^2-22r+25}{12},\quad
 C_9(r)=\frac{\min(3r^2-11r+566,9r^2-235r+232)}{84}.
$$

Ambas constantes son positivas en este último dominio. Así, $H\ge0$ basta. Un déficit exigiría $-H>2C_t(r)M/(r-1/3)$. La cota inferior puede ser negativa aun cuando $E>0$. El ejemplo de $r=325$ se reproduce en [los controles exactos](evidence/balance.txt).

## Reproducción desde un clon de la rama analítica

Se necesita la rama `research/612-ii-analytic-notes` completa por las dependencias anteriores. Usar Python 3.10 o posterior, Lean **4.37.1** con `lean` y `leanchecker` en la ruta y una consola POSIX con `sha256sum`. Desde la raíz del repositorio ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-119-124
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [verificador](verify.py) materializa fuentes comprobadas en un directorio temporal nuevo, compila con la biblioteca estándar y compara las salidas de auditoría. Luego reproduce los módulos con `leanchecker` y ejecuta los controles. No requiere mathlib, conexión de red, objetos Lean previos ni los datos de v30. Véanse la [salida completa del comando](evidence/run.txt) y la [lista de módulos](evidence/replay.txt).

Para ejecutar sólo los controles exactos se puede usar `python3 verify.py --controls-only`. Para extraer las fuentes y comprobaciones de una sola nota, por ejemplo CXXIV, usar una carpeta de destino que todavía no exista.

~~~sh
set -e
python3 verify.py --export 124 nota-124
cd nota-124
sha256sum --quiet -c SHA256SUMS
sh reproduce131.sh
~~~

Los números 126–131 de los scripts proceden de los paquetes originales. Cada nota incluye su comando. El [informe](AUDIT.md) delimita la prueba Lean, los razonamientos escritos y el alcance de las comparaciones numéricas.

**Autor y asistencia.** Ivaj. Se utilizó IA de OpenAI en investigación, programación, formalización, comprobaciones en una sesión separada y redacción. No se atribuye revisión humana a estas comprobaciones.
