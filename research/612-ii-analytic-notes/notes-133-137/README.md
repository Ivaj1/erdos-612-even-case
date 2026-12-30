# Erdős 612(ii) · CXXXIII–CXXXVII

**Ivaj** · [Índice de la serie](../README.md) · [Auditoría](AUDIT.md) · [Manifiesto](SHA256SUMS)

Para cada par de enteros $r\ge300$, $t\ge1$, con $d=t(3r-1)$, la cota eventual de diámetro se cumple **si y sólo si $t\le9$**. Se piden $C$ y $N_0$ que dependan sólo del par y sirvan para todo grafo simple finito conexo sin $K_{2r+1}$, con grado mínimo exactamente $d$ y $n\ge N_0$ vértices.

$$
\operatorname{diam}(G)\le n/(rt)+C .
$$

La prueba combina argumentos escritos, Lean y cálculos exactos externos. Esta vía prescinde del inventario v30. Sigue abierta la demostración puramente analítica para todos los rangos.

| Nota | Resultado | Ingrediente |
|---|---|---|
| [CXXXIII](133.md) | Nueve desde 300 | Reserva conjunta y 140 perfiles para 300–359 |
| [CXXXIV](134.md) | Negativo desde diez para $r\ge300$ y síntesis | Contacto entero, diez familias y duplicación |
| [CXXXV](135.md) | Siete desde 26 | Dos bandas para 26–39 |
| [CXXXVI](136.md) | Ocho desde 92 | 89 perfiles para 92–114 |
| [CXXXVII](137.md) | Siete desde 16 | Transporte con dos pendientes para 16–19 y 20–25 |

Los umbrales son suficientes. Las conclusiones positivas admiten cualquier periodo positivo. Para siete y ocho se usan las desigualdades de parejas. Para nueve se conservan los contactos completos.

## Reproducción

Desde esta carpeta, en Linux con Lean 4.37.1 y su `leanchecker`, Python 3.10 o posterior con aserciones, NumPy y GNU coreutils, ejecutar

~~~sh
set -eu
sha256sum --quiet -c SHA256SUMS
sh verify.sh
python3 -I -B direct.py | diff - evidence/direct.txt
python3 -I -B arcs.py | diff - evidence/arcs.txt
~~~

`sh verify.sh 137` selecciona una nota. Cada paquete tiene su propio directorio temporal de compilación. El guion compara las consultas y los cálculos con las salidas conservadas. Los números de guion van de 140 a 144, siete por encima del número de nota. Los [resultados de la repetición](evidence/build.txt) incluyen los módulos de consulta y la partición de CXXVIII. Las cinco carpetas contienen también los guiones originales. Los dos controles adicionales se explican en [AUDIT.md](AUDIT.md).

Se usaron ChatGPT y Codex de OpenAI en la investigación, formalización, programación, redacción y auditoría. Esta publicación no acredita arbitraje humano.
