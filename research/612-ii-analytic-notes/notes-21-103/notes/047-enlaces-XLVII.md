# Erdős 612(ii) · Alcance conjunto de las notas XI–XLVII

**Ivaj · Nota XLVII.** Trabajo matemático, experimentación, formalización y redacción con asistencia de IA. Este índice conserva las notas anteriores y añade los enlaces lógicos comprobados en Lean. La demostración puramente analítica completa solicitada sigue abierta.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 47`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Qué se obtiene

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $r,t$ enteros, $r\ge2$, $t\ge1$, $d=t(3r-1)$. Escribimos $C(r,t)$ si existe un periodo $n\ge1$ de enteros $a_i,u_i$ tales que, con $[x]_+=\max(0,x)$,
$$
\begin{gathered}
 1\le a_i\le2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 k_i=\lceil a_i/u_i\rceil\le2r,\\
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,\qquad
 \sum_i a_i<rtn .
\end{gathered}
$$
Se cuentan las dos posiciones vecinas aun cuando coincidan módulo el periodo. Esta definición es `E612.Large.Counter`.

## Resultado desde mil

Por las notas XXX y XLII–XLVI, con los cálculos racionales auxiliares de XLII y XLIII,
$$
 \boxed{r\ge1000,\quad t\ge1\quad\Longrightarrow\quad
     \big(\neg C(r,t)\ \Longleftrightarrow\ t\le9\big).}
$$
La cota de la unión anterior en XL era 4600. Esta mejora no necesita los certificados de la clasificación computacional v30. No demuestra que 1000 sea óptimo ni explica el salto en 16.

| Multiplicador | Rango suficiente | Argumento y verificación |
|---|---|---|
| $1\le t\le5$ | $r\ge2$ | Positivo en XXX, Lean |
| $t=6$ | $r\ge16$ | Positivo en XXX, Lean |
| $t=7$ | $r\ge1000$ | Positivo en XXV, Lean |
| $t=8$ | $r\ge1000$ | Positivo en XLII, argumento geométrico con aritmética auxiliar y Lean condicional |
| $t=9$ | $r\ge500$ | Positivo en XLIII, argumento geométrico con aritmética auxiliar y Lean condicional |
| $t=10$ | $r\ge500$ | Negativo en XVII, Lean |
| $t=11$ | $r\ge1000$ | Negativo en XLIV, Lean |
| $12\le t\le143$ | $r\ge1000$ | Negativo en XLVI, Lean |
| $t\ge142$ | $r\ge87$ | Negativo en XLV, Lean |
| $t\ge216$ | $r\ge3$ | Negativo en XXVIII–XXIX, Lean |

Positivo significa que vale la cota de diámetro, es decir, que no existe una palabra deficitaria. El signo negativo significa que existe. Los demás resultados de XI–XL se conservan, incluido el signo positivo para todo multiplicador en $r=2$, otras regiones negativas y la propagación de signos negativos por múltiplos.

### Diferencia entre fórmula, demostración y formalización

1. En `BowUnion.lean` se prueba `Bows.allFromTen`, el signo negativo para todo $t\ge10$ desde $r=1000$, sin hipótesis adicionales. La construcción de once usa una trayectoria con dos retrocesos y el enlace exacto. Para el tramo intermedio se usan cinco progresiones y tres fórmulas fijas. Las cotas de coeficientes se prueban en Lean mediante `decide +kernel`. Para multiplicadores grandes se emplea un centro con a lo sumo dos incrementos consecutivos. No se supone monotonía en $t$.
2. `Bows.largeRanks` decide incondicionalmente en Lean todos los multiplicadores distintos de 8 y 9 desde $r=1000$. En los dos multiplicadores restantes se controla cualquier mezcla de ventanas y se discuten en las notas los empalmes y la existencia de los precios. XLII utiliza ocho perfiles, 165 tipos ordenados de pérdida y un control adicional de 5970 intersecciones. XLIII sustituye la triangulación anterior por propagación sobre rectas de contacto. Se generan 2715 celdas interiores, 52 tramos de salida y 806 comparaciones exteriores de tramos, además de las comprobaciones de pendientes y del margen interior.
3. `OctetFit.lean` y `ReachFit.lean` llevan las dos hipótesis de existencia a la misma conclusión escalar. `JoinThousand.lean` reúne todo con las dos hipótesis explícitas `priceOctet r` y `priceReach r`. Para ocho se pide un precio que satisfaga `limit` y `splitAll`. Para nueve se pide uno que satisfaga `computed` y `divided`. La identificación de las fórmulas con esas hipótesis requiere las pruebas de las notas con aritmética racional fuera del núcleo de Lean. El teorema conjunto `Bows.thousand` no formaliza esa existencia.

### Qué sigue abierto en esta vía

El umbral de la clasificación computacional desde $r=16$ exige en particular rebajar los umbrales suficientes en la tabla anterior. Para nueve sigue abierto $16\le r<500$. Para los rangos inferiores hay que justificar los demás signos que aún no cubren las familias conocidas. En particular, XXXII prueba cinco excepciones negativas de $t=10$ en los rangos $10,11,13,14,15$. La familia local que pierde la admisibilidad en $r=12$ tiene saldo positivo 303. No prueba el signo positivo en $(12,10)$. También se necesita sustituir las comparaciones extensas de los precios por desigualdades uniformes para satisfacer la petición de una prueba puramente analítica. No se declara cerrado el problema por estas notas.

## Reproducción del ensamblaje

Desde `notes-21-103` se ejecuta

```sh
python3 verify.py 47
```

Esta comprobación reúne 284 módulos y compara las salidas de [`BowUnion`](../evidence/BowUnion.log), [`JoinThousand`](../evidence/JoinThousand.log), [`OctetFit`](../evidence/OctetFit.log), [`ReachFit`](../evidence/ReachFit.log), [`RankTwo`](../evidence/RankTwo.log), [`InitialRange`](../evidence/InitialRange.log), [`Covered`](../evidence/Covered.log), [`Regions`](../evidence/Regions.log) con los registros. Como en el ensamblaje original, `ThreeTools` se resuelve mediante `import Cycle` para usar las declaraciones comunes sin duplicarlas. Los cálculos externos y los pasos en papel de las notas usadas conservan ese carácter. El [catálogo](../CATALOG.md) permite repetirlos por separado.
