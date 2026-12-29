# Erdős 612(ii) · Alcance conjunto de las notas XI–XL

**Ivaj · Nota XL.** Trabajo matemático, experimentación, formalización y redacción con asistencia de IA. Este índice conserva las notas anteriores y añade los enlaces lógicos comprobados en Lean. La demostración puramente analítica completa solicitada sigue abierta.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 40`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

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

La combinación de XXX, XXXV, XXXVI, XXXVII y XXXIX da el siguiente resultado en el nivel de los argumentos en papel con aritmética racional auxiliar,
$$
 \boxed{ r\ge4600,\quad t\ge1\quad\Longrightarrow\quad
      \big(\neg C(r,t)\ \Longleftrightarrow\ t\le9\big). }
$$
No se consulta ningún periodo ni precio de la clasificación computacional v30. La cota $4600$ es suficiente para la combinación de estas fórmulas. No representa el umbral óptimo. Por ejemplo, el resultado híbrido anterior de la nota V ya cubría $t=9$ desde $r=700$ con una triangulación y comprobaciones distintas.

* **Multiplicadores de 1 a 7.** XXX prueba la parte positiva para $t\le5$ en todo rango, para $t=6$ desde $16$ y para $t=7$ desde $1000$. En el rango dos se cubre todo multiplicador.
* **Ocho.** XXXVII da ocho perfiles de una variable desde $r=3000$. En Lean, `Eight.lower` usa `limit` y `splitAll`. El paso de las expresiones a esas hipótesis se justifica en papel con fracciones exactas. El control incluye 165 tipos de pérdida y 5970 intersecciones de intervalos como verificación adicional.
* **Nueve.** XXXVIII usa $N=r+9$ y llega a $r\ge100000$. XXXIX traslada las dos anchuras en una unidad y usa $N=r+4$. Esto conserva las restricciones sobre las siete direcciones de pérdida exteriores y mejora la cota a $4600$. Para toda mezcla se telescopa un solo precio antisimétrico por cadena y las dos reservas se cobran una vez. La construcción incluye 13 bandas y 46 pendientes comunes. El cálculo de las envolventes genera 45 954 tramos unidimensionales intermedios. Se hacen 669, 245 y 37 comprobaciones de intersección para las pendientes del límite exterior, el puente y el interior, respectivamente. `Shift.lower` en Lean necesita `computed` y `divided`. La identificación del precio explícito con esas dos hipótesis se argumenta en la nota, con operaciones de coeficientes en `controls45.py`. La extensión de los tramos a cualquier ciclo sí está formalizada.
* **Desde diez.** XVII da $t=10$ desde $r=500$, XXXV cubre $t=11$ desde $4600$, XXXVI combina cinco familias afines para $12\le t\le215$ desde $4600$, y XXVIII–XXIX cubren $t\ge216$ en todo rango $r\ge3$. La unión para $r\ge4600$ es incondicional en Lean para la definición escalar. No se deduce por monotonía entre multiplicadores.

Por tanto la clasificación conjunta desde $4600$ aún usa aritmética finita para los dos precios. No se presenta como una prueba íntegramente formalizada de su existencia ni como una explicación puramente analítica de todos los umbrales.

## Alcance por debajo de 4600

El dominio completo de los resultados de XI–XXX está en el apartado 1 del índice [XXX](030-enlaces-XXX.md), incluida la propagación por múltiplos. Se añaden las mejoras precedentes y los siguientes resultados estructurales.

* XXXI descarta usar la dirección $(17,11,1)$ fuera de su región al coste de la frontera.
* XXXII da los cuatro contactos equivalentes y prueba la existencia de cinco periodos deficitarios de saldo $-1$ para $t=10$ en $r=10,11,13,14,15$. La familia de siete capas que pierde la validez justo en $r=12$ tiene saldo **positivo** de 303. Explica un salto local de redondeo. No prueba la inexistencia de un ciclo deficitario en $(12,10)$.
* XXXIII reduce un ciclo deficitario a un arco anclado. XXXIV prueba el criterio exacto de transporte con ventanas mínimas y hasta 25 índices por terna para $t=9$ desde $r=16$. Estas equivalencias por sí solas no dan los precios.

La clasificación publicada por vía computacional, que se cita solo como referencia del objetivo, acepta todos los $t$ en rango dos. Los topes para $r=3,4,5,6,7$ son respectivamente $21,16,14,14,13$. Para $8\le r\le15$ el tope es 11, con la exclusión de $t=10$ en los cinco rangos mencionados. Desde $16$ el tope es 9. Falta deducir uniformemente los casos fuera de las familias demostradas, en particular el argumento sin inventarios para $t=9$ entre 16 y 4599, los restantes signos de los rangos bajos y la explicación global del caso $(12,10)$. También falta eliminar los cálculos extensos de los precios y reducir la aritmética de las familias afines.

## Reproducción del ensamblaje

Desde `notes-21-103` se ejecuta

```sh
python3 verify.py 40
```

Esta comprobación reúne 285 módulos y compara las salidas de [`NineFit`](../evidence/NineFit.log), [`Price4600`](../evidence/Price4600.log), [`PriceUnion`](../evidence/PriceUnion.log), [`RayUnion`](../evidence/RayUnion.log), [`ShiftFit`](../evidence/ShiftFit.log), [`InitialRange`](../evidence/InitialRange.log), [`Covered`](../evidence/Covered.log), [`RankTwo`](../evidence/RankTwo.log), [`Regions`](../evidence/Regions.log) con los registros. Los cálculos externos y los pasos en papel de las notas usadas conservan ese carácter. El [catálogo](../CATALOG.md) permite repetirlos por separado.
