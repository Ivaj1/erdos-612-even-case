# Erdős #612(ii) · Notas analíticas XXI–CIII

**Ivaj · Avance parcial.** La [nota CIII](notes/103-criterio-alternante.md) reduce el problema a una desigualdad sobre tramos alternantes para todos los parámetros. Queda por probarla o refutarla en los rangos pendientes de esta vía. La [clasificación de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) emplea certificados y se conserva por separado.

[Catálogo de las 83 notas](CATALOG.md) · [Auditoría y dependencias](AUDIT.md) · [Notas XI–XX](../notes-11-20/Erdos612-ii-XI-XX.md) · [Índice de la serie](../README.md)

## El problema y la reducción previa

Fijados enteros $r\ge2$ y $t\ge1$, sea $d=t(3r-1)$. Se pregunta si existen constantes $C,N$, elegidas antes que el grafo, tales que todo grafo finito simple conexo sin $K_{2r+1}$, de grado mínimo **exactamente** $d$ y con $n\ge N$ vértices, satisface

$$
\operatorname{diam}(G)\le \frac{n}{rt}+C.
$$

Un periodo de longitud positiva $s$ tiene anchuras enteras $1\le a_i\le2d$, excesos $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$ y conteos $m_i=\lceil a_i/u_i\rceil\le2r$. Con los índices cíclicos y ambos vecinos contados con multiplicidad se exige

$$
a_i+\sum_{j=i\pm1}\max(0,a_j-(2r-m_i)u_j)\le m_i u_i .
$$

[Large.Counter](src/L/LargeCounter.lean) afirma que existe tal palabra con $\sum a_i<rts$. Es la negación de la cota para grafos por la reducción previa. [eventual_iff](../../../lean/Odd/Eventual.lean) identifica los cuantificadores. [width_iff](../../../lean/Odd/ScalarWord.lean) da un testigo de periodo acotado en caso de fallo. En sentido inverso, [list_iff](../../../lean/Odd/Contacts.lean) y `Word.refute` permiten usar cualquier periodo positivo. El exceso queda determinado por la terna y la parte positiva es la resta truncada en naturales. La desigualdad $(m_i-1)u_i<a_i\le m_i u_i$ determina el mismo techo en enteros. Así se pasa entre las dos formulaciones. Las compilaciones de estas notas empiezan en las palabras.

## CIII · Qué cambia

Un [tramo](src/Q/QuoinArc.lean) tiene una lista interior no vacía de anchuras, desde $x$ hasta $z$, con anchuras exteriores $L,R$. Las ternas incluyen esos extremos exteriores, todos en $[1,2d]$. Se comprueba el contacto en el interior y se permite contribución nula desde fuera. Los conteos en ambos extremos interiores son $\le r$. Su coste es $b=\sum_{\rm interior}(a_i-rt)$.

* [Quoin.criterion](src/Q/QuoinTest.lean) da una equivalencia. La ausencia de déficit equivale a que exista **una sola función** $P:\mathbb Z^2\to\mathbb Z$ con $P(L,x)-P(z,R)\le b$ en todos los tramos que alternan conteos $\le r,>r,\le r,\dots,\le r$. Se incluye una capa. La cuantificación abarca longitudes impares arbitrarias.
* [Quoin.sharp](src/Q/QuoinTest.lean) permite imponer las dos cotas explícitas de la sección 3, con $T=\lceil d/(4r-4)\rceil$ y cualquier entero $j$ con $0\le2j<d$. [Quoin.canonical](src/Q/QuoinBudget.lean) verifica sus hipótesis. [Quoin.universal](src/Q/QuoinClose.lean) da el criterio alternativo $b\ge t-\max(2T,L+R-\min(d-1,x,z))$ para **todos** los tramos.
* [Quoin.separate](src/Q/QuoinAlternate.lean) corta entre conteos bajos adyacentes. [Quoin.deep](src/Q/QuoinClose.lean) transforma cualquier déficit en tramos de $(1,1)$ a $(1,1)$ de coste arbitrariamente negativo. La palabra de partida puede carecer de esos cortes. El cierre por tres capas prueba necesidad y no limita la longitud de lo que hay que comprobar.

Para $t=9$ y $r\ge288$, [Cant.necessary](src/C/CantMain.lean) prueba que todo precio entero válido tiene, para algún $1<L\le 1+5r/72$, $D\ge14$, $D+2L\le8r+2$, la variación

$$
H(L,D)-H(1,D)>r/3000,\qquad
H(L,D)=P(L,L+D)-P(L+D,L).
$$

El resultado en millonésimas usa [Cant.variation](src/C/CantRise.lean). La versión para precios reales y la reescritura del coste por capas alternas se justifican en papel. [CII](notes/102-precio-y-diferencia.md) excluye desde $r=120$ precios que solo usan la diferencia para su regla de intervalos y da $500s\ge1869r-2992$ para cualquier déficit con $t=9,r\ge16$. Además, [Ascent.escape](src/A/AscentMix.lean) fuerza en ese testigo un intervalo de saldo negativo entre cortes pequeños consecutivos, de longitud $h$ con $5824h>\max(12310r+42224,13038r-43784)$. Son restricciones sobre una prueba o sobre un testigo hipotético.

## Regiones verificadas sin consultar el inventario de v30

«Sí» significa que vale la cota de diámetro y «no» que existe un testigo deficitario. Las filas siguientes remiten a teoremas de Lean sobre palabras. No se presupone monotonía en $t$.

| Parámetros | Signo | Fuente |
|---|---|---|
| $r=2$, todo $t$ | Sí | [XXX · Cover.second](src/R/Regions.lean) |
| $1\le t\le6$, todo $r\ge2$ | Sí | [LV · Piers.throughSix](src/P/PiersAll.lean) |
| $t=7$, $r\ge65$ | Sí | [LXXXVI · Mesa.seven](src/M/MesaFinal.lean) |
| $t=9$, $r\ge2000$ | Sí | [C · Rill.nineWords](src/R/RillNine.lean), con aritmética finita uniforme en Lean. [XCIX](src/T/TarnNine.lean) daba $r\ge10000$. |
| $t\ge10$, $r\ge500$ | No | [LIII · Chords.allFromTen](src/A/Assemble500.lean) |
| $t=10$, $r\ge240$ | No | [LXV · ChannelTen.ten](src/C/ChannelTenEnd.lean) |
| $t=10$, $r\in\{10,11,13,14,15,16\}$ | No | [CI · Slate.neighbors](src/S/SlateAll.lean) |
| $t\ge58$, $r\ge3$ | No | [LXXXI · Delta.global58](src/D/DeltaGlobal.lean) |
| $r=3$, $t\ge22$ y los pares $(4,17),(5,15),(6,15)$ | No | [XCV · Loom.starts](src/L/LoomAll.lean) |

### Comparaciones externas

[XLIX](notes/049-ocho-400.md) para $t=8,r\ge400$ y [XLIII](notes/043-nueve-500.md) para $t=9,r\ge500$ dan argumentos positivos que combinan geometría escrita y comparaciones racionales externas. Los [controles de XLIX](checks/controls56.py) y los [de XLIII](checks/controls50.py) reproducen las comparaciones. Queda fuera del núcleo identificar las funciones construidas con todas las hipótesis de partición y transporte.

En particular, [Chords.fiveHundred](src/J/JoinFive.lean) deduce para $r\ge500$ el bicondicional «sí si y solo si $t\le9$» **bajo dos hipótesis**. [priceNinth](src/N/NinthFit.lean) exige `Ninth.limit` y `Ninth.splitAll` para ocho. [priceReach](src/R/ReachFit.lean) exige `Reach.computed` y `Reach.divided` para nueve. [Chords.largeRanks](src/A/Assemble500.lean) excluye explícitamente esos dos multiplicadores de su conclusión sin hipótesis de precio. La prueba de C desde 2000 elimina ese requisito para nueve.

### Límites y rangos pendientes

Incluso incorporando los dos argumentos mixtos, estas regiones dejan por cubrir rangos bajos, en particular por debajo de 65 para siete, 400 para ocho y 500 para nueve, y parte de los umbrales y excepciones con $3\le r<500$ y $10\le t<58$. Estos límites describen las regiones uniformes principales. Hay casos individuales y subfamilias ya tratados dentro de esas cajas. Las obstrucciones de modelos auxiliares no refutan la desigualdad para grafos.

Para $(12,10)$, [Slate.twelve](src/S/SlateCut.lean) pide uno de tres precios que funcione simultáneamente en todos los tramos irreducibles de [CI](notes/101-tres-precios-en-doce.md). El periodo de 122 capas con saldo cero obliga a igualdad en 42 tramos de CIII. Ese ejemplo no demuestra el signo positivo. La clasificación con certificados de v30 y la cuestión de obtener una prueba puramente analítica completa siguen siendo tareas distintas.

## Reproducción

Con Python 3.10 o posterior, Lean 4.37.1 con Std, Linux y aserciones de Python activas, desde este directorio se puede ejecutar

```sh
sha256sum --quiet -c SHA256SUMS
python3 verify.py 103
python3 crosscheck.py | diff -u evidence/crosscheck.txt -
python3 verify.py 11-103 --plan
python3 verify.py 11-103 --jobs 3
```

El primer ensayo de Lean compila CIII en una carpeta temporal vacía. El plan solo comprueba integridad e importaciones. La última orden recompila la serie XI–CIII, comparte dependencias idénticas dentro de esa ejecución y compara las salidas de Lean y Python. Puede requerir bastante tiempo y memoria. El valor por defecto es un proceso. Para obtener CIII en una carpeta autónoma nueva, ejecute `python3 verify.py 103 --export nota-103`. El [informe](AUDIT.md) detalla los controles, las variantes históricas y el alcance de la reproducción.

**Autoría y asistencia.** Ivaj. Se utilizó IA de OpenAI en exploración matemática, diseño de pruebas, redacción, programación, formalización y comprobación. La reproducción y preparación de esta edición se hicieron con Codex. Las referencias a notas anteriores conservan el contexto de cada entrega.
