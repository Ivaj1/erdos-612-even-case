# Erdős 612(ii) · Centros consecutivos y el lado negativo del rango tres

**Ivaj · Nota XCV.** Asistencia de IA en investigación, búsqueda de ejemplos, programación, verificación y exposición.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 95`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 95 --export nota-95` y entre en `nota-95`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

Para $r=3$ y **todo** $t\ge22$ existe una palabra cíclica deficitaria que satisface los contactos exactos. El teorema es `E612.Reed.negative`. La prueba combina la fórmula de XCIV y ejemplos explícitos. Se completan las dos exclusiones de aquella nota. Obtenemos además ejemplos en $(r,t)=(4,17),(5,15),(6,15)$, los tres primeros valores negativos de sus respectivos rangos según la clasificación previa. La verificación de los cinco ejemplos se hace directamente, sin invocar v30 ni una hipótesis de monotonía.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $d=t(3r-1)$, $N$ el periodo y $a_i$ sus anchuras. Se pide
$$
 1\le a_i\le 2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 m_i=\lceil a_i/u_i\rceil\le 2r,
$$
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i.
$$
Basta que $S=\sum (u_i-t)=3(\sum a_i-rtN)$ sea negativo.

## 1. Un coste que no depende de la pareja interior

Marcamos ciertas capas y cortamos después de cada una. En un corte usamos $H$ para la anchura recién leída y $X$ para la siguiente. Al pasar al siguiente corte $(J,Z)$ se leen las capas desde $X$ hasta $J$, ambas inclusive. Cada letra trae además su exceso y su recuento. Escribimos $g=u_J$. Si $m$ denota el número de capas leídas, definimos
$$
 G=\sum_{\text{leídas}}a_i-mrt+Z-X.
$$
Al concatenar, los últimos dos términos de frontera se cancelan. Por la ecuación de las ternas,
$$
 \sum_{\text{leídas}}(u_i-t)=3G+H+2X-J-2Z.
$$
En términos de `Large.Segment` esta última igualdad define `Loom.Path`. Los lemas `cat` y `close` dan composición y cierre aun cuando se mezclen longitudes.

* Si se lee $J=X$, se tiene $G=(2r-1)t-H-J+g$.
* Si se leen $X,Y,J$, entonces $Y+J+Z=d+g$ da **$G=g-t$**. A este tramo lo llamamos enlace.
* Si se leen $X,d-S,Y,J$, entonces $G=(2r-2)t-S+g$. Lo llamamos centro.

Para escribir listas sin repetir las marcas, en el programa se guarda la capa de partida $H$ y se omite la final $J$. En esa convención hay que sumar $J+Z-H-X$ al saldo de anchuras del bloque. El programa comprueba las dos convenciones. En particular una vuelta con $m$ centros y $k$ enlaces, sin pasos unitarios, tiene saldo
$$
 (m(2r-2)-k)t+\sum_{\text{marcas}}g-\sum_{\text{centros}}S.
$$
Una ventaja de esta expresión es que no exige alternar dos clases predeterminadas de centros. Entre centros se puede dejar variar el número de enlaces y la altura de cada marca.

## 2. Un intervalo exacto en un modelo suficiente

Vamos de $(H,X)$ a $(J,Z)$ por un enlace. Sean $P,Q$ los excesos de $X,Y$ y $g$ el de $J$. De las tres ecuaciones se obtiene
$$
 Q=X+g-Z,\qquad P=Q+H-J,\qquad Y=d+Q-J-X.
$$
Fijamos cotas $k,j\ge1$ de los recuentos en $X,Y$, con $k+j\le2r+1$. Exigimos $m_H+k\le2r$, $j+m_J\le2r$ y comprobamos el contacto de $J$ con sus dos vecinos. El interior se controla por
$$
 X\le kP,\qquad Y\le jQ.
$$
Cuando $k+j=2r+1$ se añade
$$
 d-J\le(2r-1)Q+(k-1)(H-J)+\min(0,H-J).
$$
En efecto, si la suma real de recuentos excede $2r$, ambos alcanzan sus cotas. Se necesita $X+Y\le\min(kP+(2r-k)Q,(k-1)P+jQ)$, que es la desigualdad escrita. Esto es `Loom.span`.

Para $P,Q,Y,Z\ge1$, el sistema interior es `Loom.Fits`. A $H,J,g,k,j$ fijos, **se conserva si crece $X$ o decrece $Z$**, siempre que $Z$ continúe siendo positivo. Disminuir $Z$ en $b$ aumenta $P,Q,Y$ en $b$ y deja $X$ fijo. Aumentar $X$ en $b$ aumenta $P,Q$ en $b$ y deja $Y$ fijo. Esto prueba las dos afirmaciones, incluidas las restricciones de la pareja. Se formalizan en `smaller`, `larger` y `useFit`. Así, fijado $X$, basta determinar la mayor salida para el sistema interior. La afirmación no elimina los límites de tamaño ni los contactos que involucran a las capas fuera del bloque.

Para un centro $X,U=d-S,Y,J$ se usan excesos $p=X+H-S,\ q=X+Y-S,\ w=Y+J-S$. Sean $K,I$ cotas de los recuentos de los laterales y del centro con $K+I\le2r+1$. Además de las cotas individuales y los contactos exteriores limpios se pide
$$
 X+U\le Kp+(2r-K)q,\qquad Y+U\le Kw+(2r-K)q,
$$
$$
 U+[X-(2r-I)p]_++[Y-(2r-I)w]_+\le Iq .
$$
Si el recuento de una capa es menor que su cota, sus dos contactos son limpios. Si la alcanza, se usa la desigualdad correspondiente. La última fórmula paga ambos lados a la vez. Es `Loom.cap`. Estas reglas se usaron para encontrar los ejemplos. La prueba final de cada palabra recuenta directamente sus contactos reales. No se presupone que todo ciclo admita esta forma.

## 3. Las cinco palabras

| $r$ | $t$ | Capas | Centros | Enlaces | Saldo de anchuras |
|---|---|---|---|---|---|
| 3 | 23 | 129 | 9 | 31 | $-1$ |
| 3 | 25 | 129 | 9 | 31 | $-2$ |
| 4 | 17 | 165 | 9 | 43 | $-1$ |
| 5 | 15 | 25 | 1 | 7 | $-1$ |
| 6 | 15 | 155 | 5 | 45 | $-2$ |

En los dos primeros ejemplos se intercalan tres o cuatro enlaces entre centros. Las siguientes son las anchuras, agrupadas por bloques con la convención del programa. Los saltos de línea son tipográficos.

### $r=3$ y $t=23$

```text
(1 55 156)  (12 22 161 42)  (2 141 78)  (1 106 114)  (1 70 148)
(4 34 163 28)  (8 152 62)  (1 122 98)  (1 86 134)  (1 50 158 16)
(18 159 47)  (2 136 83)  (1 101 117)  (4 65 148)  (8 32 160 32)
(8 148 65)  (4 117 101)  (1 83 136)  (2 47 159 18)  (16 158 50)
(1 134 86)  (1 98 122)  (1 62 152)  (8 28 163 34)  (4 148 69)
(2 114 105)  (1 79 139)  (4 43 159 22)  (14 155 54)  (2 129 90)
(1 94 126)  (1 58 154)  (12 24 160 40)  (4 142 74)  (4 108 108)
(4 74 142)  (4 40 160 24)  (12 154 57)  (2 126 93)  (1 91 129)
```

### $r=3$ y $t=25$

```text
(12 26 176 42)  (3 157 80)  (2 119 119)  (2 80 157)  (3 42 176 26)
(12 168 62)  (1 138 101)  (1 99 140)  (1 60 169)  (14 24 174 46)
(3 153 84)  (2 115 123)  (2 76 160)  (4 38 178 29)  (8 167 67)
(1 133 106)  (1 94 145)  (1 55 172)  (16 20 174 50)  (1 150 89)
(1 111 128)  (1 72 163)  (6 34 177 34)  (6 163 72)  (1 128 111)
(1 89 150)  (1 50 174 20)  (16 172 55)  (1 145 94)  (1 106 133)
(1 67 166)  (9 30 176 38)  (5 160 75)  (3 123 115)  (1 85 153)
(3 46 174 24)  (14 169 60)  (1 140 99)  (1 101 138)  (1 62 168)
```

### $r=4$ y $t=17$

```text
(3 81 131)  (1 56 149)  (12 30 155 33)  (10 149 57)  (2 129 83)
(1 104 108)  (2 78 133)  (3 52 150)  (15 27 154 37)  (9 144 63)
(1 124 89)  (1 98 114)  (2 72 137)  (6 46 151 20)  (23 152 43)
(7 140 68)  (2 118 94)  (1 93 119)  (3 66 140)  (9 41 151 25)
(20 149 48)  (6 135 73)  (4 111 100)  (1 87 125)  (2 61 145)
(10 36 153 29)  (15 148 54)  (3 131 80)  (2 106 106)  (2 80 131)
(3 54 148)  (15 29 153 36)  (10 145 61)  (2 125 87)  (1 100 111)
(4 73 135)  (6 48 149)  (20 25 151 41)  (9 140 66)  (3 119 92)
(2 94 117)  (3 68 139)  (9 42 150 25)  (21 148 48)  (7 135 72)
(4 112 99)  (1 88 125)  (1 62 145)  (9 36 154 28)  (15 149 53)
(3 132 79)  (2 107 104)
```

### $r=5$ y $t=15$

```text
(11 29 180 27)  (12 175 48)  (3 160 70)  (3 138 92)  (3 116 114)
(3 94 136)  (3 72 158)  (3 50 174)
```

### $r=6$ y $t=15$

```text
(2 62 214)  (2 40 223 20)  (17 224 39)  (5 213 61)  (2 193 83)
(2 171 105)  (2 149 127)  (2 127 149)  (2 105 171)  (2 83 193)
(2 61 213)  (5 39 224)  (17 20 223 40)  (2 214 62)  (2 192 84)
(2 170 106)  (2 148 128)  (2 126 150)  (2 104 172)  (2 82 194)
(2 60 213)  (6 38 224)  (18 19 223 41)  (2 213 63)  (2 191 85)
(2 169 107)  (2 147 129)  (2 125 151)  (2 103 173)  (2 81 195)
(2 59 214)  (6 37 225 18)  (18 225 37)  (6 214 59)  (2 195 81)
(2 173 103)  (2 151 125)  (2 129 147)  (2 107 169)  (2 85 191)
(2 63 213)  (2 41 223 19)  (18 224 38)  (6 213 60)  (2 194 82)
(2 172 104)  (2 150 126)  (2 128 148)  (2 106 170)  (2 84 192)
```

Por ejemplo, en el periodo 25 se lee $S=210-180=30$ y la suma de los ocho excesos de marcas es $4+4+6=14$. La fórmula de la sección 1 da $15+14-30=-1$. El control de contactos usa las anchuras, incluidos ambos extremos del periodo.

Los cinco ejemplos se hallaron explorando combinaciones de los bloques, con recuentos acotados, sin buscar entre los certificados publicados. Las anchuras y su partición son los datos de reproducción. La optimización exploratoria no interviene en la prueba. Para $r=3$, XCIV ya daba la familia con $t\ge32$ y cuatro valores menores por fórmula, además de palabras para $24,26,28,31$. Con las dos nuevas palabras se obtiene la afirmación desde 22.

## 4. Control y alcance

En una carpeta limpia con Lean 4.37.1 y Python 3 se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce102.sh
```

El paquete recompila los 32 módulos desde fuentes, incluidos diez nuevos. En la auditoría limpia, 22 de las 23 consultas de axiomas usan `propext`, `Classical.choice` y `Quot.sound`, y una no usa axiomas. `Loom.starts` reúne los resultados. `controls102.py` verifica independientemente cada anchura, cada arista y el balance por bloques.

La prueba del lado positivo de $r=3$ para los multiplicadores de 7 a 21 queda fuera del resultado. Para $r=4,5,6$ los tres ejemplos nuevos son individuales. No dan por sí solos extensiones en $t$. El transporte positivo del multiplicador nueve y la excepción $r=12,t=10$ siguen abiertos por una vía puramente analítica.
