# Erdős 612(ii) · Una familia de periodo 29 para el rango tres

**Ivaj · Nota XCIV.** Asistencia de IA en investigación, experimentación, programación, verificación y redacción.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 94`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 94 --export nota-94` y entre en `nota-94`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

Para $r=3$ el lado negativo se obtiene aquí para todo $t\ge26$ y también para $t=22,24$. Una fórmula uniforme cubre $t\ge32$ y cuatro parámetros inferiores. Se dan cuatro palabras individuales de 29 capas para completar lo enunciado. Quedan fuera de esta prueba $23$ y $25$, así como la prueba positiva hasta $21$ salvo lo cubierto por otras notas. Se distingue la familia infinita de los ejemplos directos.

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

## 1. Los dos centros y el enlace

Fijamos $r=3$, $d=8t=5P+\ell$, $0\le \ell<5$. Consideramos $t\ge32$ o $t\in\{22,27,29,30\}$. Tomamos $n=2$ hasta $30$, $n=3$ desde $32$ hasta $36$ y $n=4$ a partir de $37$. Sea $b=\max(1,\ell)$. Definimos las alturas $H$, sus excesos $h$ y los tres parámetros $P_i$ con índices desde cero,
$$
 H=(1,b,b,\min(3,b)),\qquad h=(1,\lceil b/2\rceil,\lceil b/3\rceil,\lceil H_3/2\rceil),
 \qquad (P_i)=(P,P,P+[\ell=4]).
$$
Cuando $\ell=4$ y $t<43$, sustituimos los tres vectores por
$$
 H=(2,1,1,2),\qquad h=(2,1,1,1),\qquad (P_i)=(P+1,P+1,P).
$$

Con $T=\sum h_i$ ponemos
$$
 B=2t+n,\quad u=\lceil B/2\rceil,\qquad A=d+T-H_3-\sum P_i-B,
$$
$$
 p=\max(\lceil A/2\rceil,\lceil(d+3H_0-4A)/5\rceil),\quad
 v=\max(\lceil(d-H_3-B+u)/4\rceil,\lceil(2B+u-H_3)/3\rceil).
$$
Sean $z=H_3+v-u$, $w=v+z-B$ y $q=p+A-H_0$. Para $V_0=A$ y $i=0,1,2$ escribimos
$$
 W_i=d+h_i-H_i-V_i,\qquad V_{i+1}=V_i+P_i-h_i.
$$
Así $V_3=d+h_3-H_3-B$. Se usan las piezas
$$
 C=(A,d+p-H_0-A,A),\quad D=(B,d+u-H_3-B,z),\quad
 L=(H_0,W_0,V_1,H_1,W_1,V_2,H_2,W_2,V_3,H_3).
$$
La palabra es $C,L,D,D^{\rm rev},L^{\rm rev}$, leída cíclicamente. Las anchuras de $C$ tienen excesos $(p,q,p)$, las de $D$ tienen $(u,v,w)$ y las de cada pareja $(W_i,V_{i+1})$ tienen $(P_i,Q_i)$ con $Q_i=P_i+H_{i+1}-H_i$. Sumando anchuras y usando $\sum L=4d+T-A-B$ resulta
$$
 \sum a_i-87t=t-A-2B+p+2v-H_0+2T.
$$

## 2. Por qué varían las alturas

En el enlace se usan cotas de recuento $(1,2,3,2)$ en las alturas y $(j,7-j)$ en cada pareja, donde $j=5-i$. Los contactos de las alturas quedan limpios porque los dos recuentos en cada arista suman a lo sumo seis. Para una pareja de anchuras $W,V'$ con excesos $P_i,Q_i$, si la suma de recuentos pasa de seis, ambos recuentos son exactamente sus cotas. En ese caso basta
$$
 W+V'\le \min(jP_i+(6-j)Q_i,(j-1)P_i+(7-j)Q_i).
$$
Puesto que $W+V'=d-H_i+P_i$, esta condición se reduce a
$$
 d-5P_i\le H_i+(6-j)(H_{i+1}-H_i)+\min(0,H_{i+1}-H_i).
$$
Esta es la razón para variar las alturas con el resto. Con $\ell=2,3$ la primera subida absorbe el resto y el tramo plano lo mantiene. Con $\ell=4$ y $t\ge43$ el descenso final requiere aumentar solo el último parámetro. Para el ajuste corto se sube el pago de las dos primeras parejas.

En $D$ las cotas de recuento son $(2,4,2)$. Las dos condiciones sobre $v$ garantizan la segunda y la tercera, pues $z\le 2w$ equivale a $3v\ge 2B+u-H_3$. En el otro centro, sea $Y=d+p-H_0-A$. Las cotas son $(2,5,2)$. Si se paga el contacto entre $A$ e $Y$, la capa central debe pagar por los dos lados. Las desigualdades suficientes son
$$
 A+Y\le 2p+4q,\qquad Y+2(A-p)\le5q.
$$
Se deducen de $d+3H_0\le5p+4A$ y $p\ge H_0$. Las cotas individuales se comprueban además en todos los casos.

## 3. Verificación uniforme

La aritmética que queda al sustituir las fórmulas es lineal entera. Para reproducir la prueba basta separar $\ell\le1,\ell=2,\ell=3$ y las dos fórmulas de $\ell=4$. En cada rama, con $5P+\ell=8t$ y el intervalo de $n$, se imponen los siguientes objetivos.

1. Cada par (anchura, exceso) $(x,s)$ de las tres piezas satisface $1\le x\le16t$, $1\le s$ y $x\le is$ con la cota $i$ indicada.
2. Para cada pareja se cumplen ambas cotas de suma. En el primer centro se tienen las dos cotas en $p$ del párrafo anterior.
3. El saldo $t-A-2B+p+2v-H_0+2T$ es como máximo $-1$.

Los cinco lemas `plain`, `two`, `three`, `four` y `low` de los módulos `Reed` demuestran estas desigualdades por aritmética entera con divisiones por constantes, sin una cota superior para $t$. El ahorro tiene una interpretación directa. Al pasar de $t$ a $t+20$ dentro de una misma rama con $n$ fijo y los mismos ajustes, $A$ aumenta en 24 y $B$ en 40. Los dos términos del máximo de $p$ aumentan a lo sumo en 13 y los de $v$ a lo sumo en 35. El saldo disminuye al menos en una unidad. La prueba formal no necesita una tabla de valores iniciales.

`Reed.pairSpan` y `Delta.shared` justifican el reparto, `Reed.cycle` ensambla las 29 capas y `Reed.family` concluye para $t\ge32$. `Reed.additional` aplica la fórmula a $22,27,29,30$.

## 4. Cuatro testigos pequeños

Estos son los ejemplos adicionales, con el valor de $t$ al principio de cada línea.

```text
24  32 176 28 2 164 64 2 127 101 2 90 138 2 53 164 16 20 166 48 2 143 85 2 106 122 2 69 160 1
26  112 2 95 153 1 55 180 18 19 181 53 1 155 93 2 114 132 4 74 167 9 37 181 35 10 168 72 4 134
28  2 163 104 1 120 147 2 76 184 10 35 197 41 7 180 82 3 141 125 2 98 168 3 55 195 22 20 192 60
31  44 220 38 12 204 83 3 164 130 3 116 179 2 68 212 21 26 214 62 3 185 109 3 137 157 3 90 200 8
```

En cada caso el saldo de anchuras es $-1$. Se recalculan excesos, recuentos, los dos términos de contacto y el cierre desde las anchuras. `Reed.direct` prueba la validez del procedimiento y los cuatro ejemplos se reducen por el núcleo de Lean. Para $31$ se conserva además un testigo independiente de periodo 87 en `ReedAt31.lean`. El teorema `E612.Reed.combined` concluye para $t\ge22$ bajo las dos exclusiones $t\ne23,25$.

## 5. Reproducción

Con Lean 4.37.1 y Python 3, desde la carpeta extraída,

```sh
sha256sum -c SHA256SUMS
sh reproduce101.sh
```

Se recompilaron en limpio 22 módulos, 16 nuevos. De las 25 consultas de axiomas, 23 usan `propext`, `Classical.choice` y `Quot.sound`, una solo `propext` y una ninguno. El control de Python comprueba ejemplos y una selección de parámetros de la fórmula, incluida una entrada grande. La prueba de la familia infinita y de la concatenación está en Lean. No se recompiló la reducción previa de grafos a palabras ni se consultó el inventario de v30.
