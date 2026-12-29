# Erdős 612(ii) · Once desde el rango mil

**Ivaj · Nota XLIV.** Asistencia de IA en la investigación y la formalización. Se han usado experimentos de optimización lineal para elegir las pendientes de la construcción. El argumento final es una fórmula entera en $r$, con una prueba por desigualdades afines para todo el intervalo. No se usa el inventario de certificados de la v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 44`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 44 --export nota-44` y entre en `nota-44`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Enunciado

Para todo entero $r\ge1000$, con $t=11$ y $d=33r-11$, existe una palabra de periodo $N>0$ de anchuras enteras $a_i\in[1,2d]$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\quad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i
$$
y
$$
 \boxed{\sum_i a_i<11rN.}
$$
El teorema en Lean es `E612.Lane.SecondArm.eleven`. Por la equivalencia previa de Ivaj citada en las notas XXX y XXXIV (`Scalar.width_iff`, `list_iff` y `Word.refute`) esto da el signo negativo para la cota eventual de diámetro en esos parámetros. El resultado coincide con la clasificación computacional. La demostración es independiente de ella y no requiere monotonía entre multiplicadores.

## 2. Una trayectoria con dos retrocesos

La construcción adapta la reflexión de XVII y el enlace estacionario de XXXII. Para $t=11$ un enlace de tipo $(1,17,17)$ cuesta dos unidades de exceso por terna. En esta nueva trayectoria aparecen, entre dos filas $(15,17,1)$, los tipos $(17,16,1)$ y $(18,16,1)$. Hacen **bajar** la segunda anchura del corte en una y en dos unidades por paso, respectivamente. Aceptar esos costes de una y de dos unidades permite prolongar el uso del lateral de exceso uno. La construcción mejora el rango suficiente de XXXV de 4600 a 1000.

Sean $M=100000$ y $C_0=0$. Para cada fila tomamos $C_i=\lfloor(c_i r+M/2)/M\rfloor$ y $n_i=C_i-C_{i-1}$. Las ternas y las pendientes acumuladas se leen en este orden.

| $i$ | $p$ | $q$ | $w$ | $c_i$ |
|---:|---:|---:|---:|---:|
| 1 | 16 | 18 | 1 | 668 |
| 2 | 16 | 17 | 1 | 28363 |
| 3 | 14 | 18 | 1 | 32482 |
| 4 | 15 | 17 | 1 | 38024 |
| 5 | 17 | 16 | 1 | 44215 |
| 6 | 18 | 16 | 1 | 51104 |
| 7 | 15 | 17 | 1 | 56493 |
| 8 | 13 | 18 | 1 | 57917 |
| 9 | 12 | 18 | 2 | 62820 |
| 10 | 11 | 18 | 2 | 65584 |
| 11 | 10 | 19 | 2 | 66161 |
| 12 | 9 | 19 | 2 | 67049 |
| 13 | 8 | 20 | 2 | 67379 |
| 14 | 10 | 18 | 3 | 70941 |
| 15 | 8 | 19 | 3 | 72922 |
| 16 | 9 | 18 | 4 | 75462 |
| 17 | 7 | 19 | 4 | 78050 |
| 18 | 6 | 20 | 4 | 79441 |
| 19 | 6 | 19 | 5 | 82240 |
| 20 | 5 | 20 | 5 | 82846 |

Ponemos
$$
 D=\sum_i(2q_i-p_i-w_i)n_i,\qquad G=\sum_i(33-p_i-q_i-w_i)n_i.
$$
Aquí los subíndices son filas. Los valores sin redondeo son $D_0=15.93831r$ y $G_0=0.07962r$. Se elige el separador por una sola congruencia
$$
 H=1+\big(11(d+1-2D-3)\bmod16\big),\qquad
 k=\frac{d+1-3H-2D}{16}.
$$
Entonces $1\le H\le16$ y $k$ es entero, pues $3\cdot11\equiv1\pmod{16}$. El separador tiene exceso uno.

Partimos del estado $(x,B)=(D+H,H)$. Cada fila repite $n_i$ veces la operación
$$
 y=d+p-x-B,\quad z=B+q-p,\quad
 \text{escribir }(x,y,z),\quad (x,B)\longleftarrow (x+w-q,z).
$$
Al final las dos coordenadas coinciden, pues la diferencia ha caído en $D$. Se añade la inversión de toda la lista escrita. Las coordenadas son ahora $(H,D+H)$.

Se escribe $H$ y, a partir de $b=D+H$, se repite $k$ veces
$$
 \text{escribir }(d+1-H-b,\ b+16,\ H),\qquad b\longleftarrow b+16.
$$
La longitud es $N=6 C_{20}+1+3k$. Se cierra el ciclo sobre el primer término pues $2(D+H)+16k=d+1-H$.

## 3. Prueba de las desigualdades en todo el rango

En la mitad inicial el corte de entrada de la fila $i$ es
$$
 X_i=H+D-\sum_{j<i}(q_j-w_j)n_j,\qquad
 B_i=H+\sum_{j<i}(q_j-p_j)n_j.
$$
Para un índice entero $0\le l<n_i$, se usa la fórmula
$$
 x=X_i-l(q-w),\qquad B=B_i+l(q-p),\qquad y=d+p-x-B,\qquad z=B+q-p .
$$
Los tres excesos son $p,q,w$. En cada fila se tiene $n_i\ge1$ y
$$
 \begin{gathered}
 1\le x\le\min(2d,rp),\quad 1\le z\le\min(2d,rw),\quad 1\le y\le2d,\\
 q(x+p-1)+py\le2rpq,\qquad q(z+w-1)+wy\le2rwq. \tag{1}
 \end{gathered}
$$
Para reproducir la aritmética sin Lean, todas las desigualdades son afines en $l$. Se ponen los extremos $0,n_i-1$. Tras sustituir las fórmulas queda en cada caso una cota inferior de la forma
$$
 a r+b H+e+\sum_i f_i n_i\ge0.
$$
Con $f_{21}=0$ se usa la cota inferior común
$$
 \left(a+\frac1M\sum_i(f_i-f_{i+1})c_i\right)r
  +\min(b,16b)+e-\frac12\sum_i|f_i-f_{i+1}|.
 \tag{2}
$$
En efecto, se escribe la suma en función de los $C_i$ por diferencias. Cada $C_i-c_i r/M$ tiene módulo a lo sumo $1/2$. Con los datos de la sección 2, el coeficiente de $r$ en (2) es no negativo y el valor para $r=1000$ es no negativo. Las cotas superiores $x,z\le2d$ se deducen también de $p,w\le18$ y $y\le2d$ de $y\le d+p$. Las veinte pruebas `row1` a `row20` demuestran directamente (1) con $l$ arbitrario y las bandas de redondeo, sin iterar sobre los rangos.

Por (1), los recuentos laterales son a lo sumo $r$ y cada uno suma con el recuento central a lo sumo $2r$. Para verlo, se usa $\lceil x/p\rceil\le(x+p-1)/p$, se resta el entero $\lceil x/p\rceil$ a $2r$ y se redondea hacia arriba $y/q$. Lo mismo vale en el otro lado. En los empalmes entre filas se encuentran dos recuentos laterales, y también en el centro con la lista reflejada. No se genera cargo en ninguno de ellos.

Para el tramo exterior se cumplen
$$
 k\ge0,\quad d+1-H-(D+H)\le(2r-H)17,\quad d+17-H\le34r .
$$
La primera y la segunda desigualdad salen de (2), la primera tras multiplicar por 16. La tercera sigue de $r\ge1000$. El enlace de XXXII es aplicable con $P=17$ y $J=d+1-H$. Las parejas de exceso 17 tienen suma $d+17-H\le34r$. El contacto en cada término se paga con la holgura interna del par. Los recuentos situados junto al separador son a lo sumo $2r-H$. También lo son los del primer y último lado de los tramos interiores, que eran a lo sumo $r$. El enlace entero, incluidos los dos empalmes, se verifica con `Seat.bridge` y `Lane.close`.

## 4. Signo y comprobaciones

La primera mitad tiene saldo de excesos $-G$, la segunda el mismo, y el enlace $1-11+2k$. Por tanto
$$
 3\left(\sum_i a_i-11rN\right)=-10+2k-2G\le-3 .
$$
Para la última desigualdad se elimina $k$ con la congruencia anterior y se aplica (2) a
$$
 4\cdot 33+4D+32G-66r+6H\ge0 .
$$
El signo y las condiciones del enlace se verifican en `SecondArm.checks`.

Para $r=1000$ se obtienen $D=15923$, $G=77$, $H=8$ y $k=70$. La longitud es 5179 y el saldo en anchuras es $-8$. El control independiente `controls51.py` reconstruye todas las anchuras, excesos y contactos en seis rangos. En dos rangos mucho mayores evalúa los extremos afines y el saldo sin materializar las palabras.

En una extracción limpia, con Lean 4.37.1 y Python 3 en la ruta, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce51.sh
```

Se incluyen dieciocho dependencias, siete módulos nuevos y 23 consultas de axiomas. Todas declaran solo `propext`, `Classical.choice` y `Quot.sound`. `LaneRun` y `LaneJoin` permiten la misma técnica para otros parámetros. La elección de direcciones y de pendientes es específica de once. El umbral 1000 es suficiente y no se asegura su optimalidad. Por dilatación, con XXXII, también se obtiene el signo negativo en todos los múltiplos de once en estos rangos. Para nueve, XLIII da un argumento con aritmética racional auxiliar desde el rango 500. La clasificación puramente analítica completa sigue pendiente.
