# Erdős 612(ii) · Extremos prescritos en un solo arco

**Ivaj · Nota XXXIII.** Trabajo asistido por IA. Se parte de la equivalencia escalar de Ivaj citada en XXXII, de la monotonía de los contactos al aumentar las anchuras (`Boxes.greater`) y de la construcción de los enlaces (`Seat.bridge`). El argumento nuevo se formaliza desde los contactos, sin invocar la clasificación computacional.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 33`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 33 --export nota-33` y entre en `nota-33`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Sean $r\ge2$, $t\ge1$, $d=t(3r-1)$. Un estado se escribe $(a,u,k)$, con anchura entera $1\le a\le2d$, exceso entero $u\ge1$ y recuento $k=\lceil a/u\rceil\le2r$. En un tramo, cada posición interior ha de satisfacer
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Los dos estados exteriores dan los datos necesarios para estas comprobaciones. No se comprueban a su vez hasta el empalme. El contraejemplo escalar es un ciclo no vacío que satisface estas condiciones y tiene $\sum(a_i-rt)<0$.

Se fijan $P\ge2$, $1\le H\le r$, $J=d+1-H$, con $J+P-1\le2rP$. Sean $x\ge1$ y $k\ge0$ enteros que cumplen
$$
 2x+(P-1)k=J,\qquad J-x\le(2r-H)P.
$$
Consideramos todos los tramos no vacíos con estados exteriores iguales a $(H,1,H)$ y **ambos extremos interiores** iguales a $(x,x+d+H,1)$. Escribimos $g=\sum_{\rm interior}(a_i-rt)$.

**Teorema.** Son equivalentes las tres condiciones siguientes.

1. Existe un contraejemplo escalar de periodo arbitrario.
2. Hay un tramo con estos extremos fijos y $g<rt-H-(P-t)k$.
3. Los valores de $g$ de estos tramos no están acotados inferiormente.

No se exige que la palabra inicial tenga separadores ni enlaces, ni que se pueda partir directamente en los arcos de XXXII. Es posible cambiar su longitud.

Para $t=9$, $r\ge16$ se toman $P=14$, $H=1$, $J=27r-9$, $k=J\bmod2$, $x=(J-13k)/2$. La cota necesaria y suficiente para que no haya contraejemplo es
$$
 \boxed{g\ge9r-1-5k\quad\text{en todo tramo indicado}.}
$$
Para $t=10$, $r\ge10$, se toman $P=15$, $H=5$, $J=30r-14$, $k=0$ y $x=15r-7$. La cota es $g\ge10r-5$. En particular, en $(12,10)$ basta y es necesario que $g\ge115$ para extremos de anchura 173 con exceso 528. Esta reformulación por sí sola no establece la cota.

## 2. De un ciclo a pérdidas arbitrarias en el mismo corte

Por XXXII se puede tomar un ciclo con saldo $-1$. Se repite $N$ veces, con $N$ tan grande como se desee y longitud total al menos cuatro. Se sustituyen sus cuatro primeras letras por anchuras $2d$. El aumento de coste es a lo sumo $8d$ y todos los contactos, con los excesos y recuentos recalculados, continúan siendo válidos. Este uso de la monotonía se hace antes de cortar el ciclo.

Las dos posiciones interiores de las cuatro tienen el mismo estado $B=(2d,5d,1)$. Se corta entre ellas y se recorre una vuelta completa empezando en la segunda. Con la convención de `Large.Segment` el tramo comienza en el par exterior-interior $(B,B)$ y termina en el par interior-exterior $(B,B)$. Su saldo en excesos $u=\sum(u_i-t)$ es el triple del saldo en anchuras. Por tanto $3\mid u$ y $u$ puede ser arbitrariamente negativo.

Se anteponen las tres posiciones
$$
 D=(x,x+d+H,1),\qquad T=(2d,x+3d,1),\qquad B,
$$
con $(H,1,H)$ a la izquierda y $B$ a la derecha. Las ecuaciones son inmediatas. Entre los estados de recuento uno no se genera cargo, y $H\le r$ impide el cargo del separador hacia $D$. El coste en excesos es $2x+9d+H-3t$. Se pospone el tramo inverso al otro extremo. Los dos pares de estados del empalme coinciden, así que todos los contactos interiores quedan comprobados.

Para cualquier tramo de los extremos prescritos, sumar las ecuaciones de exceso da
$$
 \sum_{\rm interior}(u_i-t)=3g-2x+2H.
$$
Esto también vale en longitudes no divisibles por tres. Después del empalme,
$$
 g=u/3+2x+6d-2t .
$$
Se obtiene (3) a partir de (1), y (3) implica (2).

## 3. Vuelta al ciclo

Se añade el enlace de XXXII con $k$ pasos. Comienza en un separador y, a partir de $b=x$, añade las anchuras $J-b,b+P-1,H$ con excesos $P,P,1$, actualizando $b$ a $b+P-1$. La última anchura lateral es $J-x$ si hay pasos y la identidad $2x=J$ cierra directamente el separador único si $k=0$. La pareja tiene suma $J+P-1\le2rP$ y ambos términos son a lo sumo $(2r-H)P$. Los extremos $D$ tienen recuento uno. Esto verifica los contactos incluidos los separadores. El enlace aporta en anchuras
$$
 H-rt + k(P-t).
$$
Con (2) se obtiene el déficit estricto. En particular no se necesitan enlaces entre arcos con residuos distintos si se admite longitud interior sin cota.

## 4. Auditoría y alcance

`Anchor.prepare` y `extract` verifican la repetición y el corte, `padding` y `anyLoss` el añadido de los dos tramos. `physical` identifica $g$ en la realización de un arco. `anchorIff` verifica la equivalencia de (1) y (2), y `nines`, `tens`, `twelve` las especializaciones.

Se conservan dieciocho dependencias de XXXII y se añaden cuatro módulos. Las quince consultas de axiomas de `Audit38.lean` dan únicamente `propext`, `Classical.choice` y `Quot.sound`. En una extracción limpia, con Lean 4.37.1 y Python 3 en la ruta, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce38.sh
```

Como control independiente, `controls38.py` transforma las cinco palabras deficitarias de XXXII en las longitudes $395927,476307,1035157,795230,889686$ para los rangos $10,11,13,14,15$. Comprueba todos los tipos de ventanas con tres y cuatro vueltas y usa la periodicidad del resto. El déficit final es uno en los cinco casos. Los ejemplos no se emplean para demostrar el teorema general.

Se ha eliminado la condición de que exista un separador en el ciclo de partida. El precio de fijar los extremos es permitir interiores arbitrariamente largos, incluso con otros separadores. Falta la cota universal del saldo interior. La equivalencia anterior no es una solución analítica de la clasificación.
