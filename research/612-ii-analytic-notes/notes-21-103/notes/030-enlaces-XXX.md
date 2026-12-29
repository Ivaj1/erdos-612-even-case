# Erdős 612(ii) · Alcance de las demostraciones uniformes XI–XXX

**Ivaj · Nota XXX.** Investigación y redacción asistidas por IA. Se conservan los paquetes XI–XX y se incorporan XXI–XXIX, una prueba corta del rango dos y una unión de resultados en Lean. Las afirmaciones son independientes del inventario de certificados de la clasificación computacional v30. La demostración analítica completa sigue abierta en este trabajo.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 30`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Enunciado conjunto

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

**Resultado para multiplicadores grandes.** Para cada $t\ge216$ y todo $r\ge2$ se ha demostrado
$$
 \boxed{\neg C(r,t)\quad\Longleftrightarrow\quad r=2.}
$$
El umbral 216 es suficiente. No se afirma su optimalidad. Véase `E612.Cover.tail`.

**Resultado en un dominio mayor.** Definimos
$$
 U(r)=\begin{cases}5&r<16,\\6&16\le r<1000,\\7&r\ge1000.\end{cases}
$$
Sea $\mathcal B(r)$ el conjunto de multiplicadores $j$ de cualquiera de estas familias.

* $r\ge3$ y $j\ge216$.
* $r=3$, $j\ge22$, y se cumple $j\ge74$ o $j\equiv2\pmod5$.
* $r=3$, $j\ge22$ y $H+6P+p+A+2v-15j<0$ con los redondeos de [XXIX](029-veintinueve.md), sección 2, aplicados a $t=j$.
* $r\ge500$ y $j=10$.

Sea $\mathcal D(r)$ el conjunto de los múltiplos positivos de los números de $\mathcal B(r)$. En la región
$$
 r=2\qquad\text{o}\qquad t\le U(r)\qquad\text{o}\qquad t\in\mathcal D(r)
$$
se obtiene
$$
 \boxed{\neg C(r,t)\quad\Longleftrightarrow\quad r=2\ \text{o}\ t\le U(r).}
$$
El teorema es `E612.Cover.classified`. La hipótesis de región es indispensable en el uso del enunciado. $U(r)$ expresa el alcance de las pruebas positivas de esta serie. No es el umbral exacto de la clasificación general.

## 2. Demostración y empalmes

**Rango dos.** Escribamos $b_i=a_i-ru_i$. En cada ventana consecutiva $L,x,y,z,R$ usemos $p,q,w$ para los excesos en $x,y,z$. Cargamos $b_x+b_y+b_z$ si $y>rq$ y $p+w\le q$, y cero en otro caso. Por el reparto cíclico `E612.Discharge.external` hay $M>0$ y reservas no negativas $c_i$ con
$$
 2M(3r-1)\left(rtn-\sum_i a_i\right)+\sum_i c_i
 \le 2M\sum_i\text{carga}_i .
$$
Por tanto, con déficit debe haber una carga estrictamente positiva. En esa ventana
$$
 x=R+q-w>p,\qquad z=L+q-p>w.
$$
Para $r=2$ se sigue $k_x,k_z\ge r$. En general, si $k_x\ge r$ y $p\le q$, el contacto de $x$ da
$$
 x+y-(2r-k_x)q\le k_xp
 \quad\Longrightarrow\quad b_x+b_y\le(k_x-r)(p-q)\le0.
$$
Aplicándolo también por la derecha obtenemos $b_x+b_y+b_z\le-b_y<0$, contradicción. `RankTwo.lean` comprueba la desigualdad y su suma cíclica. `Regions.lean` deduce $\neg C(2,t)$ para todo $t$.

**Prefijo de multiplicadores.** `InitialRange.lean` reúne `throughFive` de XXIII, `Hex.six` de XXVI y `Seven.seven` de XXV. Los tres teoremas parten de los contactos enteros y admiten todo periodo. El límite $2d$ sobre las anchuras no se necesita en esta dirección.

**Construcciones negativas.** Para $r\ge4$ y $t\ge216$ se usa la fórmula de XXVIII de longitud $1+3(2r-1-\max(1,\lfloor(r+1)/8\rfloor))$. Para $r=3$ se emplean los dos centros de XXIX. La fórmula tiene periodo 29 y en $t=22$ da suma $1913<1914$. La rama $r\ge500,\ t=10$ viene de XVII.

**Divisibilidad.** Si $C(r,j)$ y $l$ es entero positivo, se multiplican simultáneamente $a_i,u_i,d$ por $l$. Ni los techos efectivos ni el periodo cambian y $[lh]_+=l[h]_+$. Todas las desigualdades se conservan, incluida la estricta. `Covered.lean` demuestra así $C(r,lj)$. De aquí no se infiere monotonía al sumar una unidad a $j$. Por último `Regions.lean` une ambas direcciones.

## 3. Transporte, excursiones y límite actual en $t=9$

En cortes marcados por $A+B+9<14r$ y $A+B+\max(A,B)<27r-9$, un paso lleva $X=(x,L)$ a $Y=(x-(q-w),L+(q-p))=(R,z)$. Su coste es $m=p+q+w-27$. Llamamos rojo a un paso de coste negativo y $J$ a la suma de costes de la cadena.

* **Excursiones.** En $m\le1$, la diferencia $A-B$ cae al menos ocho. [XXI](021-excursiones.md) da además una ley de frontera para cualquier cadena de marcas con $2x>11(r-1)$ en cada rojo. Con $Q(A,B)=2A+13B-[A+5B-57r/4]_+$ se tiene $37J\ge Q(X_0)-Q(X_f)$. Los términos de frontera se cancelan al concatenar. La versión reflejada cubre el flanco opuesto. Las hipótesis sobre los rojos son esenciales.
* **Cirugía.** Fijando la primera y la última copia de cada tipo, las cadenas de suma $\le27$ con $2q>27$ admiten una sustitución extremal con a lo sumo dos multiplicidades grandes por intervalo. En XXI se prueba la relación entera de desplazamientos y se da el argumento de minimización y reinserción. Para suma 28 hay que respetar la distinción allí hecha entre los contactos completos y su relajación.
* **Mezclas.** `E612.Sweep.joint` exige que una misma cadena viole simultáneamente varios controles si la palabra tiene déficit. Por ejemplo, desde $r=66$, para $N=r-1$ y $T=6N-\min(\lfloor3N/4\rfloor,N-65)+12$ es necesario algún rojo con $x,z<T$ y las restricciones adicionales de XXI. La sola cota por extremos rojos falla en una palabra admisible de 5 007 229 capas, con saldo total físico positivo.
* **Frontera de los precios.** [XXVII](027-punto-medio.md) da una transformación de las sumas hasta 28 y la envolvente exacta de once vértices de los desplazamientos por unidad de coste para sumas desde 29. En `E612.Mid.criterion` se demuestra la implicación desde un precio adecuado hasta la conclusión cíclica. Sigue faltando construir ese precio o sustituir el argumento.
* **Obstrucción.** Para la reserva de XXI, sea $\rho(S,D)$ la diferencia de precios en dos cortes intercambiados, dividida por $2D$, con suma $S$ y diferencia positiva $D$. Con precios normalizados, para cada $r=10000k$, $k\ge1$, la necesidad demostrada en XXVII es
$$
 \rho(59686k-8,32282k-2)<1/10\le \rho(59686k-8,10).
$$
La nota da también un enunciado desde $r=1730000$. Las trayectorias usan sumas hasta 28. Se descartan muchas funciones con cociente creciente. La envolvente de sumas mayores olvida en qué posiciones se alcanzan las pendientes extremas.

**Pregunta pendiente.** Se necesita pagar las mezclas en que los rojos visitan la región interior y ambos flancos vuelven a interactuar. Un candidato debe permitir la caída angular anterior o cambiar la reserva. Conservar la posición de los pasos de $q=10,11$ al acotar sus costes puede evitar las exigencias excesivas de la envolvente independiente de la posición. La prueba sigue faltando para $t=9,\ r\ge16$, también para $t=8$ en general, $t=7$ en $3\le r<1000$, $t=6$ en $3\le r<16$ y los demás pares fuera de la región de la sección 1, entre ellos $(12,10)$. Ninguna de las exclusiones anteriores demuestra la clasificación completa.

## Reproducción del ensamblaje

Desde `notes-21-103` se ejecuta

```sh
python3 verify.py 30
```

Esta comprobación reúne 122 módulos y compara las salidas de [`Covered`](../evidence/Covered.log), [`InitialRange`](../evidence/InitialRange.log), [`RankTwo`](../evidence/RankTwo.log), [`Regions`](../evidence/Regions.log) con los registros. Los cálculos externos y los pasos en papel de las notas usadas conservan ese carácter. El [catálogo](../CATALOG.md) permite repetirlos por separado.
