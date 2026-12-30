# Erdős 612(ii) · Transporte en una alternancia cerrada

**Ivaj · Nota CXIV.** Con asistencia de IA en investigación, exploración, programación, formalización y exposición. Se parte de la nota CXII y de la lectura de contactos de las notas previas. No se usa la clasificación computacional para las pruebas.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [CXII](112-radio-de-transporte.md) · [CIII](../../notes-21-103/notes/103-criterio-alternante.md)

## Resultado

En el multiplicador nueve, incluso una vuelta que alterna estrictamente conteos menores y mayores que $r$ puede necesitar un radio de transporte de orden $r$. En particular, no hay en ella dos bajas consecutivas por las que empezar un corte del tipo de CIII. La palabra de CXII tenía capas de conteo uno en el exterior. Aquí se cierra con seis capas que mantienen la alternancia y se cambia el interior para aumentar la pérdida. También se obtiene una restricción sobre **cualquier corrección por diferencias**, aun cuando pueda depender de toda la palabra.

En el modelo de palabras de CXII escribimos $v_i=a_i-r u_i$, $B_i=[v_i]_+$, $D_i=[-v_i]_+$. Para toda sucesión $P$ se permite el saldo corregido
$$
 \widehat v_i=v_i+P_{i+1}-P_i .
$$
Sea $b$ una cota de la oscilación, es decir, $P_i-P_j\le b$ para todos $i,j$. Consideramos el transporte que paga la demanda $[\widehat v_i]_+$ usando la reserva $[-\widehat v_j]_+$ de las posiciones a distancia a lo sumo $\ell$ sin reutilizarla. En particular debe cumplirse para cada intervalo $I$ de la prolongación periódica
$$
 \sum_{i\in I}[\widehat v_i]_+\le\sum_{j\in I+[-\ell,\ell]}[-\widehat v_j]_+ . \tag{1}
$$

**Teorema.** Para $m\ge1$, $r\ge407m+23$, hay una palabra admisible de periodo $6m+6$ estrictamente alternante. Para $k\ge0$ con $5k\le m$ y $\ell\le6k$, la condición (1) en un solo intervalo de $6(m-2k)$ posiciones exige
$$
 \boxed{ (6k+1)b\ \ge\ (m-5k)(2r+24)+88k. }                         \tag{2}
$$
La palabra es la misma para todos los $k,\ell,P$. En Lean el enunciado `Sprig.barrier` fija $k$ antes de exhibir la palabra. La fórmula explícita de la sección 1 muestra la independencia. El [teorema adicional `NoteCXIV.oneWord`](../checks/AuditWindows.lean) fija la palabra antes de cuantificar $k$ y el precio. Lean prueba (2) para precios enteros. La demostración de la sección 2 se aplica también a precios reales.

Consecuencias inmediatas.

* Tomando $m=5k$ con $k\ge1$, desde $r=2035k+23$ hace falta radio **mayor que $6k$** sin corregir. El periodo es $30k+6$. Es `Sprig.distance`. Se mejora el umbral $3584k$ del ejemplo de CXII, con alternancia en toda la vuelta.
* En las $6m$ capas interiores se acumula saldo $m(2r+24)$, como prueba `Sprig.load`. Con $m=\lfloor(r-23)/407\rfloor$ es de orden $r^2$. Para radio fijo, (2) impone también oscilación de orden al menos $r^2$ en las unidades de $v$. Basta elegir $k=\lceil\ell/6\rceil$. En unidades de déficit de anchura, al dividir por $3r-1$, la cota es de orden al menos $r$. Queda abierta la posibilidad de usar un precio de ese tamaño.
* El superávit de anchura en la vuelta completa es $24m+34$. En el interior de $6m$ capas vale $24m$, mientras que al mover ese mismo intervalo una posición hacia la derecha se obtiene **déficit $13m$**. Estas tres cuentas se prueban en `Sprig.endpoints`. La palabra completa satisface la cota buscada.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Construcción sin cortes entre bajas

Ponemos $d=27r-9$. Sea
$$
 X_j=2r+37(m-j)+16,\qquad Z_j=2r+37j+16,\qquad Y=23r-37m-23 .
$$
Se escribe primero $(Y-1,2r+1)$, después las $m$ filas, en el orden $0\le j<m$,
$$
 \big(X_j,\ Y,\ Z_j,\ X_j-15,\ Y-1,\ Z_j+22\big),                       \tag{3}
$$
y por último
$$
 (2r+16,\ 23r+24,\ 2r-31,\ 2r+37m+48).
$$
Todas las anchuras están entre uno y $2d$. Al calcular $u_i=a_{i-1}+a_i+a_{i+1}-d$ se obtiene
$$
 (34,2),\qquad (3,18,3,2,24,2)^m,\qquad (37m+50,18,37m+50,2).
$$
En particular la última anchura de la fila $j$ es $Z_{j+1}-15$. La anchura que sigue a la última fila es $X_m$. Estas dos orientaciones son necesarias para los empalmes.

Los conteos $c_i=\lceil a_i/u_i\rceil$ están entre uno y $2r$. Empiezan con $c_1<r$ y $c_2>r$, numerando desde uno, y los signos se repiten cada dos posiciones. Para ver la alternancia interior, $X_j,Z_j\le 2r+37m+16\le3(r-1)$, $18r<Y$, $Y-1\le23r\le24(r-1)$ y $X_j-15,Z_j+22>2r$. El último y el primer conteo son de signos opuestos respecto de $r$.

Todas las parejas cumplen $c_i+c_{i+1}\le2r$. En las filas, la comparación más ajustada corresponde al exceso 24 con un vecino de exceso dos. Se tiene
$$
 \left\lceil\frac{2r+37m+1}{2}\right\rceil+
 \left\lceil\frac{23r-37m-24}{24}\right\rceil
 \le\frac{2r+37m+2}{2}+\frac{23r-37m-1}{24}\le2r .
$$
La última desigualdad es exactamente $407m+23\le r$. Contra el exceso 18 se puede usar
$$
 (2r+37m+18)/3+(23r-37m-6)/18\le2r .
$$
Las parejas restantes interiores, de excesos dos y tres, cumplen la comparación al sustituir la misma cota $37m\le(r-23)/11$. En las posiciones exteriores de exceso $37m+50$ se acota el conteo por el techo con denominador 50. El extremo de exceso 34 tiene conteo a lo sumo $(23r-37m+9)/34$ y sus vecinos tienen conteo a lo sumo $(2r+37m+49)/2$. Estas comparaciones y los dos empalmes se comprueban en `Sprig.rowScan`, `live` y `circle`. Así, cada sumando de contacto $[a_j-(2r-c_i)u_j]_+$ es cero y la desigualdad conjunta se cumple. `Sprig.whole` y `alternate` prueban la alternancia, incluida la prolongación periódica.

Cada fila tiene suma de anchuras $54r+24$ y suma de excesos 52. Se deduce
$$
 \sum_{\rm fila} B=5r+16,\qquad \sum_{\rm fila}D=3r-8,\qquad
 \sum_{\rm fila}v=2r+24 .
$$
Las seis capas exteriores suman $54r+34$. Al mover una posición el intervalo de filas sale $X_0$ y entra $X_m$, con variación $-37m$. Esto explica el cambio de signo del coste de anchura. Los saldos $v$ y los costes de anchura son proporcionales con signo opuesto en un periodo completo. En intervalos abiertos hay además un término de borde.

## 2. Efecto exacto de la corrección sobre un corte

Quitamos $k$ filas de cada extremo. Queda un intervalo $I$ de $6(m-2k)$ capas y lo ensanchamos en $6k$ por cada lado. Si (1) se cumple con $\ell\le6k$, también se cumple con este radio mayor por inclusión. Antes de corregir, la diferencia demanda menos capacidad vale
$$
 (m-2k)(5r+16)-m(3r-8)=(m-5k)(2r+24)+88k .                            \tag{4}
$$
Las capas exteriores al conjunto de filas quedan fuera incluso de este ensanchamiento. Se puede leer el mismo argumento en la distancia circular porque todo el intervalo ensanchado tiene longitud menor que el periodo.

Para estimar el efecto de la corrección conviene escribir el margen como la suma firmada en $I$ menos las reservas de ambos flancos. En $I$ sólo cambian los dos valores extremos de $P$, de modo que se puede perder a lo sumo $b$. En el exterior se tiene, para dos posiciones consecutivas,
$$
 [-\widehat v_j]_++[-\widehat v_{j+1}]_+
 \le D_j+D_{j+1}+[P_j-P_{j+1}]_++[P_{j+1}-P_{j+2}]_+
 \le D_j+D_{j+1}+b.
$$
Si ambas diferencias son positivas se suman telescópicamente. Si a lo sumo una lo es, la cota es inmediata. Agrupando las $12k$ capas de los flancos en $6k$ parejas, el margen de (4) puede disminuir a lo sumo $(6k+1)b$. La desigualdad corregida impone (2). La prueba sólo usa el intervalo y sus flancos. En particular no necesita que $P$ sea periódico, local o función de un número prefijado de anchuras. Son `Sprig.sumPrice`, `flank`, `penalty` y `barrier`.

## 3. Un cálculo para seguir estudiando el transporte

Damos ahora una identidad algebraica válida sin ninguna condición de alternancia. No se usa en los teoremas anteriores. En siete capas centradas en $i$, escribimos los excesos en orden como
$$
 (P_-,s,p,q,w,f,P_+),\quad
 A=q+(P_-+P_+)/2,\qquad C=p+w+s+f .
$$
Si se cuentan las dos posiciones extremas a la mitad y las cinco interiores enteras, se obtiene
$$
 -\tfrac12v_{i-3}-\sum_{j=i-2}^{i+2} v_j-\tfrac12v_{i+3}
 =r(A+C-54)+(36-C)/2 .
$$
En efecto, si las tres anchuras centrales son $x,y,z$, las dos adyacentes exteriores son $z+p-q$ y $x+w-q$. En los extremos quedan $y+s-p$ y $y+f-w$. La suma ponderada de anchuras es $2d+C/2$. Además, poniendo $D_j^*=a_{j-1}-a_{j+1}$, las mismas ternas dan
$$
 D_{i+3}^*-D_{i-3}^*=C-2A,\qquad
 a_{i+3}-a_{i-3}=p+f-w-s .
$$
Por tanto un precio en esas dos coordenadas se cancela al concatenar grupos de seis, con extremos compartidos. Más precisamente, sea $S_i$ el doble del margen de la primera igualdad. Si para los grupos sucesivos se verifica
$$
 F(D^*_{i+3},a_{i+3})-F(D^*_{i-3},a_{i-3})\le S_i,                 \tag{5}
$$
la suma para $n$ grupos consecutivos en una palabra de periodo $n$ da $0\le-12\sum_{j=1}^n v_j$. Los grupos cubren seis vueltas y los pesos de los dos extremos inicial y final suman uno. El precio se cancela incluso si $6$ y $n$ no son coprimos. La desigualdad resultante impide un déficit porque $\sum v_j=(3r-1)(9rn-\sum a_j)$.

`Sprig.motion` prueba las identidades con $t$ variable bajo `Alder.Data`, en particular $1\le t\le\min(r,21)$. Se usa $2A$ para trabajar en enteros y el término $r(2A+2C-12t)+4t-C$ para el doble del margen. La concatenación y el cierre se prueban en `combine`, `project` y `nonloss`. El teorema de cierre toma (5) como hipótesis con un mismo precio entero en las $n$ aplicaciones. Cada centro se obtiene desplazando el anterior seis posiciones. No se ha construido ese precio ni se ha demostrado su necesidad. La deducción de la suma para precios reales sigue en papel por la misma cancelación.

Para (3), con centros en las copias de $Y$ alejadas del cierre, se tiene $A=42$, $C=10$ y el primer margen es $-2r+13$. Este margen difiere del saldo de una fila sin medias posiciones.

**Límite.** Falta encontrar un precio que cubra los pasos de todos los tipos y la transición en los extremos de un grupo. Una vuelta puede mezclar muchas fases y tener también bajas consecutivas. La estimación (2) no descarta precios de oscilación suficientemente grande ni métodos que cambien los saldos antes de aplicar el transporte. Tampoco da el signo analítico universal de nueve desde 16, el de doce con diez ni la clasificación completa.

## 4. Auditoría

Con las dependencias de CXII hay 33 módulos de Lean 4.37.1, nueve de ellos nuevos. Se incluyen 31 consultas de axiomas. En la recompilación limpia 30 usan sólo `propext`, `Classical.choice` y `Quot.sound`, y `Sprig.Wave.cat` no usa axiomas. Con Python 3 y un intérprete POSIX, desde la carpeta `notes-112-114` ejecutar

~~~sh
set -e
python3 verify.py --export 114 nota-114
cd nota-114
sha256sum --quiet -c SHA256SUMS
sh reproduce121.sh
~~~

`controls121.py` vuelve a construir la palabra en ejemplos, en los umbrales y con rangos grandes. Comprueba todos los conteos, la suma de los conteos de cada pareja, los costes antes y después de mover el intervalo y la diferencia de demanda y capacidad. También contrasta las tres identidades de la sección 3. Es un control independiente de las pruebas de Lean.
