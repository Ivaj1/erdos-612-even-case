# Erdős 612(ii) · Densidad de ventanas sin marca en nueve

**Ivaj · Nota CXVIII.** Con asistencia de IA en investigación matemática, programación, verificación y exposición. Esta nota usa los lemas de [CXVII](117-transporte-entre-marcas.md) y comparte sus fuentes. Las cuentas principales parten de palabras y se demuestran en Lean con aritmética simbólica.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Un resultado sin hipótesis de separación

Sea $t=9$, $r\ge16$ entero y $d=27r-9$. En una palabra cíclica admisible de periodo $N>0$ escribimos
$$
 E=\sum_{i=0}^{N-1}(a_i-9r),\qquad
 W=\#\{0\le i<N\mid \min(a_i,a_{i+1},a_{i+2},a_{i+3})>r-6\}.
$$
Se cuentan todos los inicios, incluso si las ventanas se solapan o cruzan el final del periodo. La letra $W$ de esta nota cuenta ventanas. En CXVII designaba el coeficiente del término cuadrático, que aquí vale dos. Entonces
$$
 \boxed{N\le360 E+7200 W.}                                        \tag{1}
$$
En particular se obtiene $E\ge0$ para $7200W\le N$ y $E\ge\lceil N/360\rceil$ si $W=0$. Un déficit de $b>0$ exigiría $7200W\ge N+360b$. El número de posiciones entre dos marcas puede ser arbitrariamente grande incluso en la parte positiva de este resultado.

La forma más precisa es
$$
      \lambda N\le 3U E + 60U W,\qquad
      U=28(2r-1),\quad \lambda=\left\lfloor\frac{2r-8}{3}\right\rfloor .       \tag{2}
$$
El lado derecho de (2) es $3U(E+20W)$. Como $\lambda N>0$, se tiene $E+20W>0$. Aplicar $U\le120\lambda$ a este producto y dividir por $\lambda$ da (1) incluso si $E<0$. Son `E612.Canopy.gain`, `density`, `positive` y `required`. La constante no se propone como óptima.

**Alcance.** (1) vale para todos los ciclos con esas hipótesis, incluidos los que no tienen ninguna marca. Para $7200W>N$ puede dejar una cota inferior negativa. El signo general en nueve sigue abierto por esta vía, al igual que la clasificación puramente analítica completa. No se atribuye (1) a diez. Para doce con diez se mantiene el resultado de CXVII.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Usamos $1\le a_i\le 2d,\ u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\ k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Los datos son periódicos y los vecinos se cuentan con multiplicidad. El tipo `Ivy.Input` reúne las hipótesis. No se exige ningún precio dado ni una partición adicional de la palabra.

## 2. Cómo recuperar superávit de los cambios de anchura

Una marca es una anchura $x\le D=r-6$. Fijamos
$$
 M=r+4,\quad Q=13,\quad T=2r-1,\quad C=14T=U/2,\quad J=r-4,\qquad
 \phi(a,h)=[a-h]_+^2-a^2 .
$$
Para dos marcas separadas por tres posiciones usamos las anchuras $x,a,b,y,z$, los excesos $p,q,v$ en $a,b,y$ y $h=M-x,\ g=M-y$. Como en CXVII,
$$
 h-g=q-p,\qquad z=a+v-q,\qquad a+b=13T+q+g,\qquad aq+bp\le2rpq .
$$
Ahora $10\le h,g\le r+3$. Afirmamos
$$
 \phi(z,g)-\phi(a,h)+J(1+h-g)\le U(q-13).                         \tag{3}
$$
El término $J(h-g)$ se cancelará y las $J$ unidades restantes se podrán cobrar en todos los pasos.

Si $h<g$, la integridad da $1+h-g\le0$ y sirve (2) de CXVII. En otro caso $p\le q$ y $q\ge14$ por `Ivy.threshold`, puesto que $g>0$.

* Si $a\le h$, el aumento de $\phi$ es a lo sumo $2(q-1)h$ por el argumento diagonal de CXVII. Sirve $1+h-g\le q$ y
$$
 2(q-1)(r+3)+(r-4)q\le U(q-13).
$$
La diferencia crece con $q$ y en $q=14$ vale $16r-50$.
* Si $a\ge h$ y $p\le13$, la identidad de contacto (3) de CXVII deja al menos $2T(14-p)(q-13)$ de margen sobre el incremento de $\phi$. Ahora $(14-p)(q-13)=q-p+(13-p)(q-14)\ge q-p\ge1$.
* Si $a\ge h$ y $p\ge14$, la expansión de `Ivy.forward` deja al menos $2T+(h-g)(2T-h-g)$. Se tiene $2T-h-g\ge 2r-8\ge J$.

Esta es la prueba de `Canopy.tilt`, a partir de `above`, `lowBound` y `start`.

## 3. Dos desigualdades de frontera y un coste por posición

Sea $\epsilon_i=1$ cuando $i+1,\ldots,i+4$ son cuatro posiciones sin marca, y cero en los demás casos. Definimos
$$
 \begin{aligned}
  L_{i+1}-L_i &= 3U(a_{i+1}-9r)-\lambda+60U\epsilon_i,\qquad L_0=0,\\
  P(x,a)&=Ua-2\phi(a,M-x)+2J(D-x),\\
  B_i&=L_i+P(a_i,a_{i+1}),\\
  R_i&=\begin{cases}
       \min(B_i,L_{i+2}+U(D+1)),&a_{i+2}\le D,\\
       B_i,&a_{i+2}>D .
       \end{cases}
 \end{aligned}                                                     \tag{4}
$$
En las distancias cortas podemos prescindir de los términos positivos $60U\epsilon_i$. Si las dos posiciones extremas son marcas, se tienen las reglas siguientes.

* A distancia tres, $B_{i+3}\ge B_i+U(u_{i+3}-1)$. En (3) el término $2J(h-g)$ de la ganancia se cancela con la nueva corrección de $P$ y $2J\ge3\lambda$. Se usa $L_{i+3}-L_i\ge3U(q-9)-3\lambda$.
* A distancia uno, $B_{i+1}\ge B_i$. Si $x,y$ son las marcas y $z$ la anchura siguiente, se tiene $z\ge d+1-2D$. Los coeficientes de $h,g$ de la prueba de distancia uno de CXVII pueden sustituirse por $50r+4,44r+14$. En efecto, $U-4D-2J=50r+4$ y $2z-g\ge49r-3$ da $2(2z-g)-U+2J\ge44r+14$. Basta $10(50r+4+44r+14)\ge8U+\lambda$.
* A distancia dos, con anchuras $x,a,y$ y exceso $p$ en $a$, se tiene $p\ge13$ y $L_{i+2}-L_i\ge3U(9r-x+p-9)-2\lambda\ge0$. Si la anchura anterior a $x$ supera $D$,
$$
 B_i\le L_{i+2}+U(D+1)+U(u_i-1).
$$
En la estimación de (7) de CXVII se resta $2J(D-x)+2\lambda$. La expresión
$$
 U(3p-37)-4Mp+2(U-2d)h-2J(D-x)-2\lambda
$$
es no negativa porque $U-2d\ge J$, $D-x=h-10$ y basta poner $p=13$.
* Si $i,i+4$ son marcas consecutivas, $B_{i+4}\ge B_i+U(u_{i+4}-1)$. En la sección 5 de CXVII, al restar la corrección y dividir por dos, se sustituyen los coeficientes de $h,g$ por $C-2a-J,\ 2f-g-C+J$ y se descuenta $2\lambda$. Para $q\le10r$ ambos coeficientes siguen siendo no negativos, y al sustituir $h,g$ por diez las modificaciones con $J$ se cancelan. Basta $32r-316\ge2\lambda$. Para $q>10r$ basta
$$
 C(9r-36)-108r(r+3)-J(r-7)-2\lambda\ge0 .
$$

Las pruebas son `single`, `double`, `triple`, `jump` y `jumpFour`. Las condiciones para el transporte de un nivel $b$ son $B_i\ge b$ y, si $i+2$ es marca, $L_{i+2}+U(D+1)\ge b$. Equivalen a $R_i\ge b$. La inducción de CXVII se verifica de nuevo en `Canopy.route`. Cuando hay marcas tanto a distancia dos como tres, la segunda condición se conserva al avanzar tres si vuelve a exigirse, porque $3U(u_{i+4}-9)\ge3\lambda$ al ser entonces $u_{i+4}\ge13$. Se obtiene $R_i\le B_j$ entre marcas separadas por huecos de a lo sumo tres cuando $a_{j+1}>D$. Si entre $i$ y $j$ hay un solo hueco de cuatro, la llegada tiene la reserva necesaria para $B_i\le R_j$ por `raised`.

## 4. Transporte en todos los huecos largos

La parte delicada es independizar del rango el coste de atravesar una zona sin marcas. Tomamos dos marcas consecutivas $i,j$ con $\ell=j-i\ge5$. Introducimos
$$
                  A_k=L_k+U(a_{k+1}-a_k).
$$
Por la identidad de ternas se tiene exactamente
$$
           A_{k+1}-A_k=U(u_{k+1}-9)-\lambda+60U\epsilon_k.         \tag{5}
$$
El hueco da $\ell-4$ inicios sin marca de cuatro capas dentro de él. Los tres excesos $u_{i+2},u_{j-2},u_j$ se encuentran en posiciones distintas. Todos los otros son al menos uno. Al sumar (5) resulta
$$
 A_j-A_i \ \ge\
 U\left(u_{i+2}+u_{j-2}+u_j+52\ell-243\right)-\ell\lambda
 \ \ge\ U\left(u_{i+2}+u_{j-2}+u_j+16\right).                      \tag{6}
$$
La segunda desigualdad vale desde $\ell=5$ porque $5\lambda\le U$. En `flow`, `progress` y `bulk` se comprueba la misma cota separando las dos primeras y las tres últimas capas.

### El coste de entrada

Sean $x=a_i,\ y=a_j,\ h=M-x,\ g=M-y,\ a=a_{i+1},\ p=u_{i+1}$. Usamos $a\le d+p-2$. Se deduce
$$
 P(x,a)\le U(a+2h+p-1),\qquad B_i\le A_i+U(x+2h+p-1).
$$
En efecto, $-\phi(a,h)\le 2ah$, $4h\le U$ y $2d+J\le U$. Por otro lado $a_{i+3},a_{j-3}\ge D+1$. La diferencia de las ecuaciones de ternas da
$$
 h\le u_{i+2}-p+9,\qquad g\le u_{j-2}-u_{j-1}+9 .
$$
Por tanto
$$
 x-y+2h+p-1 =h+g+p-1\le u_{i+2}+u_{j-2}+16.
$$
Junto con (6) obtenemos
$$
                           B_i\le A_j+U(y-u_j).                    \tag{7}
$$
La distancia cinco separa los dos excesos interiores incluso cuando las estimaciones de los extremos usan una misma anchura.

### El coste de salida y la reserva del paso siguiente

El lado derecho de (7) no supera $B_j$ porque $P(y,a_{j+1})\ge U a_{j+1}$. Si $j+2$ es marca, escribimos $p'=u_{j+1}\ge13$. Se tiene
$$
 L_{j+2}+U(D+1)-A_j-U(y-u_j)
 \ \ge\ U(D+1-2y+a_{j-1}+3p'-18)-2\lambda\ \ge0 .
$$
Se usa aquí $a_{j-1}\ge D+1$. Esto prueba $B_i\le R_j$ en todos los huecos de longitud libre. Son `top`, `finish` y `jumpBig`. En (6) se conserva $u_j$ precisamente para permitir esta segunda comparación. La reserva aparece una vez en la entrada del tramo corto siguiente.

## 5. Cierre y cuantificación

Con alguna marca, se elige un índice marcado $i$ seguido por una anchura mayor que $D$. Existe, pues tres marcas consecutivas son imposibles. Se puede partir de $b=R_i$. En `sumValue` se usa siempre $b=\min(B_i,L_{i+2}+U(D+1))\le R_i$, también si $i+2$ no es marca. Cualquier nivel inicial $b\le R_i$ es suficiente. Cualquier tramo hasta el comienzo de un hueco de distancia al menos cuatro paga (8) de CXVII en su versión modificada, y cada uno de esos huecos da $B_{\mathrm{inicio}}\le R_{\mathrm{fin}}$, por las secciones 3 y 4. `Canopy.journey` concatena todas las piezas. Después de $k$ vueltas se cumple
$$
 b\le B_{i+kN} = B_i+k(3U E-\lambda N+60U W).
$$
Basta tomar $k>B_i-b$ para excluir una ganancia entera negativa. Si no hay ninguna marca, $\epsilon_k=1$ siempre y (5) es positiva en todas las posiciones. La diferencia de anchuras se cancela al cerrar la vuelta. También se obtiene (2).

La prueba formal construye la señal periódica `blank`, demuestra el cambio de su suma al desplazar el inicio y utiliza `chartLaps`, `noMarks` y `sumValue` para la vuelta completa. En particular no supone ni simplicidad ni una cota superior para el periodo.

## 6. Dos controles de alcance

Los razonamientos paramétricos de esta sección son de papel. El programa `controls125.py` comprueba los contactos y las cuentas de ejemplos concretos de las familias sin intervenir en las pruebas de (1) o (2).

### La nueva condición permite huecos arbitrariamente largos

Para $k\ge1$ tómense $7200k$ ternas
$$
       (r-6,13r+5,13r+6)
$$
y súbase en una unidad la primera anchura de cada una de las primeras $k$ ternas. Antes de los aumentos todos los excesos eran 14. Los aumentos dejan los excesos en 14 o 15 y todos los conteos siguen siendo a lo sumo $r$ para $r\ge16$. No hay cobros entre vecinos. La nueva palabra tiene $N=21600k$, $W=3k-1$ y $E=36001k$. Su hueco de distancia $3k+3$ puede ser tan largo como se quiera. El control incluye también la palabra constante $a_i=9r$, que da $W=N$ y $E=0$.

### Un hueco por sí solo puede reclamar una cantidad que crece con el rango

En las unidades y con el precio **sin penalización** de CXVII, usemos $k\ge5$, $r=26k$ y
$$
 H=r-6,\quad X=H+11k,\quad Y=25r+7-11k,\quad Z=25r+4-11k .
$$
La palabra es
$$
 (2d,2d,Z,H),\quad
 (X-11j,Y,H+11(j+1))_{0\le j<k},\quad
 (H,Z,2d,2d).
$$
Los dos extremos $H$ tienen exceso uno. Los excesos interiores de cada terna son $4,15,4$. Las capas $Z$ y $2d$ tienen conteo uno. Los conteos de las capas de exceso cuatro no exceden $\lceil X/4\rceil<r$. Los dos conteos junto a una capa $Y$, tomando cada pareja por separado, suman a lo sumo
$$
 \lceil X/4\rceil+\lceil Y/15\rceil
 \ \le\ (115r+121k+39)/60\ \le\ 2r .
$$
Los demás contactos también tienen suma de conteos a lo sumo $2r$, pues $H<r$. Se cumplen todas las pruebas del ciclo.

Las únicas marcas son las dos copias de $H$. El hueco que contiene las $k$ ternas tiene distancia $3k+1$. Su coste en anchuras es $6k+H-9r$. En (5) de CXVII las dos diferencias de la forma $M-H$ valen diez y el final no consume reserva a distancia dos. El saldo sin redondear de esa nota es exactamente
$$
       R_j-B_i=U(-4k-8)+40(24r+10-22k) < U(-4k+10)<0 .
$$
Crece linealmente en magnitud tras dividir por $3U$ del precio, mientras la palabra completa tiene $E=196r-76-16k>0$. Así, un argumento que reclamase el signo individual de todos esos huecos con el precio de CXVII sería falso. Esta familia no refuta el signo de la suma de la palabra. En esta nota se cubre la posible pérdida mediante una cantidad proporcional a las ventanas sin marca. Queda reemplazar esa cantidad por recursos reales disponibles en el resto de la palabra cuando $7200W>N$.

## 7. Reproducción

La exportación incluye las fuentes de CXVII y sus dependencias, los módulos de CXVIII, sus controles y sus consultas al núcleo. Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, desde `notes-117-118` ejecutar

~~~sh
set -e
python3 verify.py --export 118 nota-118
cd nota-118
sha256sum --quiet -c SHA256SUMS
sh reproduce125.sh
~~~

El guion compila 92 módulos, 14 de ellos nuevos en `E612.Canopy`, en un directorio temporal vacío. Contrasta las 47 consultas de axiomas. De ellas, 46 dependen sólo de `propext`, `Classical.choice` y `Quot.sound`. Una usa sólo `propext`. El control de ejemplos se ejecuta y compara por separado. La exportación de CXVII contiene sus propios controles y consultas. No se recompila la certificación global.
