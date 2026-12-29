# Erdős 612(ii) · Regímenes de contacto en una excursión

**Ivaj · Nota LXVIII.** Investigación, programación, formalización y exposición con asistencia de IA. Todas las reducciones nuevas desde la palabra se comprueban en Lean 4.37.1. El control numérico ilustra el reordenamiento y no interviene en las pruebas.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 68`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 68 --export nota-68` y entre en `nota-68`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Qué se comprime

Sean $r\ge16$, $t=9$, $d=27r-9$ y $a_i,u_i$ enteros positivos de periodo común $n>0$ sujetos a
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad k_i=\lceil a_i/u_i\rceil\le2r,\qquad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i .
$$
Se cuentan las dos posiciones vecinas incluso si coinciden módulo el periodo.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Según LXVI y LXVII, un déficit $\sum_i a_i<9rn$ exige la existencia de un prefijo normal de longitud $s>0$ en el problema auxiliar de ventanas. Los cortes $(A_i,B_i)$ de ese prefijo son positivos, $A_i>B_i$, y cumplen
$$
 A_i+B_i\le14r-9,\qquad 2A_i+B_i\le d,\qquad A_i+2B_i\le d .
$$
Hay un paso de cruce adicional que no forma parte del prefijo. La condición de fallo del reparto, dada en (2) de LXVI, solo depende de los extremos del prefijo, el cruce y el saldo del prefijo. Un paso interior de índice $\ell$ se especifica con
$$
 x=A_\ell,\quad L=B_\ell,\quad R=A_{\ell+1},\quad z=B_{\ell+1},\qquad
 y=d+q-x-z,\quad p=L+q-z,\quad w=R+q-x,\quad m=p+q+w-27.
$$
Se conservan el contacto completo en $y$, las dos parejas y la contribución de $y$ en los contactos de $x,z$. El modelo de ventanas no exige las contribuciones de vecinos exteriores a la terna en esos dos contactos.

**Teorema.** En un prefijo normal tomemos un intervalo no vacío de pasos $i,\ldots,j$ tal que
$$
 j+1<s,\qquad q_\ell\ge14\ (i\le\ell\le j+1),\qquad m_\ell\le1\ (i\le\ell\le j).
$$
Existe una permutación de los pasos $i,\ldots,j$ con **a lo sumo 2115 bloques de ternas constantes** $(p,q,w)$. Conserva las ventanas admisibles en el modelo auxiliar, el semiplano de las anchuras, los dos cortes extremos, el saldo y la suma de pérdidas. No hay límite de longitud y se permiten mezclas arbitrarias de saldos negativos, cero y uno en el intervalo.

`Shoal.assembled` demuestra el teorema y `Shoal.witness` lo enlaza con la palabra cíclica. Si no hay un paso siguiente de centro al menos 14, se deja intacto el último paso del intervalo y se obtiene la cota 2116, por suma de bloques. La cota se aplica a cada intervalo. No limita el número de intervalos separados por pasos de otros tipos.

## 2. Cambios de los contactos

En cada paso considerado, LXVII da $w\le p$ por los dos centros altos consecutivos. Por tanto
$$
 14\le q\le26,\quad 1\le w\le p\le27-q,\quad 2w\le28-q,\qquad
 1\le\beta=q-p\le\alpha=q-w .
$$
La dirección es $(-\alpha,\beta)$. En el intervalo $A$ baja estrictamente, $B$ sube estrictamente y $A+B$ no sube. Para esos centros, por la equivalencia de LXVII, basta comprobar
$$
 F_q(x,z;p),\quad F_q(z,x;w),\qquad
 F_q(X,Z;c)\iff c\ge1,\quad (q-c)\lceil X/c\rceil\le(2q-27)r+9-q+Z .
$$

Definamos el nivel del paso $\ell$ como la suma de los dos recuentos siguientes, con $x=A_\ell$, $z=B_{\ell+1}$.

* Se cuentan los pares $(q,p)$ con $14\le q\le26$, $1\le p\le27-q$ para los que $F_q(x,z;p)$ es cierto.
* Se cuentan los pares $(q,w)$ con $14\le q\le26$, $1\le w\le\lfloor(28-q)/2\rfloor$ para los que $F_q(z,x;w)$ es falso.

Hay $13+12+\cdots+1=91$ posibilidades en el primer recuento y $7+2(6+\cdots+1)=49$ en el segundo. Cada indicador individual es no decreciente. El nivel está entre 0 y 140, y dos pasos de igual nivel tienen todos sus indicadores iguales. Así se descompone el intervalo en a lo sumo **141 piezas consecutivas** de nivel constante. La cota se obtiene contando cambios posibles de dirección de una desigualdad, sin resolver una lista de estados para cada rango. Véanse `Shoal.moving` y `Shoal.compress`.

## 3. El rectángulo interior

En una pieza $[h,k]$ se conservan el primer paso y el último, contando una sola vez si coinciden. Para cualquier paso interior se tiene
$$
 F_q(A_h,B_{h+1};p),\qquad F_q(B_{k+1},A_k;w)
$$
porque sus dos indicadores se conservan hasta los extremos. En consecuencia los dos contactos pasan para cualesquiera
$$
 A_k\le x\le A_{h+1},\qquad B_{h+1}\le z\le B_k .
$$

Cualquier permutación del interior permanece en ese rectángulo. Los desplazamientos totales de las dos coordenadas no cambian y cada uno de los desplazamientos individuales tiene sentido fijo. La diferencia $A-B$ se mantiene positiva por el extremo final. Las marcas se conservan porque ni $A+B$ ni $A$ aumentan, y $2A+B\ge A+2B$. Se reconstruye $y=d+q-x-z$ en cada paso. El criterio exacto garantiza la ventana. Quedan conservados $\sum m$ y $\sum[-m]_+$ por permutación. Véanse `Shoal.ride`, `Shoal.reorder` y `Shoal.buffered`.

Un paso con $m\le0$ tiene ambos techos laterales a lo sumo $r-1$ por `Shore.capExact`. Si se juntan dos pasos de este tipo, la frontera entre ellos no añade carga en los contactos. Para los pasos de saldo uno el teorema solo afirma la validez en el modelo de ventanas.

## 4. Unicidad de la terna y empalme

En una misma pieza cada $q$ que aparece en el interior determina $p,w$ de forma única. Consideremos el paso interior $\ell$ y otra terna de ese mismo interior con el mismo $q$ y excesos laterales $p',w'$. Pasa sus pruebas en $(x,z)=(A_\ell,B_{\ell+1})$ por la sección anterior. Los índices adyacentes tienen centros altos. La minimalidad simultánea de LXVII implica
$$
 B_\ell\le\max(1,z-q+p'),\qquad A_{\ell+1}\le\max(z,x-q+w').
$$
Ahora $B_\ell>1$ por el paso anterior y $A_{\ell+1}>z$ por la forma normal. Se obtiene $p\le p'$, $w\le w'$. Intercambiando los dos pasos se obtiene igualdad. Esto se usa antes de permutar. No se necesita afirmar que el recorrido permutado conserve la minimalidad simultánea. Véanse `Shoal.cheapest` y `Shoal.unique`.

Ordenando por $q$ se obtienen como máximo 13 bloques interiores por pieza, y al conservar los dos extremos se llega a 15. Concatenando por las marcas originales quedan como máximo $15\cdot141=2115$ bloques. Las ecuaciones de las ventanas en los empalmes se comprueban en `Shoal.put`, `Shoal.singlePiece` y `Shoal.glue`.

## 5. Control y alcance

Con $r=5000$, salida $(16000,8000)$ y seis copias de
$$
 (8,14,4),\quad (7,15,4),\quad (6,16,3),\quad (5,17,3)
$$
se llega a $(15712,8216)$ con saldo $-36$. Los 24 pasos tienen nivel 65. Reordenar los 22 interiores por $q$ deja cuatro bloques interiores y conserva extremos y saldo. En ambos órdenes, añadiendo dos anchuras $d,d$ a la lista de 74 anchuras, se obtiene una palabra de 76 capas que satisface todos los contactos y tiene superávit 113850. Es un ejemplo de la operación, sin afirmar que su prefijo sea normal en el sentido del teorema.

El problema abierto es el pago del cruce para todos los prefijos. Comprimir las direcciones no prueba la desigualdad de transporte. Siguen pendientes el control conjunto de los otros centros o saldos y el pago de las repeticiones de cada terna. Tampoco se concluye aquí la clasificación analítica para otros multiplicadores.

La auditoría contiene nueve módulos nuevos y 121 dependencias. Dos de las 35 consultas de axiomas no requieren ninguno. Las otras 33 solo dan `propext`, `Classical.choice` y `Quot.sound`. Con Lean 4.37.1 y Python 3 con aserciones activas se reproduce en una carpeta extraída mediante

```sh
sha256sum -c SHA256SUMS
sh reproduce75.sh
```
