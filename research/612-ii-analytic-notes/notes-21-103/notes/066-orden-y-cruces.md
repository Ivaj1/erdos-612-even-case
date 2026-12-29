# Erdős 612(ii) · El orden de las anchuras y el primer cruce

**Ivaj · Nota LXVI.** Investigación, programación, formalización y exposición con asistencia de IA. Las proposiciones principales y el empalme con el criterio cíclico se comprueban en Lean 4.37.1. La exploración por caminos cortos proporcionó dos ejemplos. No se usa la clasificación computacional para demostrar las desigualdades.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 66`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 66 --export nota-66` y entre en `nota-66`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. El cambio de problema

Fijamos $r\ge16$, $t=9$, $d=27r-9$. Sean $a_i,u_i$ enteros positivos de periodo común $n\ge1$. Pedimos los contactos enteros
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\quad k_i=\lceil a_i/u_i\rceil\le2r,\quad
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Se cuentan las dos posiciones vecinas incluso si coinciden módulo el periodo. Estos contactos implican $a_i/u_i+a_{i+1}/u_{i+1}\le2r$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Adoptamos la notación de las notas LXI, LXII y LXIV, incluidas en el paquete. Un corte $X=(A,B)=(a_{i+1},a_i)$ está marcado si
$$
 A+B\le14r-9,\qquad 2A+B\le d,\qquad A+2B\le d.
$$
Ponemos $X^*=(B,A)$, $S=A+B$, $D=A-B$, $b(X)=(D-3\mathcal R(X))/(3r-1)$ y $j(X)=\lfloor b(X)\rfloor-\lfloor-b(X)\rfloor$, con la reserva (2) de LXI. Un paso va de $(x,L)$ a $(R,z)$, ambas marcas, a través de cinco anchuras $L,x,y,z,R$ y tres excesos $p,q,w$ de las anchuras interiores. Tenemos
$$
 y=d+p-x-L,\quad R=x+w-q,\quad z=L+q-p,\quad
 m=p+q+w-27,\quad \Delta D=p+w-2q.
$$
En las ventanas de esta nota se exige el contacto entero en $y$ y los contactos en $x,z$ contando en cada uno al menos la contribución de $y$. Así, por ejemplo, en $x$ se exige $i=\lceil x/p\rceil\le2r$ y $x+[y-(2r-i)q]_+\le ip$. El modelo de camino omite las contribuciones exteriores a $x,z$. Toda palabra que satisface las hipótesis produce ventanas válidas en ambos sentidos. Se deja constancia explícita de las dos desigualdades de pareja con $y$ en `Hill.Step`.

En una excursión maximal de marcas cada tres posiciones se suman $M=\sum m$ y $N=\sum[-m]_+$. Según LXIV, un déficit $\sum a_i<9rn$ exige alguna excursión que, con $U$ en su inicio y $V$ igual al reflejo de su final, cumpla
$$
 2M<j(U)+j(V).\tag{1}
$$

**Primer resultado.** Toda excursión que cumpla (1) tiene un corte con $D>0$ y otro con $D<0$. Se descartan íntegramente las que se mantienen en un semiplano cerrado, aun con pérdidas grandes y cualquier número de pasos. Véase `Bank.signs`.

**Segundo resultado.** Basta resolver el problema siguiente en un solo semiplano. Tomemos un prefijo de cualquier longitud, incluso cero, con $D\ge0$ en todos sus cortes, inicio $U$, saldo $M$ y pérdida $N$. Desde su final $(x,L)$ demos un paso adicional con $R\le z$ y
$$
 d_1=x-L,\qquad e_1=z-R,\qquad d_1+e_1>0 .
$$
El paso adicional, de saldo $m$, no está incluido en $M,N$. Definimos
$$
 \sigma(d_1,e_1,m)=\min(d_1,\max(-m,-2m-e_1)).
$$
Si se tiene en todos esos casos
$$
 \boxed{2M-j(U)\ \ge\ \sigma(d_1,e_1,m),}\tag{2}
$$
entonces $\sum a_i\ge9rn$ para toda palabra. El teorema `Bank.nine` incluye el caso de cualquier número de cruces en cada excursión y cualquier número de excursiones en el ciclo.

Además, si hay déficit, `Bank.witness` da un prefijo y cruce con **fallo** de (2) y todas estas propiedades simultáneas
$$
 \begin{aligned}
 &M\le14,\qquad 26M\ge11(d_1-D(U)),\\
 &r\ge26\quad\Longrightarrow\quad 25(N+[-m]_+)>\min(r-4,3r-78),\\
 &x+L\le10r+1\quad\text{o bien}\quad (16\le r\le25,\ N=0,\ m\ge0).
 \end{aligned}\tag{3}
$$
En particular, desde 26 solo queda un problema de transporte hasta un cruce en la zona interior, con pérdida previa o en el cruce. La desigualdad (2) sigue abierta en general. Fallar (2) en una ventana admisible no bastaría para refutar el resultado de diámetro.

## 2. Un precio en el semiplano positivo

Trabajamos con funciones enteras
$$
 \begin{aligned}
 T(A,B)&=[A+B-9r]_+,\\
 F(A)&=\min(360A,240A+40r,180A+100r,120A+250r,\\
 &\hspace{49pt}72A+442r,30A+694r,919r).
 \end{aligned}
$$
Las pendientes de $F/360$ son $1,2/3,1/2,1/3,1/5,1/12,0$. Los cambios ocurren en los múltiplos de $r$ de coeficientes $1/3,1,5/2,4,6,15/2$.

Para cada paso en $x\ge L$, $R\ge z$ se verifican las dos cotas
$$
 \Delta F\le360m,\qquad \Delta F+180\Delta T\le360m.\tag{4}
$$
Si $m<0$, además $T$ se anula en ambos cortes.

### Pasos de pérdida

Escribamos $k=-m\ge1$, $a=q-w$, $h=2q-27$. Las cotas de LXII dan $14\le q\le24$ y $p,w<q$. De las parejas $qx\le p(2rq-y)$, $qz\le w(2rq-y)$ se sigue
$$
 (h+k)(x+z)\le(p+w)(hr+9-q),\qquad
 (h+k)x\le p(hr+9-q).
$$
En particular $x+z\le25r/3$ y $2x\le15r$, usando $p+w\le26-q$ y $p\le25-q$. Como $L<z$ y $R<x$ se tiene la anulación de $T$.

Para comprobar (4) basta que la pendiente izquierda de $F/360$ en $x$ sea al menos $k/a$, por concavidad. Siempre $k\le a$. Si $k/a$ excede respectivamente $2/3,1/2,1/3,1/5,1/12$, entonces $ph/(h+k)$ es a lo sumo $1/3,1,5/2,4,6$ respectivamente. Esto da precisamente los otros puntos de cambio. Una forma breve de comprobar las implicaciones usa $p=a-h-k$ y $w\ge1$. Para una pendiente $s$ de esa lista se imponen
$$
  p\le26-q-k,\qquad p<(1/s-1)k-h,
$$
donde la primera cota se obtiene de $p+w=27-q-k$. Tras fijar $14\le q\le24$ solo quedan desigualdades lineales enteras. `Bank.size` las comprueba por aritmética de Presburger, separando cuando hace falta $k=1$ y $w=1$. Estas comparaciones de unos pocos excesos se hacen simbólicamente para todos los rangos.

### Pasos de saldo no negativo

Por la primera pareja,
$$
 q(x+L)\le2p(x+L+hr+9-p).
$$
Se deduce $p+2q\ge27$ y, si $2p+q\le26$, entonces $x+L+27-2p-q\le9r$. Para detallar la cuenta, si $7\le q\le13$ y falla $p+2q\ge27$ o $2p+q\ge27$, podemos sustituir $p$ en el lado derecho por $\max(26-2q,\lfloor(26-q)/2\rfloor)$ suprimiendo el término $-p$ del paréntesis. Se obtiene una contradicción con $x+L\le14r-9$. Para $14\le q\le24$ con $2p+q\le26$ se sustituye $p$ por $\lfloor(26-q)/2\rfloor$ conservando su cuadrado, pues $x+L+hr+9$ es al menos la suma de ambos valores. En $q=16$ conviene separar $p\le4$ de $p=5$. Así se verifica la segunda implicación. En $q\ge25$ es vacua.

En consecuencia $\Delta A=w-q\le m$ y $\Delta T\le m$, por $\Delta S=w-p$ o por $R+z-m=x+L+27-2p-q$. Si $x\ge r$, las pendientes a la derecha son a lo sumo $1/2$ en unidades de $F/360$, y se obtiene (4). Si $x<r$ y el paso no supera $S=9r$, basta la pendiente máxima uno. En el caso restante $R+z>9r$ fuerza $R>r$ y
$$
 \Delta F/180\le R-x+r-x,\qquad r-x+(R+z-9r)\le m.
$$
La última cota usa $L\le x<r$, $r\ge16$ y $p,q\ge1$. Véanse `Bank.bounds` y `Bank.prices`.

## 3. Pago del extremo y eliminación de un semiplano

Para un camino de $U=(A,B)$ a $(C,D_0)$ en el semiplano positivo que contiene alguna pérdida se puede sumar la primera mitad de (4) hasta la última pérdida y la segunda después. El término $T$ de empalme vale cero. Luego
$$
 360M\ge F(C)-F(A)+180T(C,D_0).\tag{5}
$$
El mismo hecho se prueba por inducción en `Bank.carry`. Por la reserva de LXII se tiene
$$
 \frac{3\mathcal R(D_0,C)}{3r-1}\ge\frac7{60}(27r-38-2C-2D_0).
$$
Además, si $C\ge D_0$,
$$
 F(C)+180T(C,D_0)+42(27r-38-2C-2D_0)\ge919r+1440 .
$$
Basta reemplazar $C$ en $F$ por la semisuma, y examinar $S=0,9r$ por concavidad hasta $9r$ y crecimiento después. Como $F(A)\le919r$, resulta $M+3\mathcal R(D_0,C)/(3r-1)\ge4$. Ahora $b(V)\le M-4$ para $V=(D_0,C)$, en contradicción con $b(V)\ge M-3$ exigido por (1) en LXIV. La misma prueba al invertir cubre el semiplano negativo. Si no hay pérdidas ya se aplica LXII.

Por otra parte, si hay pérdida en el prefijo de (2) y $x+L\ge10r+2$, (5) y $x\ge(x+L)/2$ dan $M\ge4$ al ser entero. El cruce tiene $m\ge0$ por la cota $x+L\le25r/3$ de los pasos de pérdida. Como $j(U)\le7$ y $\sigma=-m$, queda pagado.

## 4. Por qué basta pagar un solo cruce

En cualquier paso entre marcas
$$
 2m-\Delta D\ge4,\qquad 26m-11\Delta D\ge0.\tag{6}
$$
Basta emplear $p,w\ge1$ y las cotas para $q\le13$ de LXII. En un cruce descendente $\Delta D=-d_1-e_1$, por lo que $2m\ge-d_1-e_1$. En estas condiciones
$$
 \sigma(d_1,e_1,m)+\sigma(e_1,d_1,m)=-2m,\qquad
 \sigma(d_1,e_1,m)+2m\ge-e_1 .
$$
Para $m<0$ el reparto asigna $-m$ a cada extremo si ambos lo admiten. Si uno de ellos tiene diferencia menor que $-m$, recibe su propia diferencia y el otro cubre el resto. Para $m\ge0$ ambos reciben $-m$.

Sobre un camino iniciado en $U$, el saldo parcial $v=2M-j(U)$ gana $2m$ por paso. En cuanto $v\ge D$ en un corte, por (6) se mantiene $v\ge D$ en todos los posteriores. Si se inicia con $D<0$ esto se cumple ya al comienzo porque $j(U)\le0$. Si se inicia en $D\ge0$ y se pasa por primera vez a $D<0$, (2) y la segunda propiedad de $\sigma$ aseguran $v\ge-e_1$ tras ese cruce. Por tanto todo camino sujeto a (2) desde su origen o bien permanece en $D\ge0$, o bien acaba con $v\ge D$. El mismo argumento sirve en sentido inverso.

Si el camino entero empieza en $D<0$, aplicamos esta alternativa al reflejado. Se paga (1) en el sentido de excluirla, salvo en el caso de semiplano ya tratado. Si empieza en $D\ge0$, paramos en el primer cruce estricto hacia $D<0$. Aplicamos la alternativa al resto del camino reflejado. Si su saldo parcial al llegar al cruce es al menos $e_1$, el cruce queda pagado con la segunda propiedad de $\sigma$. En el otro caso el resto reflejado está en $D\ge0$ y sumamos (2) para los dos lados con la primera propiedad de $\sigma$. Esto descarta (1), incluidos los casos con un lado vacío, una llegada a $D=0$ o cruces posteriores arbitrarios. La inducción se formaliza en `Bank.splitRoad`, `Bank.barrierUp`, `Bank.mixed` y `Bank.balance`. LXIV proporciona el paso desde las excursiones y huecos hasta el ciclo.

## 5. Reducción cuantitativa adicional

En el prefijo sea $E=M+N$ la suma de los saldos positivos. Escribamos $J$ para el peaje de LXII, $f=\min(r-4,3r-78)$ y $h=3r-1$. Si el prefijo o el cruce tiene algún paso de saldo no positivo, entonces $J(U)\le25E$ por anulación en ese paso y transporte hacia atrás. Para $r\ge26$, (6) de LXII da $25b(U)\le J(U)-f$. Así $25(N+[-m]_+)\le f$ implica $b(U)\le M-[-m]_+$ y $2M-j(U)\ge2[-m]_+\ge\sigma$.

Si todos los saldos, incluido el cruce, son positivos, la disminución de $D$ en cada paso de saldo $s$ es a lo sumo $48+2s\le50s$ por $q\le25+s$. Por tanto $D(U)\le50M+48+2m$. Si $m=1$, esto es menor que $h(M+1)$, y si $m\ge2$, $2D(U)\le h(2M+m)$, pues $h\ge77$. Luego $j(U)\le2M+m$ y queda pagado el cruce. Esto demuestra la segunda línea de (3). La primera sigue de $m\ge-11$, $\sigma\le22$, $j(U)\le7$ y (6). La última se obtiene con el final de la sección 3 y la cota de suma en los pasos de pérdida. Véanse `Bank.small`, `Bank.far` y `Bank.restriction`.

## 6. Dos controles que distinguen los modelos

En $r=32$ la palabra cíclica de 79 anchuras de `BankSharp.lean` tiene contactos enteros completos y superávit de anchura 811. Su prefijo de 24 pasos de $(402,28)$ a $(107,95)$ tiene $M=4$, $N=7$, $b(U)=329/95$, $j(U)=7$. El cruce de excesos $(5,16,5)$ termina en $(96,106)$. Así $(d_1,e_1,m)=(12,10,-1)$ y
$$
 2M-j(U)=1=\sigma(12,10,-1)<\frac{12}{11}
   =\frac{-2m d_1}{d_1+e_1}.
$$
Esto refuta el requisito de cobrar la parte proporcional exacta y muestra igualdad para la regla entera. `Bend.full`, `Bend.sample` y `Bend.sharp` verifican en Lean la palabra, el trayecto y la comparación. La palabra tiene superávit, luego no da déficit en el problema original.

En $r=16$, al conservar únicamente las parejas, las 40 anchuras siguientes muestran que (2) sería falsa en esa relajación.
$$
\begin{gathered}
3,195,238,4,182,250,5,169,262,6,156,274,7,143,286,8,130,296,12,116,\\
305,17,103,313,22,90,321,26,79,325,35,66,328,45,54,329,56,43,423,423 .
\end{gathered}
$$
Tras 11 pasos, $M=3$, $N=2$, $j(U)=7$. El cruce da $(9,13,-1)$ y $2M-j(U)=-1<1=\sigma$. Los contactos enteros fallan en las posiciones $19,30,33,36$ desde cero, con excesos sobre sus cotas de $1,4,5,5$. Esta comprobación usa aritmética entera y racional en `controls73.py`. La conclusión de esta nota usa las ventanas con contacto y no presupone (2) para ellas.

## 7. Alcance y reproducción

Se incluyen once módulos nuevos y 95 dependencias. El control consulta los axiomas de 46 teoremas nuevos. Las únicas dependencias axiomáticas que aparecen son `propext`, `Classical.choice` y `Quot.sound`. Para reproducir en la carpeta extraída con Lean 4.37.1 y Python 3 con aserciones activas, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce73.sh
```

La demostración de (2) en (3) continúa pendiente. Los ejemplos delimitan dos versiones que no bastan. Esta nota no resuelve por sí sola nueve, los otros multiplicadores ni la clasificación completa.
