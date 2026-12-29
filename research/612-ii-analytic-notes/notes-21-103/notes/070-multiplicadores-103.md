# Erdős 612(ii) · Una construcción uniforme desde 103

**Ivaj · Nota LXX.** Asistencia de IA en investigación, experimentación, programación, verificación y redacción.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 70`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 70 --export nota-70` y entre en `nota-70`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## Resultado

Se demuestra, sin consultar la clasificación computacional ni sus certificados, que
$$
 \boxed{r\ge3,\quad t\ge103\quad\Longrightarrow\quad
 \text{existe una palabra cíclica deficitaria con todos los contactos}.}
$$
La conclusión es negativa para la cota eventual del apartado (ii). El umbral suficiente para todos estos rangos baja de 216 a 103. La construcción se da por fórmulas. Para los rangos pequeños se separan casos lineales en los que $t$ queda libre. El umbral 103 es suficiente y no pretende ser la frontera del problema.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Sean $d=t(3r-1)$, $N$ el periodo y $a_i$ sus anchuras. Se pide
$$
 1\le a_i\le 2d,\qquad u_i=a_{i-1}+a_i+a_{i+1}-d>0,\qquad
 m_i=\lceil a_i/u_i\rceil\le 2r,
$$
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i.
$$
Basta que $S=\sum (u_i-t)=3(\sum a_i-rtN)$ sea negativo. Para $r=3$ se aplica la construcción de periodo 29 de la nota XXIX, que sirve para $t\ge74$. Se incluyen sus fuentes y su prueba en el ensamblaje `Gulf.allLarge`. En adelante $r\ge4$.

## 1. Dos reglas de composición

Un paso $(p,q,w)$ desde $(x,L)$ escribe
$$
 (x,y,z)=(x,d+p-x-L,L+q-p)
$$
y entrega $(x+w-q,z)$. Los excesos respectivos son $p,q,w$. Si
$$
 x\le Kp,\qquad z\le Kw,\qquad y\le(2r-K)q,\qquad 1\le K\le r,
$$
las dos sumas de recuentos en los contactos internos no superan $2r$. Tampoco lo hace el contacto entre pasos sucesivos. Se comprueba aparte la positividad de las anchuras y su cota superior. La prueba `Gulf.step` usa los recuentos enteros, sin añadir una unidad de seguridad por redondeo.

La otra pieza enlaza la última letra $X$ de un tramo con la primera $Z$ del siguiente. Sean $J=d+1-H$, $1\le H\le r$, $P\ge2$ y $k\ge0$. Escribimos una letra $H$ y luego, con $V$ inicialmente igual a $X$, repetimos $k$ veces
$$
 (J-V,V+P-1,H),\qquad V\gets V+P-1 .
$$
Se requiere
$$
 X+Z+k(P-1)=J,\quad J+P-1\le2rP,\quad
 J-X,\ J-Z\le(2r-H)P .
$$
El enlace tiene excesos $1$ seguidos de $k$ copias de $(P,P,1)$. Los recuentos junto a cada $H$ permiten su contacto. Cada pareja de exceso $P$ suma $J+P-1\le2rP$, lo que también garantiza el contacto cuando la suma de techos excede $2r$. Para ambos miembros basta usar $a+[a'-(2r-m)P]_+\le mP$. Las condiciones de extremos, positividad y tamaño se verifican en `Seat.bridge` y en las aplicaciones. El saldo del enlace es $1-t+k(2P+1-3t)$.

## 2. Dos centros de diferentes recuentos, para $4\le r\le15$

Tomamos
$$
 H=1,\quad k=2r-3,\quad P=\left\lceil\frac{d-1}{2r-1}\right\rceil,\quad e=(2r-1)P-d .
$$
Sea $j=3+[r\ge7]+[r\ge12]$ y $l=j+[r\in\{5,6,9,10,11,13,14,15\}]$, donde los corchetes son indicadores. Un centro de laterales $X$ y parámetro $p$ escribe $(X,d+p-X-1,X)$, con excesos $(p,p+X-1,p)$. Para ajustarlo a $j$ clases tomamos $X=jp$. Así la condición central
$$
 d+p-X-1\le(2r-j)(p+X-1)
$$
se reduce a una sola cota inferior sobre $p$. El segundo centro absorbe el resto de anchura, con su propio recuento lateral $l$. Exactamente,
$$
\begin{aligned}
 p&=\left\lceil\frac{d+2r-j-1}{j(2r-j)+2r-1}\right\rceil,\quad X=jp,\quad Z=d-k(P-1)-X,\\
 w&=\max\left(\left\lceil Z/l\right\rceil,
 \left\lceil\frac{d+2r-l-1-(2r-l+1)Z}{2r-l-1}\right\rceil\right).
\end{aligned}
$$
Se concatena el primer centro, el enlace $X\to Z$, el centro $(Z,d+w-Z-1,Z)$ y el enlace $Z\to X$. El periodo tiene $8+6k$ letras y
$$
 S/3=p+w+2t-2P+e+2r-3 .
$$
Los límites de las anchuras y la negatividad de esta última expresión son desigualdades lineales enteras en $t$ con divisores constantes al fijar $r$. Los doce casos se verifican en `GulfSmall.lean` después de sustituir las fórmulas. Para $r=13,15$ se separan valores de $2P-3t$ y para $r=13$ también se usan los cortes $t=110$ y $p=32$. No se recorre una lista de multiplicadores. En $(4,102)$ la misma fórmula produce $S=0$. En $(4,103)$ produce $S=-6$.

## 3. Dos tramos reflejados, para $r\ge16$

A partir de la idea de la nota L, ajustamos el ahorro usando el resto exacto. Tomamos $n=2$ hasta $r=30$, y después $n=\max(3,\lfloor r/11\rfloor)$. Ponemos
$$
\begin{aligned}
 P&=\left\lceil\frac d{2r-1}\right\rceil,\qquad e=(2r-1)P-d,\qquad
 H=1+(3(2r-4n-e-3)\bmod4),\\
 C&=(2r-4n-e-3H)/2,\quad D=nP+C/2,\quad k=2r-1-4n,\\
 F&=\left\lfloor\frac{2r+e-H}{4n}\right\rfloor,\quad
 b=P-t-F,\quad p=\left\lfloor\frac{4b+1}3\right\rfloor,\qquad w=2b-p .
\end{aligned}
$$
Se tiene $1\le H\le4$ y $C$ par. Sean $K=10$ en $r=16$, $K=11$ en $17\le r\le19$ y $K=6n$ en los demás casos. Elegimos $j$ por
$$
 j=\begin{cases}
 \lfloor C/(2n)\rfloor & r\le21\text{ o }r\in\{31,32\},\\
 -3 &22\le r\le30,\\
 -2 &r\ge33 .
 \end{cases}
$$
Partiendo de $(X,H)$, con $X=2D+H$, se dan $n$ pasos $(p,b+v,w)$. Los primeros $n-1$ incrementos $v$ valen $P+j$ y el último es $D-(n-1)(P+j)$. Todos son al menos $P+j$ pues $2nj\le C$. Al finalizar se obtiene el corte de coordenadas iguales $H+D-n(p-b)$. Se añade la lista inversa de las letras ya escritas y se cierra con el enlace $X\to X$. El periodo tiene $6n+3k+1$ letras.

La ecuación de cierre y el signo son identidades directas con estos redondeos,
$$
 2X+k(P-1)=d+1-H,\qquad
 2S/3=2r+e-H-4n(F+1)<0 .
$$
En particular, no se presupone que una construcción válida para un multiplicador siga siendo válida para el siguiente.

Para aplicar la regla de los pasos basta verificar
$$
\begin{aligned}
 H+2nP+C&\le Kp,\\
 2H+2nP+C-2n(p-b)&\le2Kw,\\
 d+p-2H-2nP-C+2(n-1)(p-b)&\le(2r-K)(b+P+j).
\end{aligned}\tag{1}
$$
La primera coordenada de los cortes baja y la segunda sube, pues $P+j\ge p-b\ge0$. La suma baja $2(p-b)$ en cada paso, de modo que la anchura central es máxima al final. Esto explica los tres extremos en (1). Los pasos completos y la reflexión se prueban en `GulfRamp`, `GulfArm` y `GulfSeal`. Para $16\le r\le21$ y $r=31,32$ se sustituyen las constantes en (1) y se comprueba aritmética lineal con $t$ libre en `GulfMid`. Para $r=16$ se distinguen los valores de $F$ a uno y otro lado de 6, los de $2P-3t$ alrededor de 5 y los de $H$.

## 4. Argumento uniforme para (1) cuando $11n\le r$

Aquí $r\le15n$ y además $r\le14n$ o $r\le43$. Se tiene
$$
 0\le e\le2r-2,\quad 0\le F\le14,\quad
 (2r-1)(2P-3t)=t+2e,\qquad P\ge155 .
$$
En particular $2P-3t\ge1$. Si $F\ge11$ la cota sube a 2. Si $F=14$ sube a 4. En efecto $4nF\le2r+e-H$ implica $e\ge4nF-2r+1$ y, para $F=14$, también $r>14n$, luego $r\le43$. Aplicando estas cotas a la identidad anterior se obtienen las dos mejoras. Si $F\ge12$ entonces $r\ge12n$.

Por $3p\ge4b-1$ resulta
$$
 3p-P\ge3P-4t-4F-1\ge14-F .
$$
Para la última comparación se separan $F\le12$, $F=13$ y $F=14$ usando los tres límites de $2P-3t$. Además
$$
 C+2H\le 2r-2n-2nF\le 2n(14-F),\qquad 6w+p-b\ge3p.
$$
Estas comparaciones dan los dos límites laterales de (1) con $K=6n$.

Para el centro, la diferencia entre el lado derecho y el izquierdo de (1) es
$$
 Q=P-w+n(-4P+18b-2p+16j)+e+C+2H+2(r-11n)(b+j).
$$
Afirmamos que
$$
 n(-4P+18b-2p-32)+e+C+2H+2(r-11n)(b-3)\ge0. \tag{2}
$$
Siempre $e+C+2H=(2r-4n+e+H)/2\ge9n$. Usando $3p\le4b+1$, $b=P-t-F$ y las cotas de $2P-3t$ se tienen las siguientes desigualdades enteras, formalizadas en `Gulf.pay`.

* Con $F\le10$ se cumple $-4P+18b-2p-32+9\ge0$.
* Con $F=11$ vale $e+C+2H\ge20n$ por la definición de $F$ y $-4P+18b-2p-32+20\ge0$.
* Con $F\ge12$ se usa $r\ge12n$ y $-4P+18b-2p-32+9+2(b-3)\ge0$.

Esto prueba (2). Para $j=-2$ implica $Q\ge P-w>0$. Para $j=-3$ se tiene $n=2$ y basta $P-w\ge32$, inmediato de $w\le b\le P-t$. Por último, $C\ge-2n-5$ garantiza $2nj\le C$ en ambos casos. Las condiciones restantes de tamaño y del enlace se deducen de $8n\le r$, $P\ge155$ y los límites de $C,H,e$ en `Gulf.finish`. Con esto queda probado el resultado anunciado.

## 5. Alcance y reproducción

La conclusión `E612.Gulf.allLarge` tiene hipótesis $3\le r$ y $103\le t$ sobre enteros y concluye `E612.Large.Counter r t`. La prueba formal verifica la existencia, periodicidad, contactos y déficit de la palabra. Las longitudes indicadas se leen de la construcción. El paso a los grafos usa la equivalencia previa citada al principio.

El paquete incluye 11 módulos nuevos, 24 dependencias y las notas XXIX y L para contexto. Se recompilaron los 35 módulos desde fuentes. Las 39 consultas de axiomas dan solamente `propext`, `Classical.choice` y `Quot.sound`. Los ejemplos de `controls77.py` verifican directamente la palabra, sin intervenir en la demostración. Desde la carpeta extraída, con Lean 4.37.1 y Python 3 con las aserciones habilitadas, ejecutar

```sh
sha256sum -c SHA256SUMS
sh reproduce77.sh
```

El resultado reduce el intervalo de multiplicadores pendiente para una prueba analítica completa. No resuelve el signo de nueve sin comparaciones auxiliares, los demás rangos positivos abiertos en la vía analítica ni las excepciones de diez. Tampoco sustituye las construcciones negativas para multiplicadores pequeños de las notas previas.
