# Erdős 612(ii) · La orientación de los extremos y los enlaces con huecos

**Ivaj · Decimonovena nota analítica · Borrador para revisión.** Investigación y verificación asistidas por IA. Se usan las notas XI y XVIII. El fichero adjunto incluye la nota XVIII y los módulos de los que depende la prueba.

## 1. Resultado

En $t=9,\ r\ge16$ se obtiene una condición necesaria de déficit que depende únicamente de las diferencias orientadas de anchura en los extremos de los enlaces con huecos. Si hay déficit, hay $b\ge1$ enlaces de este tipo, y
$$
 \boxed{3W\ge 7c(r)b+21,\qquad
 c(r)=\max\left(0,\min\left(\left\lfloor\frac{r-11}{7}\right\rfloor,
                     \left\lfloor\frac{2r-52}{7}\right\rfloor\right)\right).}\tag{1}
$$
Se define $W$ en la sección 2. Además se recupera parte de la pérdida debida al uso de la constante uniforme de la nota XVIII. Por último, se construye una familia infinita de palabras admisibles con un solo rojo que impide convertir la condición necesaria de aquella nota en una exclusión universal. Para esa familia la nueva desigualdad descarta el déficit. El caso general de (1) sigue pendiente.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 2. Medir un ciclo sin volver a pagar sus extremos

Fijamos $N=r-1$, $d=27r-9$. Para $a_i$ enteros positivos de periodo $n>0$, sean $u_i=a_{i-1}+a_i+a_{i+1}-d>0$, $k_i=\lceil a_i/u_i\rceil$. Las condiciones de contacto son
$$
 k_i\le 2r,\qquad a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i.
$$
Usamos $[v]_+=\max(0,v)$. Escribimos $E=\sum_{i=0}^{n-1}a_i-9rn$. El saldo $J$ del intervalo de cortes $i\to j$ es la suma de $u_s-9$ sobre $i<s\le j$ tras desenrollar el periodo. En una vuelta $J=3E$.

Un corte $X=(A,B)=(a_{i+1},a_i)$ está marcado si $A+B+9<14r$ y $A+B+\max(A,B)<d$. Ponemos $X^*=(B,A)$. Un paso entre marcas a distancia tres tiene datos $(p,q,w)=(u_{i+1},u_{i+2},u_{i+3})$, saldo $m=p+q+w-27$ y es rojo si $m<0$. Un hueco es la distancia entre dos marcas consecutivas cuando excede de tres.

Se retienen todos los rojos en orden cíclico. Desde el final de cada rojo hasta el principio del siguiente se recorre un enlace, que puede ser vacío. Denotamos por $\mathcal H$ la colección de enlaces con algún hueco, contando multiplicidad, incluido el de cierre si corresponde. Ponemos
$$
 b=|\mathcal H|,\qquad w_+(A,B)=[A-B]_+,\qquad
 W=\sum_{(X\to Y)\in\mathcal H}\big(w_+(X^*)+w_+(Y)\big).
$$
Solo se invierte el extremo inicial de cada enlace. Por `Loop.circuit`, si $E<0$ existen rojos y $b>0$.

De la nota XVIII tomamos $P(A,B)=G(A)-G(B)$, con $G$ creciente en sentido amplio, cóncava, de pendiente entre $0$ y $3/7$. Cada paso marcado satisface $J\ge\Delta P=P(Y)-P(X)$. Se aplica a todos los rojos y a los enlaces fuera de $\mathcal H$, sumando paso por paso. En los enlaces de $\mathcal H$ la nota XI da
$$
 J\ \ge\ B_0(X^*)+B_0(Y)\ \ge\
 2\left[\frac{\min(r+56,2r+15)}{14}-\frac{21}{4}\right]_+.
$$
Aquí $B_0$ es `Loop.feeAt` dividido por $42700$. El último miembro, redondeado hacia arriba por la integridad de $J$, es $c(r)$. Por antisimetría,
$$
 \Delta P=P(Y)+P(X^*)\le\frac37\big(w_+(Y)+w_+(X^*)\big).
$$
Al sumar $7(J-\Delta P)$ una sola vez sobre cada pieza, incluso si hay numerosos huecos en un enlace, el potencial se cancela y queda
$$
 21E\ge 7c(r)b-3W.\tag{2}
$$
Si $E<0$, entonces $E\le-1$, que da (1). La prueba funciona con enlaces de todas las longitudes y cualquier distribución de los pasos de coste no negativo.

## 3. Recuperación por extremo

En la nota XVIII se considera el superávit $\Sigma$ obtenido al sumar $J-\Delta P$ en rojos y enlaces sin huecos y $J-B_0(X^*)-B_0(Y)$ en los enlaces con huecos. Tomemos
$$
 h=\frac{3N}{10}+\frac{11}{2},\qquad L=2h,\qquad
 C(A,B)=\min\left(\frac37[A-B]_+,\ 
 \frac{50159N}{63000}-\frac{\min(72B,44B+13N,100N)}{200}\right).
$$
Por la cota de pendiente y las cotas de altura y de minoración de la nota XVIII se tiene $P(T)\le C(T)$. En los extremos $T=X^*,Y$ adyacentes a rojos, la nota XVIII prueba también $D(T)=P(T)-B_0(T)\le h$. Juntas dan
$$
 D(T)+F(T)\le h,\qquad F(T)=[h+B_0(T)-C(T)]_+.
$$
En efecto, si el corchete es positivo la suma vale $h+P(T)-C(T)$ y en otro caso vale $D(T)$. Resulta
$$
 0\le\Sigma\le\Sigma^+=\Sigma+\sum_{\mathcal H}\big(F(X^*)+F(Y)\big)
 \le 3E+Lb. \tag{3}
$$
Para la última desigualdad se suma sobre la partición anterior, pues en un enlace de $\mathcal H$ la diferencia entre su contribución a $\Sigma^+$ y $J-\Delta P$ es $(D+F)(X^*)+(D+F)(Y)$. Por tanto $\Sigma^+>Lb-3$ excluye el déficit. No se usan los mismos ingresos en dos enlaces diferentes.

## 4. Por qué el umbral sin corrección no basta

Para cada entero $M\ge1$ sea $r=1000M$. Se construye una palabra de $5022M-2$ capas. Empezamos por la letra $B=54M$ y el estado $(x,B)=(13473M-4,54M)$. Se tiene $2x+B=d+1$. Cada instrucción $(p,q,w)$ añade las tres letras
$$
 x,\quad y=d+p-x-B,\quad z=B+q-p
$$
y sustituye el estado por $(R,z)=(x+w-q,z)$. Ejecutamos en orden las siguientes series. Cada fila indica el número de repeticiones y los tres datos.

```text
348M       13  14  1
 20M       11  15  1
 85M-1     12  14  1
 18M       11  15  1
 90M       10  15  2
 95M        9  15  3
 90M        8  15  4
 61M        7  15  5
 30M        6  15  6
```

Tras $837M-1$ pasos el estado es $Y=(3132M+9,3132M-2)$. Se ejecuta $(5,16,5)$, que lo envía a $Y^*$. A continuación se reflejan las series en orden inverso, con $(w,q,p)$ en lugar de $(p,q,w)$. La última letra es $13473M-4$, y la siguiente vuelve a ser la letra inicial $54M$. La terna de centro en la letra inicial tiene exceso $1$. Las demás tienen los excesos indicados por las instrucciones, por sustitución en la recurrencia. Equivalentemente, se escribe la primera mitad hasta incluir el centro $y$ del paso $(5,16,5)$ y se añade en orden inverso la misma lista sin sus dos extremos.

### Contactos y marcas

En la primera mitad $x$ disminuye y $B$ aumenta hasta $Y$. Se tiene $x>B>0$ y $x+B$ no crece porque $p\ge w$. Así $x+B\le13527M-4<14r-9$ y $y>0$. Las otras anchuras son positivas por simetría.

Para certificar los contactos basta que dos techos adyacentes sumen a lo sumo $2r$. Dentro de cada instrucción bastan las dos desigualdades
$$
 \begin{aligned}
 (q-p)x-pB&\le p((2q-27)r+9-p-q)+q,\\
 (q-w)z-wR&\le w((2q-27)r+9-w-q)+q.
 \end{aligned}\tag{4}
$$
La primera se escribe $q(x+p-1)+py\le2rpq$, de modo que $\lceil x/p\rceil+y/q\le2r$. Al tomar techo se obtiene la afirmación para la primera pareja. La segunda se obtiene por reflexión. Basta comprobar la primera al principio de cada serie y la segunda al final, pues $q>p,w$ y los estados son monótonos. Para las uniones entre series y dentro de ellas usamos $10x\le11rp,\ 10z\le9rw$. Las cotas para los techos son enteras porque $10\mid r$. La letra inicial satisface $54M\le9r/10$ con exceso uno. En el paso central vale incluso $10x\le9r\cdot5$, y la otra mitad se deduce por reflexión.

Para reproducir las sustituciones en (4) se puede usar `slopes` en `controls20.py`. En una serie de longitud $s$ se evalúan $s$, los dos márgenes de (4) y $11rp-10x,\ 9rw-10z$, con $(R,z)=(x-s(q-w),B+s(q-p))$ al final de la serie. Se añaden los dos márgenes centrales independientes. Las 47 expresiones son afines en $M$ por la recurrencia. El mínimo en $M=1$ es 13 y el mínimo de los coeficientes de $M$ es 18. La evaluación en 1 y 2 determina esas funciones afines y certifica la afirmación para todo $M\ge1$.

Tras el primer paso $2x+B$ ha bajado en 25. En cada paso de las series cambia en $3w-27-m<0$. Luego todos los cortes de la progresión posterior al primer paso están marcados hasta $Y$, y también sus reflejos. Las marcas distan al menos tres. En el único intervalo de longitud siete que rodea la letra inicial, los dos candidatos restantes tienen $2\max(A,B)+\min(A,B)=d+1$. Por tanto las marcas son exactamente los índices $3,6,\ldots,n-4$, numerando desde cero. El único rojo es el central en $2511M-3$.

### Comparación de los dos criterios

El saldo de toda la palabra es $-8+2(348M)-1=696M-9$, de modo que $E=232M-3>0$. El único enlace pertenece a $\mathcal H$ y tiene $X^*=Y$. De aquí $b=1$ y $W=22$. Así $3W=66<7c(r)+21$ y (1) descarta cualquier déficit sin calcular los ingresos interiores.

Sin embargo, el criterio suficiente $\Sigma>L-3$ de la nota XVIII falla para todos estos periodos. En efecto,
$$
 \Sigma=696M-9+2(P(Y)-B_0(Y))
 \le696M-9+2\left(\frac{33}{7}-\frac{1000M+56}{14}+\frac{21}{4}\right)
 <600M+\frac{37}{5}=L-3.
$$
En cambio $P(Y)\ge0$ y $C(Y)\le33/7$, luego
$$
 \Sigma^+\ge696M-9+L-\frac{66}{7}>L-3.
$$
Para $M=1$ se obtiene $\Sigma=1279048/2331<3037/5<30070849/23310=\Sigma^+$. La familia refuta la universalidad de una condición suficiente. Todas estas palabras satisfacen la cota buscada.

## 5. Lo que aún falta

En el control de 982 capas y $r=200$ de la nota IX el umbral vale $637/5$ y $\Sigma^+=40411597/250740$ lo supera. Si solo se abona al enlace la suma de las reservas de extremo redondeada por la fase módulo tres de la nota XI, el límite inferior que queda para $\Sigma^+$ es $30632737/250740$, inferior al umbral. Por tanto los extremos orientados, junto con ese redondeo, todavía pueden perder información decisiva del interior.

Para obtener una demostración general por este camino habría que justificar, a partir de los contactos y la geometría de los enlaces,
$$
 \sum_{\text{rojos y enlaces sin huecos}}(J-\Delta P)
 +\sum_{\mathcal H}(J-B_0(X^*)-B_0(Y))
 \ \ge\ \sum_{\mathcal H}(D(X^*)+D(Y)).
$$
Por telescopado la diferencia es $3E$. Esta identidad precisa qué falta probar. No da por sí sola una cota inferior. Queda abierto el caso en que (1) y $\Sigma^+\le Lb-3$ son compatibles con los demás límites conocidos. Tampoco se deduce una clasificación de los otros multiplicadores.

## 6. Comprobación

La prueba en Lean de (1) y (2) está en `ArcSkew.lean`, en particular `E612.Slice.angle` y `widthForced`. La de (3) está en `ArcCap.lean` y `ArcRefined.lean`, incluidos `forcedPlus` y `adequatePlus`. Se usan 89 módulos anteriores y tres nuevos. Las 13 consultas de axiomas solo dan `propext`, `Classical.choice` y `Quot.sound`. La familia de la sección 4 se argumenta en papel y se comprueba con aritmética entera y racional en Python. No se ha formalizado esa construcción en Lean.

Desde el directorio extraído, con Lean 4.37.1 y Python 3

```sh
sha256sum -c SHA256SUMS
sh reproduce20.sh
```

En las líneas de ejemplo el orden es longitud, $E$, $b$, $\Sigma$, $Lb-3$, $\Sigma^+$ y el límite inferior para $\Sigma^+$ al reducir los enlaces con huecos al pago redondeado. Los ejemplos no son hipótesis de la prueba formal.
