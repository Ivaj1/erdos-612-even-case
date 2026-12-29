# Erdős 612(ii) · Un criterio por excursiones maximales y una reserva óptima en una frontera crítica

**Ivaj · Nota LX.** Investigación, experimentación, formalización y redacción con asistencia de IA. Se usaron búsquedas exploratorias de caminos para encontrar ejemplos. El criterio y las cotas son simbólicos. La clasificación computacional v30 es independiente y no se usa en la demostración.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 60`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 60 --export nota-60` y entre en `nota-60`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.
>
> **Actualización de LXI.** La implicación de LX es condicional. [Fork.broken](../src/B/BeamPath.lean) refuta su hipótesis `Link.OpenCase` en rango 32. La [sección 7 de LXI](061-reparto-variable.md) calcula un superávit de anchura de 871 para ese periodo de 157 capas.

## 1. Resultado principal

Sean $r\ge16$, $d=27r-9$. Consideremos enteros positivos $a_i,u_i$ de periodo común $n>0$ con
$$
 u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad
 a_i/u_i+a_{i+1}/u_{i+1}\le 2r.
$$
Se admite que dos posiciones vecinas coincidan módulo $n$. Los contactos de la reducción original exigen $k_i=\lceil a_i/u_i\rceil\le2r$ y
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-k_i)u_j]_+\le k_i u_i,\qquad [v]_+=\max(0,v).
$$
Implican la condición de pareja por `HalfCore.fromChecks`. En los ejemplos se comprueban también esos contactos y $a_i\le2d$.

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Un corte $X_i=(a_{i+1},a_i)$ tiene diferencia $D_i=a_{i+1}-a_i$. La nueva marca es
$$
 (A,B)=X_i,\qquad M_i\ \Longleftrightarrow\quad
 A+B\le14r-9,\quad 2A+B\le d,\quad A+2B\le d. \tag{1}
$$
Se entienden las tres desigualdades conjuntamente. La marca antigua $2(A+B)<d$ implica la nueva. En las notas XXI y XLIII se usaba una región próxima con desigualdades estrictas y otras reservas.

Para las anchuras $L,x,y,z,R$ que empiezan en $i$, sean $p,q,w$ los excesos en $x,y,z$. El paso va de $X_i=(x,L)$ a $X_{i+3}=(R,z)$. Escribimos
$$
 m=p+q+w-27,\quad c_i=rm+9-q,\quad \delta_i=D_{i+3}-D_i=p+w-2q.
$$
Sea $C(i,k)=\sum_{j=0}^{k-1}c_{i+3j}$. Una excursión abierta maximal de $k$ pasos tiene $M_i,\ldots,M_{i+3k}$ a distancia tres, y faltan las marcas en $i-3$ e $i+3k+3$. Las posiciones se interpretan cíclicamente. Así $k<n$. Un tramo sin salida se comprueba en $n$ pasos, aunque recorra varias veces una órbita más corta.

**Teorema.** Para obtener $\sum_i a_i\ge9rn$ basta demostrar en las excursiones abiertas maximales con $C(i,k)<0$ que
$$
 \boxed{\mathcal R(X_i)+C(i,k)+\mathcal R(X_{i+3k}^{*})\ge0,}
 \qquad (A,B)^*=(B,A). \tag{2}
$$
La reserva $\mathcal R$ se define en las secciones 4 a 6. Es suficiente considerar
$$
 0<31(3r-1)k<(15r+4)(D_i-D_{i+3k})\le(15r+4)(27r-12). \tag{3}
$$
**Todas las órbitas cerradas quedan pagadas**, cualquiera que sea la mezcla de ternas. El criterio (2) es necesario y suficiente para la existencia de un precio periódico por posición con las condiciones de entrada y salida de esta nota. Para el problema original es una condición suficiente.

La prueba en Lean incluye el empalme por posiciones, el reparto entre dos excursiones competidoras, la construcción del precio y la implicación desde los contactos. Los teoremas principales son `Link.globalEquivalence`, `Link.loop`, `Link.span`, `Link.meanOpen` y `Link.nineOpen`. **Queda por probar (2) en general.** La hipótesis aparece como `OpenCase`. Un ejemplo de rango 32 muestra por qué mejorar las constantes de la reserva antigua por sí solo no puede cerrar la prueba.

## 2. Una desigualdad afín óptima para el recorrido

Si $M_i$ entonces $y=d+p-x-L>13r$. Escribiendo $J=2rq-y$, las parejas dan $qx\le pJ$, $qz\le wJ$. Por tanto $q\ge7$ y $q(d+q-y)\le(p+w)J$. Para $q=7,\ldots,13$ se deduce respectivamente
$$
 p+w\ge99,\ 38,\ 26,\ 21,\ 18,\ 16,\ 15.
$$
En efecto, se sustituye el entero anterior a cada límite en el lado derecho. La diferencia del lado izquierdo y el derecho es creciente en $y$ y ya positiva en $13r+1$. Para $q\ge14$ basta $p+w\ge2$. En todos los casos
$$
 \boxed{9m-5\delta_i=4(p+w)+19q-243\ge31.} \tag{4}
$$
La identidad $3c_i=(3r-1)m+\delta_i$ y la suma telescópica dan
$$
 27C(i,k)\ge31(3r-1)k+(15r+4)(D_{i+3k}-D_i).
$$
En particular $27C(i,n)\ge31(3r-1)n$ si no hay salida. Si hay pérdida, (3) se sigue de $2|D_j|\le d-3$ en los dos extremos. Para $k=0$ la suma vacía no puede ser negativa.

No se mejora el término independiente $31/9$ en una desigualdad universal de la forma $m\ge b+s(R-x)+t(z-L)$. En rango $203$, con $d=5472$, se toman los periodos de siete anchuras
$$
 (1,14,5458,14,1,d,d),\quad
 (1410,1423,2650,1409,1423,d,d)
$$
y el reflejado del segundo. Tienen contactos completos. En las ventanas iniciales las ternas de valores $(R-x,z-L,m)$ son $(-13,13,-11),(0,-1,4),(1,0,4)$. Las tres desigualdades resultantes implican $b\le31/9$, con igualdad solo para $s=5/9$, $t=-5/9$. No se afirma que estos tres movimientos se concatenen arbitrariamente. Los periodos se verifican en `ShortWord`, `LongWord` y `OtherWord`.

## 3. Cómo se reparte la energía

Escribimos $e=1/r$, $X=x/r$, $Y=y/r$, $Z=z/r$, $D=d/r$, $\rho=2(1+e)e$. Para una anchura $x$ de exceso $p$ definimos
$$
 g_x=1-X/p,\quad T(x,p;y)=pg_x^2+(2(X+Y)-D)g_x,\quad U(x,p)=2(1+e)(p-X).
$$
Sean $E(x,y)=T(x,p;y)+T(y,q;x)$ y $S_i=a_i+a_{i+1}$. Se cumplen
$$
 T(x,p;L)+T(x,p;y)=U(x,p),\qquad
 U(x,p)+U(y,q)+U(z,w)=\rho c_i.
$$
La condición de pareja dice $g_x+g_y\ge0$, así que $E(x,y)\ge0$ cuando $2(x+y)\ge d$. En el periodo la suma de las energías de las aristas vale
$$
 2(1+e)(3-e)\left(\sum_i a_i-9rn\right).
$$

Dos marcas de (1) distan al menos tres. Para marcas adyacentes, $S_i+S_{i+1}=d+u_{i+1}+a_{i+1}$ contradice $2S_i\le d+a_{i+1}$ y $2S_{i+1}\le d+a_{i+1}$. A distancia dos, $S_i+S_{i+2}\ge d+1+\max(a_i,a_{i+3})$ contradice $2S_i\le d+a_i$, $2S_{i+2}\le d+a_{i+3}$.

Si los dos cortes del paso están marcados se carga $\rho c_i$. En una entrada, con solo el segundo marcado, se carga
$$
 J_\alpha=\alpha E(x,y)+T(y,q;z)+U(z,w).
$$
En una salida se aplica la misma regla por reflexión con fracción $\beta$. Si no hay marcas se carga cero. Para la arista de índice $i+3$ las posibles reclamaciones son las dos mitades orientadas de su propia marca, la arista completa por una marca a distancia uno, o fracciones por marcas a distancia dos. Si la arista está marcada se usan exactamente sus dos términos. Si es vecina de una marca no compiten las reclamaciones por una fracción en el otro lado, salvo que esa marca se encuentre exactamente a distancia tres de la primera, caso en que se carga una sola arista completa en el paso doble. Las restantes aristas tienen energía no negativa. Las reglas precisas son
$$
 \alpha_i\le1,\quad\beta_i\le1,\quad
 M_{i+1}\land M_{i+5}\ \Longrightarrow\ \alpha_{i+2}+\beta_{i+1}\le1.
$$
Aquí $\alpha_i,\beta_i$ corresponden al paso que empieza en $i$. `Bridge.share` y `Bridge.meanFlex` prueban el reparto para marcas periódicas cualesquiera separadas al menos tres posiciones y que incluyan la marca antigua.

Usaremos la elección
$$
 l(x)=\begin{cases}1&x\le13r,\\1/2&x>13r,\end{cases}
 \qquad \alpha_i=l(x),\quad \beta_i=l(z). \tag{5}
$$
En caso de competencia $M_{i+1}$ fuerza $a_{i+3}>13r$ y $M_{i+5}$ fuerza $a_{i+4}>13r$. Ambas fracciones valen $1/2$. En una entrada $2(x+y)\ge d$ por $x+y=d+q-z$ y $2z\le d$. Por tanto $J_{l(x)}\ge J_{1/2}$.

## 4. La reserva interior

Damos las fórmulas para $2(A+B)<d$, en la orientación $(A,B)=(R,z)$ de entrada. Tomamos $H=d/2-A-B$, $Z=B/r$, $U_0=(d+1-A-B)/r$ y $K=U_0(D-3Z)$. Las tres reservas anteriores de LVII–LIX son
$$
 \frac{r-1}{10}[H-23/2+[Z-2]_+]_+,\quad
 \frac{r-1}{14}[H-14Z]_+,\quad
 \frac{r-1}{4}[H+2-81/5+4e]_+ .
$$
Añadimos
$$
 \frac{r-1}{4}[H+5+4e-3D/5-(6+4e)Z]_+ \tag{6}
$$
y, para los dos valores de $P$ de abajo,
$$
 \frac{r-1}{4}
 \left[\min_{j\in\mathbb Z,\ j\ge6}\{\max(P,27-j)+3j+K/j\}
       +4(1+e)-2D-(2+e)U_0-4eZ\right]_+. \tag{7}
$$
Los parámetros son
$$
 \begin{aligned}
 P_0&=\lceil d/2\rceil+1-A-B,\\
 P_1&=\min(14r-7-A-B,\ 27r-25-2A-B,\ \lfloor(27r-A-2B)/2\rfloor).
 \end{aligned}
$$
La reserva $\mathcal R(A,B)$ es el máximo de las seis cantidades. El mínimo de (7) se alcanza en el primer $j\ge6$ con
$$
 K\le b_j j(j+1),\qquad b_j=2\text{ si }j<27-P,\quad b_j=3\text{ en otro caso}.
$$
En efecto, las diferencias consecutivas son $b_j-K/(j(j+1))$. Basta llegar a $j=19$ pues $K\le729$. La prueba de (6) y (7) con $P_0$ es común a $t=7,8,9$ con $d=t(3r-1)$ y $3t$ en lugar de $27$ en la parte variable del mínimo. La mejora $P_1$ usa (1) para nueve.

**Justificación.** En una entrada interior el primer corte carece de la marca antigua. Así $p\ge H+1$, $q\ge6$ y $p+q+w\ge28$ por `Harbor.enough`. Con $Y=y/r=U_0+(w-1)e$, la desigualdad de LVII `Harbor.estimate` equivale a
$$
 2J_{1/2}\ge p+3q+(D-3Z)Y/q+4w(1+e)-2D-(2+e)Y-4eZ. \tag{8}
$$
También $J_{1/2}\ge0$. Para (6) usamos $Y/q\le2$ y
$$
 3q+DY/q+(w-1)/7\ge (2+e)Y+7D/5 .
$$
La última desigualdad, demostrada en LIX y verificada en `Water.rootAll`, sigue de $(33Y/16+7D/5)^2\le12DY$ para $D/2\le Y\le D$ y de $Y-D\le(w-1)e$ si $Y>D$. Como $\rho(r-1)/4=(1-e^2)/2$, queda (6).

Para (7) se separa $p+w-1$ en (8). El coeficiente restante de $w-1$ es
$$
 3+4e-(2+e)e+(D-3Z)e/q\ge0,
$$
usando $q\ge6$, $Z\le27$, $e\le1/16$. Basta entonces acotar $p+w-1$ por abajo. Es al menos $27-q$ y al menos $P_0$. Además, al faltar (1) en $(x,L)=(A+q-w,B+p-q)$,
$$
 p+w-1\ge P_1-[q-19]_+ .
$$
En efecto se incumple una de las tres desigualdades. Si $q\le19$ basta la comparación directa. Si $q>19$,
$$
 3(q-19)+K/q-K/19\ge q-19
$$
porque $K\le729<2\cdot19\cdot20$. Así se puede evaluar (7) en 19 sin perder la nueva garantía. Esta prueba es `Bridge.upgrade`, `Bridge.improve` y `Bridge.payment9`.

## 5. Las entradas exteriores nunca restan

Supongamos $2(A+B)\ge d$ con (1). Usamos $H_q=1-Y/q$, $b=1-Z/w$ y $\lambda=(2(A+B)-d)/r\ge0$. Tenemos $Y>13$, $2(y+z)\ge d$, $2(x+y)\ge d$. En particular,
$$
 J_{1/2}\ge T(y,q;z)+U(z,w)
 =qH_q^2+2wb^2+\lambda b+(2Y+2Z-D)(H_q+b). \tag{9}
$$
El último producto es no negativo por la pareja. Si $b\ge0$ hemos terminado.

Para $b<0$, sean $v=z-rw\ge1$, $b=-v/(rw)$, $h=qr-y$ y $L_0=2(A+B)-d$. Por la pareja $qv\le wh$. Así $w\le13$ por la cota de la suma, $q\ge14$ y $h\ge2$. Se tiene
$$
 h+2v\ge L_0\quad\text{o bien}\quad q=14,\quad w\ge12,\quad 2L_0\le5h .
$$
En efecto $L_0\le r-9$, $2h=L_0+(2q-27)r+9-2w$. Para $q\ge15$ o $w\le11$ se cumple la primera alternativa. Para $q=14$, $w\le13$ da $L_0\le2h+1$, suficiente por $h\ge2$.

En el primer caso $H_q\ge-b$ y $qH_q-2wb\ge\lambda$. En el segundo $2\lambda\le5qH_q$ y $qH_q^2+2wb^2\ge-(5/2)qH_q b$ al completar el cuadrado con $4H_q+5b$. En ambos se sigue $J_{1/2}\ge0$. El cálculo se formaliza en `Bridge.exterior`, `Bridge.protect` y `Bridge.outer`.

## 6. Una fórmula dirigida para el sector exterior con $B\le r$

Si $2(A+B)\ge d$ y $B>r$ fijamos $\mathcal R=0$. Si $B\le r$, para cada $j=7,\ldots,19$ escribimos
$$
 x_j=A+j-1,\quad y_0=d+1-A-B,\quad Y_j=2rj-y_0.
$$
Se omiten los $j$ con $jB>Y_j$. Para los restantes sea $p_j=\lceil j x_j/Y_j\rceil$. Usando la notación de (5), sea
$$
 L_j=J_{l(x_j)}(x_j,y_0,B;p_j,j,1).
$$
Entonces la reserva es
$$
 \mathcal R(A,B)=\rho^{-1}\left[\min\left(\{2,(2-Z)^2\}\cup\{L_j\}\right)\right]_+. \tag{10}
$$
Son a lo sumo trece evaluaciones, independientes de $r$ y del periodo. No se necesita optimizar sobre anchuras.

En efecto $b\ge0$, de modo que (9) da $J_{l(x)}\ge qH_q^2+2wb^2$. Si $w\ge2$, el segundo sumando vale al menos $(2-Z)^2$. Si $w=1$ y $q\ge20$, $Y\le27/2$ y el primero es al menos $5q/9-2Y/3\ge2$ por $(3H_q-1)^2\ge0$. Queda $w=1$, $7\le q\le19$. La pareja de la derecha impone $qB\le Y_q$, la de la izquierda $p\ge p_q$. El único término variable en $p$ es un múltiplo no negativo de
$$
 T(x,p;y)=p-X+(X+2Y-D)(1-X/p).
$$
Es creciente porque $X+2Y-D=(y+q-z)/r\ge0$. Esto prueba (10). El teorema `Bridge.offer` da en todos los casos $\rho\mathcal R(R,z)\le J_{l(x)}$. La función `Bridge.bank` almacena $\rho\mathcal R$.

## 7. Precio global sin perder los superávits intermedios

Sea $W_i=\mathcal R(X_i)$ y $V_i=\mathcal R(X_i^*)$. Buscamos un precio $f_i$ periódico con
$$
 \begin{aligned}
 M_i\land M_{i+3}&\ \Longrightarrow\ f_i-f_{i+3}\le c_i,\\
 M_i\land\neg M_{i+3}&\ \Longrightarrow\ f_i\le V_i,\\
 \neg M_i\land M_{i+3}&\ \Longrightarrow\ -W_{i+3}\le f_{i+3}.
 \end{aligned}
$$
No se recorta el precio en un corte interior. La existencia de $f$ implica (2) por suma, y también $C(i,n)\ge0$ en las órbitas cerradas. Recíprocamente definimos
$$
 R_0(i)=V_i,\qquad
 R_{k+1}(i)=
 \begin{cases}
 c_i+R_k(i+3)& M_i\land M_{i+3},\\
 V_i&\text{en otro caso},
 \end{cases}
 \qquad
 f_i=\frac1n\sum_{j=0}^{n-1}R_{n+j}(i).
$$
Si hay una interrupción en los primeros $n$ pasos, entonces $R_{2n}(i)=R_n(i)$. En una órbita sin interrupción $R_{2n}(i)=C(i,n)+R_n(i)$ por periodicidad. Por ello, para dos marcas a distancia tres,
$$
 f_i-f_{i+3}=c_i-\frac{R_{2n}(i)-R_n(i)}n\le c_i.
$$
En una salida, $f_i=V_i$. Desde una entrada se encuentra la primera salida en menos de $n$ pasos, porque de lo contrario se volvería a marcar la posición sin marca que precedió a la entrada. En ese caso $f_i=C(i,k)+V_{i+3k}$ en el corte de entrada, y (2) da la tercera desigualdad. Esta construcción es `Link.make`.

Extendemos $\rho f_i$ por cero fuera de las marcas. En cada paso la diferencia con el precio tres lugares después se paga con la carga de la sección 3 por las secciones 4 a 6. Incluso al haber solo una marca, se usa la cota en la orientación correcta. La suma de diferencias es cero por periodicidad. Así la energía total es no negativa. Esta prueba admite cualquier número de excursiones, sin prescribir la posición de los déficits dentro de ellas.

## 8. Ejemplos que separan las condiciones

Todos los periodos se dan completos en los módulos de nombre terminado en `Word`. El coste de la tabla es $C(i,k)$ en unidades de $c$ y el superávit del periodo es $\sum a_i-9rn$. Este último siempre es positivo. Los ejemplos distinguen métodos de pago y no refutan la clasificación.

| Módulo | $r$ | Periodo | Superávit | Pasos | Coste |
|---|---:|---:|---:|---:|---:|
| Spray | 18 | 82 | 458 | 26 | $-38$ |
| Pilot | 25 | 112 | 659 | 36 | $-16$ |
| Break | 32 | 151 | 861 | 47 | $-87$ |
| Rim | 32 | 157 | 869 | 49 | $-33$ |
| Loan | 32 | 157 | 873 | 49 | $-33$ |

En las dos primeras filas se prueba la imposibilidad de precios acotados en **cada** corte por las reservas anteriores con marca antigua. En la primera, los extremos orientados son $(218,3)$ y $(220,3)$. El saldo de las tres primeras reservas tomadas en máximo es $-151/42$. Añadir (6) lo eleva a $361/135$. En la segunda ambos extremos orientados son $(301,18)$. El saldo de las cuatro primeras es $-64/25$. Al añadir (7) con $P_0$ pasa a $3236/625$. Los cambios de signo se refieren a los extremos.

En la tercera fila hay una obstrucción más fuerte. Con la marca antigua las entradas son, por reflexión, la misma ventana $(23,405,440,24,392)$ de excesos $(13,14,1)$. **Incluso el cargo exacto** $J_{1/2}/\rho=35583/2002$ da
$$
 2\cdot35583/2002-87=-51504/1001.
$$
Por telescopado no hay precio, ni siquiera dependiente de la posición, que pague ese tramo con esos cargos. Con la marca (1) también entra el corte $(405,23)$ y se incorporan dos pasos de coste 27 cada uno.

Las filas cuarta y quinta prolongan la palabra con distintas entradas. La de la cuarta es $(22,418,428,23,405)$ con $(13,14,1)$. Las dos medias reservas exactas dejan $13525/3003$. En la quinta, $(26,416,428,23,405)$ tiene $(15,12,1)$. Las medias reservas dejan $-389/330$, pero (5) da $2141/165$ al tomar la arista completa. De hecho, la fórmula (10) prueba para **todas** las entradas admisibles a este corte
$$
 \mathcal R(405,23)=207595/12012,\qquad
 2\mathcal R(405,23)-33=9397/6006>0 .
$$
La garantía es exacta para la regla (5). En el periodo
$$
 (24,417,428,23,405,855,855)
$$
con excesos interiores $(14,13,1)$ hay igualdad, como verifica `Match.exactEntry`. La igualdad es para la fracción de energía asignada por (5), sin afirmar optimalidad sobre otras reglas de reparto.

## 9. Reproducción y límites

El paquete contiene 45 módulos nuevos y 16 dependencias. Las 152 consultas de axiomas en los módulos nuevos solo usan `propext`, `Classical.choice` y, en 130 casos, `Quot.sound`. El control en Python vuelve a calcular las anchuras auxiliares, contactos, costes y garantías de los ejemplos desde las listas de anchuras iniciales. Comprueba también el periodo de la nota XVII para $r=500,t=10$ de longitud 2620 y déficit cuatro. La prueba de nueve utiliza explícitamente $d=27r-9$.

Se requieren Lean 4.37.1 y Python 3 con aserciones activas. En la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce67.sh
```

La auditoría no necesita Mathlib, los certificados de v30 ni búsquedas sobre rangos. El punto abierto en nueve es la compensación de las excursiones de (2) y (3), incluidos los contactos enteros cuando las parejas no bastan. La equivalencia global se refiere a la existencia del precio especificado, no a una caracterización necesaria de la cota de diámetro. Tampoco se han cubierto aquí los demás multiplicadores pendientes ni la excepción positiva de rango 12 y multiplicador 10.
