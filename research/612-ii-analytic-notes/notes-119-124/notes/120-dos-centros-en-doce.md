# Erdős 612(ii) · Dos centros en doce con diez

**Ivaj · Nota CXX.** Asistencia de IA en investigación matemática, programación, comprobación y exposición. Las fuentes incluyen el desarrollo de CXVII. La construcción se inspira en la doble franja de CXIX y en el residuo de CI. El argumento no usa los datos de clasificación de v30 ni las verificaciones híbridas de CVIII.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Resultados

Para $(r,t)=(12,10)$, $d=350$, una palabra admisible $a$ de periodo $N>0$ cumple $\sum_{i=0}^{N-1}a_i\ge120N$ en cada uno de los casos siguientes.

* Una progresión de paso tres tiene todas sus anchuras $\le20$. Basta recorrer $N$ pasos, con $N+1$ posiciones contando el inicio. Por ejemplo, repetir $(20,172,173)$ no deja ninguna anchura $\le5$.
* **Cada ventana de ocho anchuras contiene una de valor a lo sumo cinco.** Se consideran todos los inicios, incluido el paso por el final del periodo. En CXVII se sabía para ventanas de cuatro.

Se pueden combinar condiciones más flexibles. Si existen marcas, entendidas aquí como anchuras $\le5$, se permiten las siguientes distancias entre marcas consecutivas en cualquier orden.

1. Toda distancia de uno a ocho.
2. Distancia $3k$ si las $k+1$ anchuras de la progresión que empieza y acaba en las marcas son a lo sumo veinte.
3. Distancia $3k+2$ si $k\le7$ o si la suma de los excesos en las $k+1$ posiciones a distancia $1,4,\ldots,3k+1$ del inicio es al menos $10(k+1)$.
4. Cualquier otro hueco con cuenta redondeada no negativa para una misma fase a lo largo de la vuelta. La cuenta se define en la sección 6.

Los tres primeros casos se demuestran mediante desigualdades uniformes. El cuarto permite conservar los tramos conocidos de igualdad al intercalarlos con los anteriores. La positividad universal de todas las cuentas redondeadas no está demostrada. Los teoremas sobre palabras son `Hazel.align`, `eight` y `mixed`.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

Se supone $1\le a_i\le700$, $u_i=a_{i-1}+a_i+a_{i+1}-350\ge1$, $k_i=\lceil a_i/u_i\rceil\le24$ y
$$
                 a_i+\sum_{j=i\pm1}[a_j-(24-k_i)u_j]_+\le k_i u_i .
$$
Las posiciones son periódicas y se cuentan ambos vecinos con multiplicidad. Por `Ash.pair` se tiene $a_i u_{i+1}+a_{i+1}u_i\le24u_i u_{i+1}$. `Hazel.setup` deriva estos datos de `Ivy.Input`, incluido $a_i\le24u_i$.

## 2. Una franja hasta veinte

En las anchuras $x,a,b,y,z$ ponemos $u,p,q,v$ para los cuatro primeros excesos, $h=5-x,\ g=5-y$. Entonces
$$
 a+b=345+q+g,\qquad h-g=q-p,\qquad z=a+v-q.
$$
Usaremos
$$
 \begin{aligned}
 \phi(a,h)&=[a-h]_+^2-a^2,\qquad C(h,u)=1890(u-1){\bf1}_{h<0},\\
 P(h,a,u)&=11040a-27\phi(a,h)+405h-C(h,u),\\
 Z(x)&=132480+30912(120-x),\\
 V(x,a,u)&=\min\big(Z(x),\max(132480,P(5-x,a,u))\big).
 \end{aligned}
$$
Aquí el descuento se activa **estrictamente** después de la anchura cinco. La proporción $11040/30912=5/14$ conserva el precio de fase en la frontera.

**Rotación.** Si $x,y\le20$, entonces
$$
               V(x,a,u)\le30912(q-10)+V(y,z,v).                     \tag{1}
$$

Demostramos primero (1) con $P$ sin límites. Para $-15\le h,g\le4$ el error al quitar el truncamiento del incremento de $\phi$ es a lo sumo $8(v-1)$, pues $[h-a]_+\le4$ y $[h-a]_+-[g-z]_+\le v-1$. Con $\mathcal S=24pq-qa-pb\ge0$,
$$
 (g^2-2zg)-(h^2-2ah)=46p(q-15)-2vg-(h-g)^2-2\mathcal S .
$$
El margen de salida menos entrada, en unidades de 27, queda acotado por abajo por
$$
 46(16-p)(q-15)+15(p-q)-30+300(v-1)+70(u-1){\bf1}_{h<0}.           \tag{2}
$$
En efecto $2vg\ge-30v$ y $11040/27-8-30-70>300$. Esto es `compare`.

Para $q<15,\ p\ge16$ se usa $(p-16)(15-q)\ge0$ y $p-q\ge2$. Para $q>15,\ p\le15$ basta $(15-p)(q-16)\ge0$ al expandir (2). Las dos formas de la pareja interior son
$$
 a(q-p)\le p(23(q-15)-g),\qquad b(p-q)\le q(23(p-15)-h).
$$
Si $p,q\le14$ los dos lados derechos son negativos, imposible. Si $q<15$ y $p=15$, sea $j=15-q$. Entonces $h<0$ y la pareja de la izquierda, junto con la de $x,a$, da
$$
                 (5-h)j\le u(j-g).
$$
Como $j-g=-h$, se deduce $u\ge j+1$. Esto paga los $31j+30$ necesarios en (2). Si $q=15$ y $p<15$, sea $j=15-p$. La pareja de la derecha, junto con la de $b,y$, da $g\le0$ y $(5-g)j\le v(-g)$. Por tanto $v\ge j+1$. Véanse `below`, `edgeLeft` y `edgeRight`.

Para $q=15$ y $p\ge15$ se usa la identidad completa cuando $g\ge0$, sin sustituir $2vg$ por una cantidad negativa. Cuando $g<0$, también $h<0$, y $\phi(z,g)\le\phi(z,h)$, con $\phi(z,h)-\phi(a,h)=-2h(v-q)\le30(v-1)$. La misma comparación sirve para $p\ge q\ge16$ si $h<0$. Si $p\ge q\ge16$ y $h\ge0$, se usa $\phi(z,g)-\phi(a,h)\le8(q-1)$. En el caso $q\ge p\ge16$ se utiliza la identidad
$$
\begin{aligned}
736(q-15)-((g^2-2zg)-(h^2-2ah))={}&2(368(p-15)-(p-1)h)\\
 &+2b(h-g)+2(v-1)g+(h-g)(44-h-g).
\end{aligned}
$$
El último término absorbe $15(q-p)$ porque $h+g\le8$. El primero es positivo, el segundo no negativo y el tercero al menos $-30(v-1)$. Son `middle`, `highLeft`, `highRight` y `rotate`.

Para los límites se tiene
$$
 10230a-12150-1890(u-1)\le P(h,a,u)\le11256a+1620.
$$
Si $q<10$, $b\le24q$ y $z=a+v-q$ implican que el precio de llegada más $30912(q-10)$ alcanza el mínimo de entrada. Si $p<10$, $a\le24p$ da que el precio de entrada cabe bajo $Z(y)+30912(q-10)=Z(x)+30912(p-10)$. Para $q,p\ge10$ se comparan directamente los mínimos y los techos respectivamente. Esto demuestra `clip`. Definimos finalmente
$$
 L_i=30912\sum_{m=1}^i(a_m-120),\qquad B_i=L_i+V(a_i,a_{i+1},u_i).
$$
Como $L_{i+3}-L_i=30912(u_{i+2}-10)$, (1) implica $B_i\le B_{i+3}$. Su iteración prueba la primera afirmación del enunciado por tres vueltas.

## 3. Dos centros en un hueco de siete

Se escriben las nueve anchuras, con excesos debajo de las seis interiores,
$$
\begin{array}{ccccccccc}
 x&a&Y&b&c&Z'&z&y&f\\
  &p&q&s&u&v&w&&
\end{array}
$$
donde $x,y\le5$. Ponemos $Q=q+v$. Las identidades son
$$
 b=x+q-p,\quad c=a+s-q,\quad z=b+v-u,\quad y=c+w-v,\quad f\ge351-y-z.
$$
Se quiere $B_i\le B_{i+7}$. En unidades de 2208 el cambio de $L$ es $14(Q-20)+14(y-120)$.

**Una cota conjunta.** Para $Q\le47$ afirmamos
$$
 \boxed{4Q+5(p+s+u+w)\ge210.}                                    \tag{3}
$$
La demostración utiliza las dos parejas de cada centro. Para el primero, con $A=a+b$,
$$
 qa\le p(A+23q-350),\quad qb\le s(A+23q-350),\quad
 qA\le(p+s)(A+23q-350).
$$
El segundo tiene las mismas condiciones con $c+z,v,u,w$. Las cuatro anchuras son a lo sumo 51, por las identidades de los extremos y la positividad de los excesos. El factor $A+23q-350$ es positivo, luego $q\ge11$. Si $q\le13$, este factor es a lo sumo $a$ y a lo sumo $b$, por lo que $p,s\ge q$. Para $q\le15$ la suma $p+s$ es al menos 16. En efecto, si fuera a lo sumo quince, tendríamos $(15-q)A\ge15(350-23q)$, imposible con $A\le102$. Así
$$
 9q+5p\ge131,\quad 9q+5s\ge131,\qquad
            q\le15\Longrightarrow4q+5(p+s)\ge124.                 \tag{4}
$$

Si falla (3), $5(a+z-x-y)\ge14Q-209$ por integridad. Por $z=b+v-u$,
$$
            5A\ge14q+9v-194\ge14q-95.
$$
Se gana hasta $5A\ge14q-50$ si $v\ge16$. Lo mismo vale al intercambiar los centros. Para $q\ge16$ esto implica
$$
 \begin{array}{lll}
 5A\ge14q-95 &\Longrightarrow&4q+5(p+s)\ge86,\\
 5A\ge14q-50 &\Longrightarrow&4q+5(p+s)\ge105 .
 \end{array}
$$
Para comprobarlo, si $4q+5(p+s)\le t_0$ y $5A\ge14q-c_0$ se necesitaría
$$
 (9q-t_0)(14q-c_0)-5(t_0-4q)(23q-350)\le0.
$$
En $(t_0,c_0)=(85,95),(104,50)$ los polinomios son
$$
 586q^2-18820q+156825,\qquad586q^2-20866q+187200 .
$$
Sus discriminantes son negativos. Si ambos centros superan quince se alcanza $105+105$. Si sólo uno lo supera se alcanza $124+86$ y si ambos son menores o iguales a quince basta (4). Se contradice la supuesta violación de (3). Véanse `easier`, `more`, `both` y `pairCut`.

**Paso a las anchuras.** Sea $d_0=14(Q-20)$. Si $Q\le47$, (3) y (4) dan
$$
 d_0\ge0,\quad 5(a-y),5(z-x)\le d_0+18,\qquad
                   5(a+z-x-y)\le d_0+70.                           \tag{5}
$$
Para $48\le Q\le75$ estas mismas cotas son inmediatas de $a-y,z-x\le Q-2$. En todo este intervalo de aplicación se tiene $a\le80,\ f\ge260$. Las correcciones de (1) en los extremos $h=5-x,g=5-y$ satisfacen
$$
 P(h,a,u_i)\le11040a+4800h,\qquad
 P(g,f,u_{i+7})\ge11040f+13248g .
$$
Al comparar las dos cantidades brutas se usa $f\ge351-y-z$. En unidades de 2208 el margen queda acotado por abajo por
$$
 d_0+70-5(a+z-x-y)+(5-4800/2208)h+2g.
$$
Es no negativo por (5). Desde el mínimo inicial hasta la cantidad bruta final basta
$d_0+35-5(z-x)+5h-3g\ge0$.
Desde la cantidad bruta inicial hasta el techo final basta
$d_0+35-5(a-y)+5g-4800h/2208\ge0$.
También el mínimo contra el techo es inmediato. Para $Q>75$ bastan
$$
 V(x,a,u_i)\le\max(132480,11256a+1620),\qquad
 V(y,f,u_{i+7})\ge\min(Z(y),11040f)
$$
y $a-y,z-x\le Q-2$. Así se obtiene el pago de la distancia siete en `arrival`, `faster` y `seven`.

Para cuatro hay un solo centro y $d_0=14(q-10)$. Si $q\le47$, (4) en ese centro da (5) con los nuevos datos. Para $q\ge48$ se usa `faster` con $Q=q+10$. Para uno, $x,y\le5$ y $f\ge351-x-y$ implican $V(x,y,u_i)=132480$ y $V(y,f,u_{i+1})\ge Z(y)$. Estas pruebas son `four` y `one`.

## 4. Distancia seis

En las anchuras $x,a,b,z,c,B,y,f$ escribimos $p,q,u,s,v,v_0$ para los excesos de $a,b,z,c,B,y$. Si $z\le20$, basta aplicar dos veces (1). Si $z\ge21$, usamos
$$
 z=x+q-p,\quad c=a+u-q,\quad y=z+v-s,\quad f=c+v_0-v .
$$
Con $Q=q+v$ se tiene
$$
 Q\ge18,\quad a\le24(Q-v-16-(5-x)),\quad a-f\le Q-2,\quad f\ge346-24v. \tag{6}
$$
Para la última, basta considerar $v<15$. La pareja $c,B$ da $(s-v)c\ge s(350-y-23v)$ y $s-v=z-y>0$. Por tanto $c\ge345-23v$.

Con $h=5-x$ se puede utilizar
$$
 V(x,a,u_i)\le\min\{Z(x),\max(132480,11040a+19305h)\}.
$$
Para $a\le350$ se obtiene con $-27\phi(a,h)\le54ah$. Para $a>350$ basta el techo. En la llegada se usa el mínimo $132480$ y $\min(Z(y),11040f)$. Estas cotas y (6) dan
$$
                 V(x,a,u_i)\le30912(Q-20)+V(y,f,v_0).
$$
Detallamos la aritmética. Contra el techo final sirven ambos techos si $Q\ge24$, y para $18\le Q<24$ se usa $a\le24(Q-17)$. El mínimo inicial está cubierto si $Q\ge20$. Para $Q\le19$ basta $f\ge346-24(Q-17)$. Para los demás términos se necesita
$$
 11040\min(Q-2,24Q-730-24h)+19305h\le30912(Q-20).
$$
Hasta $Q=31$ basta la segunda expresión del mínimo. En 32 se usa la primera si $h=0$ y la segunda si $h\ge1$. En 33 se usa la primera para $h\le2$ y la segunda para $h\ge3$. Desde 34 basta la primera con $h\le4$. Son `baseLow`, `endpoint` y `outer`.

## 5. Distancias $3k+2$

Pongamos $m=k+1$, $p=\sum_{l=0}^k u_{i+3l+1}$, $x=a_i,\ y=a_{i+3k+2}$ y $a,f$ sus anchuras siguientes. Se tiene
$$
 L_{i+3k+2}-L_i=30912(120-x+p-10m).
$$
Si $p\ge10m$ bastan el techo inicial y el mínimo final. Si $m\le8$ y $p<10m$, existe un entero $1\le b\le9$ tal que
$$
                    mb\le p,\qquad x+a\le f+p-m+24b.                \tag{7}
$$
Se puede elegir el menor de los $m$ excesos. La anchura en esa posición no supera $24b$. Para acotar la anchura inmediatamente anterior se retrocede desde $f$ en pasos de tres. Se gasta en cada paso a lo sumo el exceso de la suma correspondiente menos uno. Para llegar hasta $x+a$ se continúa retrocediendo con las sumas de dos anchuras consecutivas. Se gasta a lo sumo lo mismo por paso. Los dos presupuestos son disjuntos. Esta inducción es `slide`.

Veamos el pago. Como $(8-m)(9-b)\ge0$, (7) da $9m+8b\le p+72$. De $b\le9$, $f\le700$, $1\le x\le5$ y estas cotas se deduce
$$
 \max(132480,11256a+1620)
 \le30912(120-x+p-10m)+11040f .
$$
En efecto $11256a-11040f\le216f+11256(p-m+24b-x)$, y al comparar se puede usar $p\ge9m-72+8b$. Contra el techo de llegada basta $120-x+p-10m\ge y-x$ porque $p\ge m$ y $m\le8$. Esto demuestra `taxEnd` y `skip`. Se cubren en particular las distancias dos, cinco y ocho. Con las secciones anteriores quedan justificadas las tres primeras reglas del enunciado.

## 6. Fase común y comprobaciones

Para todo entero $l$ usamos
$$
           T_i(l)=\left\lfloor\frac{B_i+2208(l-865)}{30912}\right\rfloor .
$$
La cuenta redondeada de $i$ a $j$ es $T_j(l)-T_i(l)$. Las tres primeras reglas garantizan su signo para toda fase, al probar la comparación antes de redondear. La cuarta regla exige su signo directamente para la fase elegida. En una vuelta
$$
         T_{i+N}(l)-T_i(l)=\sum_{j=0}^{N-1}a_j-120N .
$$
Se suma entre marcas sucesivas. Son `segment`, `paths`, `stretch`, `mixed` y `eight`.

En una marca de cinco con anchura siguiente $12\le a\le334$ no se activa ningún recorte y el término de precio redondeado, separado del acumulado, es exactamente
$$
          \left\lfloor\frac{5(a-173)+l}{14}\right\rfloor .
$$
Para $l=3,10$ se recuperan las dos igualdades de CI y CXVII, verificadas de nuevo en `phase` y `tie`. En la palabra de 122 capas, los dos huecos de distancia 16 y 28, con sucesoras $62\to284$ y $102\to244$, tienen cambios de $B$ de $8832$ y $-8832$ respectivamente. Con ambas fases las cuentas son cero. Todos los demás huecos tienen distancia tres. En particular un argumento que exigiera el signo del precio bruto en cada tramo largo fallaría incluso en este ejemplo de igualdad. La verificación concreta en `controls127.py` comprueba los contactos y las cuentas a partir de la palabra de CI. El mismo programa verifica los ejemplos de déficit uno en los rangos $10,11,13,14,15,16$ para $t=10$ sin aplicarles las desigualdades de doce.

**Qué falta.** Queda el caso de palabras sin marcas que también salen de la franja de veinte. Cuando hay marcas queda, en particular, el pago conjunto de los huecos de $3k$ que abandonan la franja para $k\ge3$, los de $3k+1$ con $k\ge3$ y los de $3k+2$ con $k\ge8$ y suma lateral pequeña. El cuarto criterio no prueba que todos esos pagos sean posibles. CVIII mantiene su prueba híbrida. No se ha deducido la clasificación analítica completa ni una propiedad de monotonía en el multiplicador.

## 7. Reproducción

Con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, desde `notes-119-124` ejecutar

~~~sh
set -e
python3 verify.py --export 120 nota-120
cd nota-120
sha256sum --quiet -c SHA256SUMS
sh reproduce127.sh
~~~

El paquete contiene 91 módulos de prueba, 13 nuevos en `E612.Hazel`. La compilación desde fuentes en un directorio temporal comprueba las 52 consultas de axiomas de `audit127.txt`. Sólo intervienen `propext`, `Classical.choice` y `Quot.sound`. Las cuentas de ejemplos van por separado en `controls127.py`. El código no requiere certificados ni una compilación previa de esas notas.
