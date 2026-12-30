# Erdős 612(ii) · Unión de precios por niveles y coste exacto de contacto

**Ivaj · Nota CXXVI.** Con asistencia de IA en investigación, experimentación, programación, formalización y exposición. Se utilizan las notas C y CXXV.

[Guía y alcance](../README.md) · [Auditoría](../AUDIT.md) · [Manifiesto](../SHA256SUMS)

## 1. Objetivo

Un mismo precio en la banda central de nueve puede ser más cómodo que escoger después del recorrido el punto de máxima desviación. Esta nota da una fórmula para unir las dos familias de precios que intervienen en ese argumento. No se requiere monotonía entre las familias, y los coeficientes pueden cambiar de un nivel a otro. Una segunda fórmula identifica el presupuesto mínimo compatible con las desigualdades de contacto de las dos funciones elegidas.

El principio de unión, el cálculo del presupuesto, los ciclos y los dos ejemplos son teoremas de Lean en `E612.Spruce`. La especialización a nueve se hace en papel con los lemas anteriores de C. Conserva el rango $r\ge2000$ y la aritmética uniforme de aquella nota. No se obtiene un rango nuevo en nueve. La nota CXXV sí mejora el rango de ocho. La clasificación completa sin comprobaciones finitas sigue abierta.

La reducción previa de Ivaj en [Eventual](../../../../lean/Odd/Eventual.lean), [ScalarWord](../../../../lean/Odd/ScalarWord.lean) y [Contacts](../../../../lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 2. Un único precio para caminos con cambios de nivel

Sea $h(S)$ un entero no negativo adscrito a cada estado $S$. Para cada $0\le i\le h(S)$ hay dos cantidades racionales $A_i(S),B_i(S)$. Se imponen las dos condiciones siguientes.

* En el nivel más alto del estado, $A_{h(S)}(S)\le B_{h(S)}(S)$.
* En un paso $S\to T$ de coste $e$, para cada $0\le i\le\min(h(S),h(T))$,
$$
       A_i(T)-A_i(S)\le e,\qquad B_i(T)-B_i(S)\le e.                \tag{1}
$$

Ponemos
$$
 L_i(S)=\min_{0\le j\le i} A_j(S),\qquad
 \boxed{\ P(S)=\max_{0\le i\le h(S)}\min(L_i(S),B_i(S)).\ }         \tag{2}
$$
Entonces $P(T)-P(S)\le e$.

En efecto, sea $i$ un índice que alcanza el máximo en $T$. Si $i\le h(S)$, cada término de la minimización se transporta por (1) y se concluye. Si $i>h(S)$, se elige $j\le h(S)$ con $A_j(S)=L_{h(S)}(S)$. Se tiene
$$
 P(T)\le A_j(T)\le A_j(S)+e=L_{h(S)}(S)+e\le P(S)+e.
$$
La última desigualdad usa la condición de contacto en el nivel más alto. Esto prueba `carry`. En particular la suma de los costes de un ciclo es no negativa, cualquiera que sea el número de cambios de nivel.

La minimización adicional de los $A_j$ importa. Sean dos estados de niveles 0 y 1 con listas comunes $A=(z,3z)$, $B=(z,4z)$, $z>0$. El paso del primero al segundo cumple (1) con coste cero. El máximo de $\min(A_i,B_i)$ aumenta en $2z$, mientras que (2) vale $z$ en ambos. Es `mustCouple`.

### La condición de entrada como un solo corte

Para un presupuesto $W$, en cada estado se tiene
$$
 P\le W\ \Longleftrightarrow\
 \exists j\le h\quad A_j\le W\quad\text{y}\quad B_i\le W\ (0\le i<j). \tag{3}
$$
Si $P\le W$, por el contacto superior se tiene $L_h\le W$. Se toma el primer $j$ con $A_j\le W$. Para $i<j$ se tiene $L_i>W$, así que $B_i\le W$. Recíprocamente, a partir de $j$ basta $L_i\le A_j$. Es `cut`. Equivalentemente
$$
           P=\min_{0\le j\le h}\max\big(\{A_j\}\cup\{B_i:i<j\}\big).
$$
Para pagar una entrada se puede detener la comprobación de los $B_i$ justo antes del primer índice $j$ con $A_j\le W$. Si no existe tal índice, el contacto superior implica $P>W$. La elección se hace por estado. En particular $P\le W$ si todos los $B_i$ son a lo sumo $W$. Si todos los $A_i$ son no negativos, también lo es $P$. Si todos los $A_i$ se anulan, $P=0$.

## 3. El mejor desplazamiento constante para perfiles dados

Sea $d(S)\in\{0,\ldots,n\}$ una abscisa y sea $I(S)$ otra coordenada. Para cada nivel $i$ se dan funciones $M_i,F_i,K_i$ de la abscisa y una constante racional $\theta_i>0$. En un estado de nivel superior $i$ suponemos $I(S)\le K_i(d(S))$. A niveles comunes a los dos extremos, escribimos $x=d(S)$, $y=d(T)$ y pedimos
$$
 M_i(y)-M_i(x)\le\theta_i e,\qquad
 F_i(x)-F_i(y)+I(S)-I(T)\le\theta_i e.                              \tag{4}
$$
Para aligerar la notación omitimos el índice. Tomamos
$$
 Z=\max_{0\le j\le n}(M(j)+F(j)+K(j)),\qquad
 A(S)=\frac{M(x)}{\theta},\qquad
 B(S)=\frac{Z-F(x)-I(S)}{\theta}.                                   \tag{5}
$$
El contacto superior se cumple por sustitución y (4) es exactamente (1). Además $Z$ es el menor desplazamiento que garantiza el contacto en todas las abscisas si $I$ puede alcanzar $K$ en ellas. Si sólo algunas abscisas son realizables, la misma cantidad sigue siendo suficiente. No se afirma que sea óptima entre elecciones distintas de $M,F,K$.

Los lemas `minimal`, `bound`, `transport`, `route`, `closed` y `finish` verifican las fórmulas, incluidos el pago de un camino abierto y la suma sobre un ciclo. Las hipótesis de (4) son locales a cada nivel.

### Coste de sumar máximos separados

Sea $K$ una recta, o cualquier función de la abscisa, y sea $U$ una primitiva discreta con
$$
       \Delta U\ge \max\{\Delta M+\Delta K,-\Delta F\}.
$$
Sumando la primera cota antes de $j$ y la segunda después se obtiene
$$
        Z\le M(0)+K(0)+F(n)+U(n)-U(0).                              \tag{6}
$$
Para un máximo de rectas se puede aplicar (6) a cada una. El lema `dominates` prueba (6). En `exactCap` se aplican las tres rectas concretas de nueve.

La desigualdad puede ser estricta y tener una diferencia arbitrariamente grande. Para $n=2$, $M=(0,0,z)$, $F=(z,0,0)$, $K=0$ y $z>0$, el máximo exacto de (5) es $z$. Toda primitiva en (6) debe crecer al menos $z$ en cada intervalo. El mejor lado derecho de (6) es $2z$. La cota inferior sobre esa diferencia es `strictGain` y la igualdad en (6) como coste mínimo de este procedimiento se alcanza con $U=(0,z,2z)$. Es un ejemplo abstracto, sin afirmación de que este factor ocurra en las palabras del problema.

## 4. Precio de la banda de nueve

Aplicamos (2) a los lemas de [C](../../notes-21-103/notes/100-nueve-desde-2000.md). Damos las unidades enteras para que quede determinado en qué estados se usa una regla y cómo se prorratea el cruce. Los parámetros son $r\ge2000$, $t=9$. Como en C se consideran los estados superiores de anchuras positivas $(x,L)$ con $0\le2(x-L)\le17r$, en la parte del camino que queda dentro de la banda. La entrada en esta parte y su conexión con la palabra se rigen por `Crag.openKey`, `Crag.cut` y `Crag.nine`. Los pasos completos tienen ambos extremos en `Crag.band` y satisfacen [`Bank.Window`](../../notes-21-103/src/B/BankContact.lean), que incluye `Step`, el contacto central y los dos contactos laterales `near`. Las meras desigualdades de parejas no son las hipótesis de esta aplicación.

Fijamos un múltiplo común $u=675\cdot54!$, $\rho=2945ur$ y $n=8500\rho$. El tamaño del múltiplo sirve sólo para definir la fórmula y no se recorre esta malla. Sean
$$
 \begin{aligned}
 B_*&=\left[\min\left(\frac{12}{31}(x-12L-\tfrac{18}{5}r),
             \frac{12}{19}(x-6L-6r+18),x-\tfrac{33}{5}r-1\right)\right]_+,\\
 X&=1000\cdot2945u(x-L),\\
 Y&=1000u\cdot2945(2x+13L+B_*).
 \end{aligned}
$$
Así $X,Y$ son `Burr.Loc` y `Burr.Ht`. Usamos $d(S)=X$ e $I(S)=1000Y$. El entero de desviación es
$$
 \beta(S)=\frac{\max(49000\rho-5X,\ 43000\rho-14X/5,\ 25000\rho)-Y}{1000}.
$$
La integridad resulta de $5\mid2945$, del factor 1000 en ambas coordenadas y de que $2945 B_*$ es entero. En particular $\beta\le49\rho$. Para $0\le i\le63\rho$ escribimos $b_i=49\rho-i$. Un nivel regular $i$ se usa si $\beta(S)\le b_i$. Es la condición `Ness.Floor`. En consecuencia
$$
 h(S)=\min(63\rho+1,\ 49\rho-\beta(S)).
$$
El último índice $63\rho+1$ es un caso aparte.

**Niveles regulares.** Escogemos una vez por nivel una regla de `Rill.verified` para $\rho,b_i$ con $\theta=51$ si $b_i\le3\rho$ y $\theta=37$ en otro caso. La construcción se da en C. La existencia para cada nivel sigue de $\rho\ge10^9$ y $b_i\ge-14\rho$. No se necesita ninguna relación entre las reglas escogidas. En las unidades de (5) se toma
$$
 \begin{aligned}
 M_i(j)&=\operatorname{mass}_i(j)-\operatorname{mass}_i(0),&
 F_i(j)&=\operatorname{fee}_i(j),\\
 K_i(j)&=\max(49000000\rho-5000j,\ 43000000\rho-2800j,\
                         25000000\rho)-1000000 b_i,&
 \theta_i&=1000000\cdot2945u\,\theta .
 \end{aligned}
$$
Cuando $i=h(S)$ es regular, $\beta=b_i$ y $I(S)=K_i(X)$. Para cualquier paso completo de la banda de coste $e=p+q+w-27$, `Ness.move` da (4) en los niveles comunes. En efecto `Ness.Carry` con deuda $-\theta_i e$ es
$$
 -\theta_i e+1000(Y_S-Y_T)\le F_i(X_T)-F_i(X_S),\qquad
 -\theta_i e\le M_i(X_S)-M_i(X_T).
$$
Así se permite todo cambio de signo de $X_T-X_S$. La masa es no decreciente por `Rule.unit`, luego $A_i\ge0$.

**Nivel adicional.** Si $\beta<-14\rho$, ponemos $A_{63\rho+1}=B_{63\rho+1}=0$. Por `Ness.frozen` un paso que parte de tal estado tiene $m=p+q+w-27\ge0$. En concreto una pérdida implicaría $B_*=0$ y $3(x+L)\le25r$, por lo que $7x+8L\le62.5r$, mientras que el nivel adicional obliga a $7x+8L>63r$. De este modo se satisface (1) también en el índice adicional si es común. Se usa (2) directamente con estas dos cantidades nulas, sin imponer la forma (5) al índice adicional.

**Reserva de entrada.** La condición `Rule.whole` entrega tres primitivas de (6), una para cada recta de $K_i$. Por (6) y la normalización de la masa,
$$
 Z_i\le F_i(n)+\operatorname{cap}(\theta)\rho,\qquad
 \operatorname{cap}(51)=40040000,\quad \operatorname{cap}(37)=35480000 .
$$
Si $k$ es el presupuesto doble de `Crag.openKey`, el lema `Ness.ticket` acota esta última cantidad por $F_i(X)+I+\theta_i k/2$ para cada nivel regular disponible. Luego $B_i(S)\le k/2$ en la entrada. La condición $4r\le37k$ cubre el índice adicional. Por (2), $P(S)\le k/2$.

**Cruce fraccionario.** En el cruce final desde $(x,L)$ hasta $(R,z)$ con $z\ge R$, si $m\ge0$ basta terminar antes del paso porque $P\ge0$. Si $m<0$ entonces $s=(x-L)+(z-R)=2q-p-w$ satisface $1\le s\le54$ por las cotas de los excesos. Hasta la diagonal se toma el coste $e=m(x-L)/s$. Usamos $v=u/s$ entero y el estado final
$$
 X'=0,\qquad Y'=15\cdot1000\cdot2945v((z-R)L+(x-L)z).
$$
En la notación de [`Burr.Last`](../../notes-21-103/src/B/BurrEnd.lean) la ordenada es $15$ veces `Last v x L z R`. Su desviación sigue siendo entera. En cada nivel común el último paso es el caso `slice` de `Ness.finalStep`, con deuda $1000000\theta\cdot2945v(x-L)(-m)=-\theta_i e$. Un origen de pérdida no puede tener el índice adicional. En la diagonal las masas normalizadas se anulan, luego $P=0$. Al sumar las transferencias se obtiene
$$
             k/2+\sum_{\text{pasos completos}}m+e\ge0.
$$
Esta es la compensación de la banda en la nota C, ahora con un solo precio de estado. La elección del múltiplo común evita definir el precio en función del cruce final de la trayectoria. No se ha situado fuera de la banda un precio que respete por sí solo todas las reservas de LVII. Sigue interviniendo la reducción de entrada de C.

## 5. Verificación y frontera pendiente

Hay dos mejoras que se pueden ensayar por separado. En (5) se puede usar el máximo exacto de una sola suma de perfiles en vez de la cota (6). Después se puede usar el corte (3) para limitar los niveles de entrada que necesitan la segunda función. Ninguna de estas observaciones da automáticamente mejores constantes en nueve. Para bajar el rango se necesitan estimaciones nuevas de las parejas, la corrección $B_*$ y las reservas antes de entrar, además del cálculo de los perfiles. Tampoco se ha construido con (2) una pareja de familias completa en $(12,10)$. Allí los pasos que salen de la franja de veinte y los huecos largos de CXX siguen requiriendo otras estimaciones.

Desde `notes-125-127`, con Lean 4.37.1, Python 3.10 o posterior y una consola POSIX, ejecutar en un directorio de destino nuevo

~~~sh
set -e
python3 verify.py --export 126 nota-126
cd nota-126
sha256sum --quiet -c SHA256SUMS
sh reproduce133.sh
~~~

Los seis módulos nuevos se recompilaron desde fuentes limpias. Las 35 consultas de axiomas usan `propext`, `Classical.choice` y `Quot.sound`. Los controles separados cubren 298116 pares de listas pequeñas, los ejemplos de presupuesto y el cambio de escala del último paso. La sección 4 enlaza en papel los resultados generales con los lemas de C. El paquete no incluye una nueva compilación de las 482 dependencias de C. Véanse [C](../../notes-21-103/notes/100-nueve-desde-2000.md) y [CXXV](125-ocho-precio-de-altura.md).
