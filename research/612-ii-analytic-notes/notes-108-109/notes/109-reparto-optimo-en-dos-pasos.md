# Erdős 612(ii) · Reparto óptimo entre vecinos en dos pasos

**Ivaj · Nota CIX.** Con asistencia de IA en investigación matemática, programación, prueba formal y exposición. Se parte de las identidades de VI y las restricciones de CV. El contraste con un precio de CVIII se da al final. Esta demostración no usa un inventario de certificados ni presupone los signos de la clasificación computacional.

[Guía](../README.md) · [Auditoría](../AUDIT.md) · [CI](../../notes-21-103/notes/101-tres-precios-en-doce.md) · [CV](../../notes-104-105/notes/105-intervalos-disjuntos-y-niveles.md) · [CVIII](108-precio-de-cinco-capas-y-fase-tres.md)

## Resultado

Para todo $r\ge2$ y $t\ge1$, cada capa de una palabra admisible tiene saldo $v_i=a_i-r u_i$. Una capa de saldo negativo dispone de $-v_i$ para compensar las de saldo positivo adyacentes. Se resuelve exactamente el reparto simultáneo en todo el ciclo, con una fórmula local sin esperar a que una iteración converja. La cantidad mínima que queda sin cubrir, incluso permitiendo reparto fraccionario, es

$$
 \boxed{\sum_i [v_i-[-v_{i-1}]_+-[-v_{i+1}]_+]_+.}                  \tag{1}
$$

Más precisamente, se admiten cantidades no negativas $L_i,R_i$ pedidas por $i$ a sus dos vecinos. Deben cumplir $L_i+R_i\le B_i$ y $R_{i-1}+L_{i+1}\le D_i$, con $B_i,D_i$ definidos en la sección 1. Se minimiza $\sum_i(B_i-L_i-R_i)$. La segunda restricción evita reutilizar capacidad incluso cuando las dos incidencias corresponden a la misma posición. La fórmula construye también la reserva que sobra en cada posición tras un reparto óptimo. Basta mirar dos parejas hacia atrás. Se prueba que suprimir el término $c_{i-2}$ de (3) puede invalidar este reparto para todo $r\ge16$ con $t=9$. La identidad exacta de la sección 3 separa la compensación vecinal ya resuelta del transporte a mayor distancia que queda pendiente.

El argumento se extiende a saldos modificados por diferencias de potencial bajo las desigualdades de la sección 5. Es una condición suficiente. La desigualdad de parejas falla para el precio de CVIII en $(30,9)$, aunque ese precio sirve mediante la propagación de aquella nota. Por tanto el cierre en dos pasos de aquí no contradice su tercera transmisión. **La clasificación analítica completa sigue abierta.**

La reducción previa de Ivaj en [Eventual](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Eventual.lean), [ScalarWord](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/ScalarWord.lean) y [Contacts](https://github.com/Ivaj1/erdos-612-even-case/blob/ed495d04448cb62d0e5d95a28d214faa7f27920d/lean/Odd/Contacts.lean) identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra cíclica deficitaria. Los grafos son finitos, simples, conexos, sin $K_{2r+1}$ y de grado mínimo igual a $d=t(3r-1)$. Se cita esta equivalencia, incluidos `Scalar.width_iff`, `list_iff` y `Word.refute`. Las pruebas nuevas comienzan en la palabra.

## 1. Hipótesis y notación

El periodo $n>0$ es arbitrario. Los índices se toman módulo $n$. Sean $d=(3r-1)t$, $1\le a_i\le2d$, $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$, $m_i=\lceil a_i/u_i\rceil\le2r$. En cada centro se exige
$$
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i .
$$
Hay dos sumandos aunque los vecinos coincidan. Una capa alta tiene $a_i>ru_i$. Las altas no son consecutivas. De los contactos se deduce $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ como en CV. Se mantienen las hipótesis enteras completas para usar la reserva interior de esa nota.

Manteniendo la palabra admisible anterior, se admite cualquier sucesión de enteros de ese mismo período $v_i$ con
$$
 v_i>0\ \Rightarrow\ a_i>ru_i,\qquad u_{i+1}v_i+u_i v_{i+1}\le0.        \tag{2}
$$
El saldo original satisface (2) por la desigualdad de parejas. Es `Spruce.origin`. Se escribe
$$
 B_i=[v_i]_+,\quad D_i=[-v_i]_+,\quad
 A_i=\min(B_i,D_{i-1}+D_{i+1}),\quad E_i=B_i-A_i.
$$
La interpretación de $A_i$ es la máxima demanda que podría pagarse en $i$ si ninguna otra capa reclamara la misma capacidad. La afirmación sustancial es que todos esos máximos se alcanzan simultáneamente.

## 2. Reparto explícito y prueba del corte de la propagación

Definimos
$$
 c_i=[A_i-D_{i-1}]_+,\qquad
 R_i=[A_i-D_{i-1}+c_{i-2}]_+,\qquad L_i=A_i-R_i.                       \tag{3}
$$
Aquí $L_i$ se pide al vecino izquierdo y $R_i$ al derecho. Por construcción $c_i\le D_{i+1}$ y $0\le R_i\le A_i$. Probaremos
$$
 R_i\le D_{i+1},\qquad R_i=[A_i-D_{i-1}+R_{i-2}]_+.                  \tag{4}
$$

**Propagación de una cota.** Consideremos una baja de exceso $h$ y reserva $X$, seguida de una demanda positiva $B$ en una alta de exceso $q$. La siguiente reserva es $Y$ en una capa de exceso $p$. Por (2), $hB\le qX$ y $pB\le qY$. Si llega $0\le a\le X$ con $ha\le bX$, $b\ge0$, y sale una cantidad $0<k\le a-X+B$, entonces
$$
 b+q-h>0,\qquad pk\le(b+q-h)Y.                                       \tag{5}
$$
En efecto $k\le B$. Si $b\ge h$ esto basta. Para $b<h$,
$$
 k\le B-\frac{h-b}{h}X\le\frac{b+q-h}{q}B .
$$
Lean trabaja con productos enteros en `Spruce.fraction` y `push`.

**Dos envíos.** Escribamos los excesos en seis posiciones consecutivas como $(p,q,h,f,g,s)$ y numeremos esas posiciones de cero a cinco. Si $c_1>0$, se aplica (5) con entrada cero y se obtiene $q>p$ y $h c_1\le(q-p)D_2$. Si también $R_3>0$, una segunda aplicación da
$$
 b=q-p+f-h>0,\qquad g R_3\le bD_4.
$$
Los saldos en 1 y 3 son positivos. Por (2) y el contacto original las posiciones 0, 2 y 4 son estrictamente bajas en la palabra original. El lema `Briar.five` da $q+f+1\le p+h+g$, por lo que $b<g$ y $R_3\le D_4$. Si $c_1=0$ entonces $R_3=c_3$, y si $R_3=0$ no hay nada que pagar. Se ha probado la primera afirmación de (4).

**Imposibilidad de un tercer envío consecutivo.** Supongamos $c_1,R_3>0$ y $A_5+R_3>D_4$. Por (5) se tendría $b+s>g$ y otra alta en 5. Por las sumas de ternas y los signos en 0 y 3,
$$
 r(f-p)\le h-q-2.
$$
Si $f\ge p$, esto implica $b=(q-h)+(f-p)\le-2-(r-1)(f-p)\le-2$, imposible. Luego $f<p$. La reserva interior de CV, `Briar.reserve`, dice $h+g\ge q+s+1$. Por tanto
$$
 b+s=q-p+f-h+s\le g-2 .
$$
Contradicción. Concluimos $A_5+R_3\le D_4$ en esta situación. Si $c_1=0$ o $R_3=0$, se cumple $R_3=c_3$. En el caso restante tanto $R_3$ como $c_3\le R_3$ dan salida cero en 5. Esto prueba la segunda afirmación de (4), sin elegir un origen especial del ciclo. Véanse `Spruce.issue`, `relay`, `room`, `fall`, `halt` y `fixed`.

## 3. Reserva y dualidad exactas

La reserva libre en la posición $i$ de este reparto es
$$
 S_i=D_i-R_{i-1}-L_{i+1}=[D_i-R_{i-1}-A_{i+1}]_+\ge0.                \tag{6}
$$
La igualdad se obtiene sustituyendo (4). Así cada demanda recibe precisamente $A_i$ y ningún vecino gasta más de su capacidad. Para cualquier reparto factible, incluso real, los dos límites $L_i+R_i\le B_i$ y $L_i+R_i\le D_{i-1}+D_{i+1}$ dan $L_i+R_i\le A_i$. La construcción entera alcanza todos esos límites simultáneamente y por ello es óptima. La comparación con competidores reales se hace aquí en papel. Para el saldo original se obtiene
$$
 \boxed{(3r-1)\left(rt n-\sum_i a_i\right)=\sum_i E_i-\sum_i S_i.}      \tag{7}
$$
En efecto $\sum_i v_i=\sum_i E_i-\sum_i S_i$ por cancelación de $L_i,R_i$, y $\sum_i u_i=3\sum_i a_i-dn$. `Spruce.spare`, `account`, `window`, `cycle` y `exact` incluyen el término de borde para un intervalo abierto y su cancelación al cerrar.

Una formulación dual es
$$
 \max_{0\le z_i\le1}
 \sum_i\left(z_i B_i-\max(z_{i-1},z_{i+1})D_i\right)=\sum_i E_i .       \tag{8}
$$
La cota superior se sigue multiplicando $A_i=L_i+R_i$ por $z_i$ y usando en cada vecino el mayor peso que le puede corresponder. El máximo se alcanza con $z_i={\bf1}_{E_i>0}$. En efecto $E_i>0$ exige $v_i>0$ y $u_i>u_{i-1}+u_{i+1}$ por (2). No puede ocurrir simultáneamente en $i+1$ ni en $i+2$. Para la segunda exclusión se aplica `HalfCore.apart` a las cinco capas que rodean las dos altas. Así cada demanda seleccionada paga en (8) exactamente sus dos reservas vecinas, sin solapes. `Spruce.tall`, `separate`, `dual` y `optimal` prueban la cota para pesos enteros de 0 a $K$ con lado derecho $K\sum E_i$ y el óptimo para $K=1$. La extensión a pesos reales se deduce del mismo argumento de multiplicación, sin redondear en Lean.

El convenio de los módulos evita restas de naturales. En `Spruce`, `due v i` es $A_{i+1}$, `hole v i` es $E_{i+1}$, `send v i` es $c_{i+1}$, `last v i` es $R_{i+3}$, `first v i` es $L_{i+3}$ y `rest v i` es $S_{i+4}$. En `score` se etiqueta una demanda por la posición inmediatamente anterior y se desplaza la suma de costes una posición.

## 4. Un ejemplo que necesita el segundo paso en nueve

Para cada $r\ge16$, $d=27r-9$, considérese la palabra periódica
$$
 (4r,\ 22r+7,\ r,\ 4r-14,\ 22r+8,\ r+30,\ d,\ d,\ r-8).
$$
Los excesos son
$$
 (8,\ 16,\ 2,\ 3,\ 33,\ 23r+38,\ 28r+21,\ 28r-17,\ 5r-8).
$$
Las últimas cuatro capas tienen conteo uno. Para las cinco iniciales se usan los techos de sus anchuras divididas por $8,16,2,3,33$, respectivamente. Cada par de conteos consecutivos suma a lo sumo $2r$. Esto incluye el cierre de la vuelta y anula todos los cobros de contacto. En Lean, `Spruce.ringBound`, `ringJoin`, `ringRules` y `family` comprueban simbólicamente las sumas, las divisiones enteras y los contactos.

Los primeros cinco saldos originales son $-4r,6r+7,-r,r-14,8-11r$. La deuda descubierta en la segunda capa es $E_1=r+7$. La primera petición a la derecha vale $c_1=r$. La segunda alta tendría $c_3=0$ si olvidase esa petición, pero $R_3=r-14>0$. Se conserva $S_4=10r+6$. Ignorar la primera petición permitiría gastar dos veces capacidad en la posición 2. `Spruce.necessary` prueba estos valores. La palabra tiene superávit total.

## 5. Aplicación condicional a un precio

Tómese un entero $k>0$ y un potencial entero $P$ de dos anchuras. Definimos
$$
 v_i=k(a_i-r u_i)+P(a_{i-1},a_i)-P(a_i,a_{i+1}).
$$
Si (2) vale y para toda alta con $v_i>0$ y $u_i>u_{i-1}+u_{i+1}$ se tiene
$$
                     v_{i-1}+v_i+v_{i+1}\le0,                        \tag{9}
$$
entonces $E_i=0$ en toda posición por `Spruce.tall`. La identidad (7), con factor $k$ en el miembro izquierdo, demuestra la cota deseada. Basta verificar estas hipótesis en todas las ventanas pertinentes. La longitud máxima de la ventana en (9) es cinco. Se permiten $P$ y $k$ dependientes de los parámetros. `Spruce.balanced`, `discharge` y `rule` prueban el criterio condicional, incluido su enlace con `Large.Counter`. La definición `adjusted` desplaza el índice del centro una posición.

La restricción adicional de (2) es real. Para el precio entero $W$ de CVIII se recuperan los saldos $(3r-1)G_i$ usando $k=1$ y $P(a,x)=(3r-1)W(a,x)-r(x-a)$. En $(30,9)$ sobre el camino de CVIII con las anchuras exteriores 381 y 423, las ganancias $G$ son $(0,1,-1,1,-1,1)$ y los excesos $(14,1,15,12,2,8)$. Ya el primer par da $1\cdot0+14\cdot1=14>0$ para las ganancias, o $89\cdot14=1246>0$ para los saldos modificados. El ejemplo se puede cerrar añadiendo $801,801$ a las ocho anchuras del camino. Se comprueba en Python. El guion original usa siete valores del control de CVIII. La [comprobación adicional](../checks/verify_flow.py) vuelve a leer el precio final generado y evalúa el potencial en la palabra cerrada. Este fallo excluye emplear ese precio tal cual en (2). No demuestra la imposibilidad de todos los precios.

## 6. Controles y alcance

Para los periodos del diez de CI se obtuvo lo siguiente con el saldo original. Las dos cantidades centrales se calculan de forma separada y el máximo de (8) se comprueba también por programación dinámica sobre las órbitas del desplazamiento en dos posiciones.

| $r$ | Periodo | $\sum E_i$ | $\sum S_i$ | Déficit de anchura |
|---|---|---|---|---|
| 10 | 101 | 149 | 120 | 1 |
| 11 | 110 | 188 | 156 | 1 |
| 12 | 122 | 196 | 196 | 0 |
| 13 | 192 | 350 | 312 | 1 |
| 14 | 143 | 345 | 304 | 1 |
| 15 | 149 | 363 | 319 | 1 |
| 16 | 79 | 234 | 187 | 1 |

En doce la igualdad $196=196$ es para esa palabra. No implica la desigualdad para todas las demás. En particular, eliminar los excedentes externos al contar las deudas alteraría el resultado incluso en el caso de igualdad.

El argumento para (1)–(8) es uniforme y no usa cálculos por rango. En comparación con el recorte por picos de VI y los niveles de CV se obtiene directamente un reparto simultáneo óptimo de las magnitudes, con una fórmula de alcance fijo, su reserva en cada posición y una caracterización dual. Queda por controlar el transporte de $\sum S_i$ hasta $\sum E_i$ a lo largo del ciclo, o por construir un potencial que cumpla (2) y (9). La reserva vecinal no da por sí sola ese transporte. Las pruebas híbridas de CVIII y las limitaciones de los demás multiplicadores siguen como en el índice.

### Reproducción

Desde `notes-108-109` de la rama analítica, con Lean 4.37.1 y Python 3.10 o posterior con las aserciones activadas, se puede exportar y ejecutar el paquete original.

```sh
python3 verify.py --export 109 nota-109
cd nota-109
sha256sum -c SHA256SUMS
sh reproduce116.sh
```

Se recompilaron en limpio 20 módulos, ocho nuevos. De 43 consultas de axiomas, 42 usan solo `propext`, `Classical.choice` y `Quot.sound` y una solo `propext`. Las pruebas de Lean no dependen de la salida numérica de Python. El guion compara las firmas y axiomas con `audit116.txt` y los controles independientes con `examples116.txt`. Las notas de contexto están enlazadas al principio. La [reproducción conjunta](../README.md) añade un control por flujo máximo.
