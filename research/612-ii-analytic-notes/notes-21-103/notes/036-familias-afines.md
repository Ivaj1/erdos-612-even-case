# Erdős 612(ii) · Cinco familias afines de periodos deficitarios

**Ivaj · Nota XXXVI.** Asistencia de IA en la investigación, el texto y la formalización. La búsqueda de direcciones usó experimentos de optimización. La prueba usa únicamente los datos explícitos de cinco fórmulas, aritmética entera e interpolación. Las familias no se deducen por monotonía. No se consultan los certificados de la v30.

> [Catálogo](../CATALOG.md) · [Alcance y verificación](../README.md). Desde `notes-21-103` ejecute `python3 verify.py 36`. Para usar los comandos locales del texto, ejecute primero `python3 verify.py 36 --export nota-36` y entre en `nota-36`. Los rangos descritos son los de esta nota. Las notas siguientes pueden ampliarlos.

## 1. Resultado

Para todo $r\ge4600$ y todo $12\le t\le215$, enteros, existe una palabra cíclica de periodo $N>0$ con $d=t(3r-1)$,
$$
\begin{gathered}
 1\le a_i\le 2d,\quad u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\quad
 m_i=\lceil a_i/u_i\rceil\le 2r,\\
 a_i+\sum_{j=i\pm1}[a_j-(2r-m_i)u_j]_+\le m_i u_i,\qquad
 \boxed{\sum_i a_i<rtN}.
\end{gathered}
$$
Este enunciado es `E612.Rays.lines`, con la interfaz `Large.Counter`. En combinación con XVII, XXXV y XXVIII–XXIX se obtiene el mismo resultado para **todo $t\ge10$ y $r\ge4600$**. La unión consta por separado en `RayUnion.lean`. Según la equivalencia de Ivaj citada en XXX, una palabra así refuta la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ en los grafos de la pregunta. Se parte de las condiciones escalares y se cita la reducción de grafos. El argumento no establece los signos positivos de $t=8,9$ ni clasifica todos los rangos menores.

## 2. Parámetros

Tomamos la familia correspondiente a la clase de $t$ módulo cuatro si es par o módulo seis si es impar. Ponemos $K$ igual al límite superior de $s$. Cada fila da una dirección
$$
 (p_i,q_i,w_i)=(p_0,q_0,w_0)+s(p',q',w')
$$
y una pendiente acumulada $c_i$. Definimos $P=\lceil3t/2\rceil$ y $W=P-1$. Los recuentos son
$$
 C_0=0,\qquad C_i=\left\lfloor(c_i r+500)/1000\right\rfloor,\qquad n_i=C_i-C_{i-1}
$$
salvo que para $t$ impar se resta $H+4s$ a $n_1$. La elección de $H$ se especifica a continuación.

**$t=12+4s$, $0\le s\le 50$.**

| $(p_0,q_0,w_0)$ | $(p',q',w')$ | $c_i$ |
|---|---|---:|
| $(15,19,1)$ | $(6,6,1)$ | 94 |
| $(11,20,2)$ | $(4,7,1)$ | 148 |
| $(8,21,3)$ | $(3,7,1)$ | 196 |
| $(7,21,4)$ | $(3,7,1)$ | 219 |
| $(6,21,5)$ | $(2,7,2)$ | 253 |

**$t=13+6s$, $0\le s\le 33$.**

| $(p_0,q_0,w_0)$ | $(p',q',w')$ | $c_i$ |
|---|---|---:|
| $(19,20,1)$ | $(9,9,0)$ | 420 |
| $(16,21,1)$ | $(9,9,1)$ | 452 |
| $(17,20,2)$ | $(9,9,1)$ | 555 |
| $(12,22,2)$ | $(8,10,1)$ | 580 |
| $(13,21,3)$ | $(7,10,1)$ | 612 |
| $(11,22,3)$ | $(5,10,1)$ | 635 |
| $(10,22,4)$ | $(5,10,2)$ | 674 |
| $(9,22,5)$ | $(4,10,2)$ | 716 |
| $(6,25,4)$ | $(3,11,2)$ | 725 |
| $(6,24,5)$ | $(3,10,3)$ | 743 |
| $(6,23,6)$ | $(4,10,3)$ | 755 |

**$t=14+4s$, $0\le s\le 50$.**

| $(p_0,q_0,w_0)$ | $(p',q',w')$ | $c_i$ |
|---|---|---:|
| $(17,22,1)$ | $(6,6,1)$ | 60 |
| $(13,23,2)$ | $(4,7,1)$ | 105 |
| $(9,25,3)$ | $(3,7,1)$ | 151 |
| $(8,25,5)$ | $(2,7,1)$ | 175 |
| $(7,25,6)$ | $(2,7,2)$ | 204 |

**$t=15+6s$, $0\le s\le 33$.**

| $(p_0,q_0,w_0)$ | $(p',q',w')$ | $c_i$ |
|---|---|---:|
| $(22,23,1)$ | $(9,9,0)$ | 469 |
| $(18,24,2)$ | $(6,11,1)$ | 555 |
| $(13,26,3)$ | $(7,11,1)$ | 606 |
| $(12,26,4)$ | $(5,11,2)$ | 622 |
| $(11,26,5)$ | $(4,11,2)$ | 671 |
| $(8,28,5)$ | $(4,11,2)$ | 706 |
| $(9,25,8)$ | $(3,11,3)$ | 745 |

**$t=17+6s$, $0\le s\le 33$.**

| $(p_0,q_0,w_0)$ | $(p',q',w')$ | $c_i$ |
|---|---|---:|
| $(25,26,1)$ | $(9,9,0)$ | 428 |
| $(21,27,2)$ | $(9,9,1)$ | 503 |
| $(19,27,3)$ | $(5,11,1)$ | 554 |
| $(14,29,4)$ | $(5,11,1)$ | 606 |
| $(13,28,6)$ | $(4,11,2)$ | 650 |
| $(10,30,7)$ | $(3,11,3)$ | 706 |

## 3. Congruencia, recorrido y saldo

Escribamos
$$
 D=\sum_i(2q_i-p_i-w_i)n_i,\qquad G=\sum_i(3t-p_i-q_i-w_i)n_i,\qquad A=d+1-3H-2D.
$$

**Par.** Sea $a=t/2$. Aquí $D$ es independiente de $H$. Con $L=d+1-3a-2D$ elegimos
$$
 H=a+(aL\bmod W),\qquad k=3\lfloor aL/W\rfloor-L.
$$
Así $a\le H\le a+P-2$ y $A=Wk$ porque $W=3a-1$.

**Impar.** La primera fila tiene $(p,q,w)=(P-1,P,1)$ y por tanto $2q-p-w=P$. Si $D_0$ denota $D$ para $H=0$, aún con la corrección $-4s$, entonces $D=D_0-PH$. Se toma $L=d-2D_0$ y
$$
 H=1+(L\bmod W),\qquad k=\lfloor L/W\rfloor+2H.
$$
Resulta $1\le H\le W$ y $A=L+1-H+2WH=Wk$.

Comenzamos en el corte $(x,B)=(D+H,H)$. Cada fila escribe $n_i$ veces la terna
$$
 (x,y,z)=(x,d+p-x-B,B+q-p),\qquad (x,B)\longleftarrow(x+w-q,z).
$$
$B$ es la última anchura previa y $x$ la siguiente. Los excesos son exactamente $p,q,w$. Las coordenadas terminan iguales, pues su diferencia se reduce en $D$. Se añade la inversión del recorrido entero. El corte resultante es $(H,D+H)$. Se escribe $H$ y con $b$ inicial igual a $D+H$ se repite $k$ veces
$$
 \text{escribir }(d+1-H-b,\ b+W,\ H),\qquad b\longleftarrow b+W.
$$
Por $2(D+H)+Wk=d+1-H$ vuelve a estar en posición la primera anchura. El periodo vale $N=6\sum n_i+1+3k$. Las capas del enlace tienen excesos $1$ y, en cada repetición, $P,P,1$. Contando las dos mitades obtenemos
$$
 3\left(\sum_i a_i-rtN\right)=1-t+(2P+1-3t)k-2G .
$$

## 4. Desigualdades y comprobación uniforme

Los tres recuentos de exceso por fila son enteros positivos por construcción. Las condiciones restantes por fila son $n_i\ge1$ y
$$
\begin{gathered}
 1\le x\le\min(2d,rp),\quad 1\le z\le\min(2d,rw),\quad 1\le y\le2d,\\
 q(x+p-1)+py\le2rpq,\qquad q(z+w-1)+wy\le2rwq . \tag{1}
\end{gathered}
$$
Por ejemplo, de $\lceil x/p\rceil\le(x+p-1)/p$ se deduce $\lceil x/p\rceil+y/q\le2r$. El sumando entero permite redondear $y/q$ hacia arriba. Por simetría y por los límites laterales, todos los recuentos vecinos de la parte interior suman a lo sumo $2r$, incluidos los encuentros entre filas y el centro reflejado.

Para el cierre y el saldo se usan las seis desigualdades
$$
\begin{gathered}
 A\ge0,\qquad d+1-D-2H\le(2r-H)P,\qquad d-H+P\le2rP,\\
 W(t-4+2G)-(2P+1-3t)A\ge0,\qquad H\le r,\qquad H\ge1 . \tag{2}
\end{gathered}
$$
La primera da $k\ge0$. En el enlace cada miembro de una pareja tiene anchura a lo sumo $d+1-D-2H$, por la evolución de $b$ y la igualdad de cierre. Su recuento es a lo sumo $2r-H$. La suma de anchuras de la pareja vale $d-H+P\le2rP$. Para un miembro de anchura $v$, su recuento $m=\lceil v/P\rceil$ deja holgura $mP-v$, que cubre el eventual cargo del otro miembro. El separador tiene recuento $H$ y sus vecinos cumplen la cota $2r-H$, también en los dos empalmes. Esto se formaliza con `Seat.bridge` y `Lane.close`. La cuarta condición da saldo de excesos a lo sumo $-3$ usando $A=Wk$.

Para verificar (1) y (2) sin generar palabras, se procede así.

1. Si la fila empieza en $(X,B_0)$, se sustituye $x=X-j(q-w)$ y $B=B_0+j(q-p)$. Toda diferencia que se pide no negativa es afín en $j$. Bastan $j=0,n_i-1$.
2. Cada diferencia después de esa sustitución es afín en $H$. Basta usar los dos extremos indicados en la sección 3. El resultado $Q(s)$ tiene grado a lo sumo dos en $s$ tras simplificar. La parte impar usa la cancelación de los términos cuadráticos en el avance de la primera fila, donde $q-p=w=1$.
3. Si $Q=\alpha+\beta s+\gamma s^2$, se usa la identidad
$$
 K^2Q(s)=(K-s)^2 Q(0)+s(K-s)(2\alpha+K\beta)+s^2Q(K).
$$
Para cada una de las tres cantidades $Q(0),2\alpha+K\beta,Q(K)$ se obtiene una forma $f=e+br+\sum_i v_i C_i$. Con
$$
 M=1000b+\sum_i v_i c_i
$$
basta verificar
$$
 M\ge0,\qquad 4600M+1000e-500\sum_i|v_i|\ge0 . \tag{3}
$$
En efecto, $|1000C_i-c_i r|\le500$. Esto prueba la no negatividad para todo $r\ge4600$ y $0\le s\le K$.

Las operaciones de (3) se reproducen por expansión entera en `controls41.py`. Para las cinco familias en el orden de la sección 2 hay respectivamente 666, 1422, 666, 918 y 792 formas, 4464 en total. La cuenta es $6(21m+6)$ con $m$ filas. Son cálculos de coeficientes de cinco fórmulas fijas, no una partición del rango de $r$ ni una lista de un certificado por multiplicador. La prueba sí exige esa aritmética de coeficientes. El verificador de Lean incluye también la positividad de los tres excesos por fila y admite colas polinómicas con coeficientes no negativos. El control independiente constata que en estas cinco fórmulas las colas se anulan.

## 5. Reproducción

El paquete independiente contiene 28 módulos Lean, el fichero de auditoría y los controles. Con Lean 4.37.1, Python 3 y herramientas POSIX, desde la carpeta extraída se ejecuta

```sh
sha256sum -c SHA256SUMS
sh reproduce41.sh
```

`RayLinear`, `RayPower` y `RayExpr` prueban la regla de redondeo e interpolación. `RayTest`, `RayArm` y `RayLink` demuestran los contactos, la trayectoria y el saldo. `RayRows` y `RayResidue` implementan el ajuste modular. `RayCoefficients` verifica las cinco fórmulas mediante `decide +kernel`. `RaySolution` reúne las clases con aritmética de enteros. Las 54 consultas de axiomas solo usan subconjuntos de `propext`, `Classical.choice` y `Quot.sound`. El control en Python también reconstruye quince periodos y comprueba directamente sus contactos. Otros cinco ejemplos de rango grande se comprueban en extremos de fila. Estos ejemplos no intervienen en la prueba.
