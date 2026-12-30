# Comprobación de las notas CXIX–CXXIV

**Ivaj** · [Guía de reproducción](README.md) · [Resultados de Lean](evidence/bridge.txt) · [Manifiesto](SHA256SUMS)

Las seis notas pasan la comprobación en sus dominios indicados. Se precisan a continuación los cuantificadores, el alcance de las pruebas formales y las limitaciones de los ejemplos. La revisión se hizo con asistencia de IA en una sesión separada, sin atribuir arbitraje humano.

## De los grafos a los enunciados comprobados

Para $r\ge2$, $t\ge1$ enteros y $d=t(3r-1)$, la [propiedad eventual](../../../lean/Odd/Eventual.lean) pide que existan $C$ real y $N_0$ natural tales que **todo** grafo simple finito conexo, libre de $K_{2r+1}$, de grado mínimo **igual** a $d$ y orden $n\ge N_0$, tenga diámetro a lo sumo $n/(rt)+C$. Los dos testigos se fijan antes de elegir el grafo. En efecto $(3r-1)/(rd)=1/(rt)$.

El periodo $N>0$ de una palabra es otro parámetro. La [interfaz de las notas](../notes-117-118/src/IvyOriginal.lean) toma sucesiones enteras periódicas $a,u$. Para cada posición se exige

$$
 1\le a_i\le2d,\qquad
 u_i=a_{i-1}+a_i+a_{i+1}-d\ge1,\qquad k_i=\lceil a_i/u_i\rceil\le2r,
$$

$$
 a_i+[a_{i-1}-(2r-k_i)u_{i-1}]_+
     +[a_{i+1}-(2r-k_i)u_{i+1}]_+\le k_i u_i .
$$

Esto cuenta las dos posiciones vecinas con multiplicidad. La terna está centrada en el índice siguiente al argumento de `HalfCore.Checks`. Por periodicidad se visitan todos los centros. La condición $(k_i-1)u_i<a_i\le k_i u_i$ determina el mismo entero que $1+\lfloor(a_i-1)/u_i\rfloor$. La resta truncada en naturales de [`Scalar.contact`](../../../lean/Odd/Contacts.lean) coincide con cada parte positiva. La ecuación de terna y $u_i>0$ evitan truncamiento en el exceso. Así se identifica el enunciado entero con el de anchuras naturales.

* En caso de fallo de la propiedad eventual, `eventual_iff` y [`Scalar.width_iff`](../../../lean/Odd/ScalarWord.lean) dan un periodo acotado y una palabra de saldo $E=\sum a_i-rtN<0$ con las cotas de anchura. Se pasa a los contactos por `list_iff`.
* En sentido inverso, `list_iff` y `Word.refute` aceptan cualquier periodo positivo con los contactos y el déficit. No hace falta probar que el periodo construido sea mínimo o que respete el límite de búsqueda usado en el otro sentido.
* La desigualdad de parejas $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ se deriva por `HalfCore.fromChecks`. Puede bastar para una cota positiva. Para una construcción negativa se comprueban los contactos completos.

Esta comparación entre las dos formulaciones es escrita. La compilación de esta carpeta empieza en la palabra. No recompila los módulos de grafos ni v30. Se fijan los archivos de contraste y los antecedentes usados en [comparison.sha256](checks/comparison.sha256). La [interfaz adicional](checks/AuditIntervals.lean) formula 15 teoremas de comprobación, entre ellos la conversión de `Linden.Exact` a `Ivy.Input`, la ventana que tendría un fallo en doce y las dos normalizaciones de CXXIV.

## El balance de CXXIV

Se comprobaron en [SorrelTotal](src/SorrelTotal.lean) las hipótesis de `transport` y `uniform`. Son $t=8$ o $9$, el umbral correspondiente de $r$, periodo positivo, periodicidad de ambas sucesiones, anchuras y excesos positivos, la ecuación de las ternas y `HalfCore.Checks`. Estos dos teoremas no requieren la cota superior $2d$ de la interfaz común. No se restringen la longitud del periodo, la densidad de marcas ni el signo de las sumas interiores.

1. Sólo se marca $2(a_i+a_{i+1})<d$. Con igualdad el corte queda fuera. La permutación $i\mapsto i+3\bmod N$ tiene $\gcd(3,N)$ órbitas. Las completamente marcadas usan el precio lineal de [SorrelPrice](src/SorrelPrice.lean) y su suma de costes es no negativa. Una marca aislada no contiene ningún paso.
2. En un tramo abierto, [`Ahead`](src/SorrelAhead.lean) incluye el paso actual y [`Past`](src/SorrelPast.lean) mira estrictamente hacia atrás. La intersección del futuro en $i$ y el pasado en $i+3$ guarda exactamente desde el primer paso bajo hasta el último. A efectos de esta regla, bajo significa $m_i\le1$ en $r=16$ para ambos valores de $t$ y $m_i\le0$ desde $r=17$. Se suman **todos** los saldos intermedios. El caso de un solo paso recibe los dos créditos.
3. En los estados $S=(a_{i+1},a_i)$ y $T=(a_{i+4},a_{i+3})$, con $D(A,B)=A-B$, se tiene $c_i-\Delta D/3=(r-1/3)m_i$ para $c_i=rm_i+t-u_{i+2}$. La entrada usa $W(S)$ y la salida $-W(T^*)$, donde el asterisco permuta las coordenadas. El crédito de salida en la suma es por ello $g(T^*)$, con $g=W-D/3$. En nueve hay que efectuar el redondeo hacia abajo a múltiplos de $1/168$ de la corrección antes de tomar el máximo con $W_0$.
4. Entre dos cortes marcados se asignan las dos capas laterales y la central. En los extremos abiertos se usa el reparto por mitades de [LVII](../notes-21-103/notes/057-siete-150.md). La distancia de al menos tres entre marcas impide reutilizar la contribución de una arista marcada. Las diferencias de precios se cancelan en la vuelta. [SorrelBalance](src/SorrelBalance.lean) conserva los dos extremos y los saldos en el interior. La cantidad $(3r-1)E$ es **mayor o igual que la suma retenida**.
5. [SorrelFloor](src/SorrelFloor.lean) da una cota positiva por extremo desde $r=26$. Las constantes enteras son $14(r^2-22r+25)$ y $2\min(3r^2-11r+566,9r^2-235r+232)$. Al dividir por 168 se obtienen exactamente las dos constantes de la [guía](README.md). Cada intervalo aporta dos veces la constante. En $16\le r<26$ se conserva únicamente la versión orientada. Ni el signo de $H$ ni el signo del lado derecho orientado se presuponen en las desigualdades.

La [comprobación por órbitas](checks/balance.py) reconstruye las marcas sin los predicados recursivos de Lean. Rota cada órbita abierta hasta un corte sin marca, separa tramos, selecciona el primer y último índice bajo y compara la cuenta con la energía exacta de las aristas. Comprueba órbitas cerradas, igualdad en el umbral de marca, inicio modular, reflejos, los dos casos de $m_i=1$ en $r=16,17$ para cada multiplicador, y una lista $(-1,15,-1)$ que da $H=13$. Comprueba las once filas del ejemplo de la sección 6, sus dos márgenes por fila y las palabras para $h=1,3$. El programa suministrado cubre $h=1,2$.

Para $r=325$ la cota simplificada vale $-16877$, la orientada $1003047/7$ y el saldo real $63199$. Un valor negativo de la cota inferior deja el signo indeterminado. En la familia de la sección 6, [`calibration` y `restored`](src/SorrelExample.lean) prueban las fórmulas escalares y sus signos. La construcción paramétrica de la palabra, las cotas en cada fila y la identificación de sus marcas se argumentan en el texto.

## Controles de CXIX–CXXIII

**CXIX y CXX.** Las marcas de una sola capa son distintas de los cortes de CXXIV. La regla de CXIX para nueve usa las marcas seleccionadas de la sección 4, conserva el mismo precio en los empalmes y permite las tres clases de distancia bajo sus respectivas condiciones. Para la regla simple de ventanas, el largo es cero hasta $r=39$, tres en $40\le r\le103$, seis en $r=104$ y veinticuatro en $r=488$. Una ventana vacía no contiene marcas. Las progresiones de paso tres se recorren durante $N$ pasos, con el inicio y el final incluidos. Por periodicidad se puede desplazar un inicio cero en $N$ posiciones cuando el lema exige índice positivo.

En [HazelCycle](src/HazelCycle.lean), la hipótesis de ocho capas se exige en **cada** inicio, también al cruzar el final. El teorema adicional `eightWindow` sitúa el inicio de una ventana testigo dentro de un periodo si $E<0$. Para la mezcla de huecos debe existir una marca y se usa una sola fase entera en toda la vuelta. Las distancias hasta ocho quedan pagadas uniformemente. No se afirma lo mismo para todas las de nueve o más.

[El control de franjas](checks/bands.py) evalúa los precios recortados directamente, comprueba los saltos de longitud y rota ejemplos en los que las distancias van de uno a nueve. Vuelve a leer la [palabra de igualdad de CI](../notes-21-103/src/S/SlateTie.lean). Sus costes brutos en las distancias 16 y 28 son $8832$ y $-8832$ y ambos redondean a cero en las fases 3 y 10. En las dos familias de CXIX se explicitan los dominios $k\ge5$ para $q=15$ y $k\ge20$ para $q=16$. La segunda tiene un hueco de precio negativo con $E>0$. Sus contactos paramétricos se justifican en el texto. Véanse [los valores obtenidos](evidence/bands.txt).

**CXXI.** En contraste con los criterios positivos condicionados, [`Linden.sharp`](src/LindenLift.lean) construye testigos para todo entero $m\ge1$ en los dos dominios anunciados. Se escalan anchuras, excesos y grado por $m$. Se conserva cada cociente y la parte positiva de cada reclamación se multiplica por $m$. De ahí que se conserven los contactos y el déficit pase de uno a $m$. El argumento no usa monotonía general en $t$. [LI](../notes-21-103/notes/051-doce-500.md) ya cubría estos múltiplos desde $r=500$.

[El control de giros](checks/turns.py) lee las dos tablas del texto. Para cada generador evalúa las 52 formas afines en los 128 vértices de la caja de siete errores de redondeo, en el umbral y una unidad después. Puesto que los coeficientes de los errores son constantes, las diferencias dan las pendientes y los mínimos sobre la caja se alcanzan en vértices. Los mínimos separados de pendiente escalada y margen de integridad son $(12,14)$ y $(15,22)$. En la reconstrucción adicional de 27 valores de $r$ por generador y cuatro multiplicadores por valor, se invierte la ecuación de terna para recuperar las anchuras a partir de los excesos. Se comprueban las dos uniones y el retorno al estado inicial. Se incluyen dos filas de multiplicidad cero en $(58,14)$. Los periodos para $(57,12)$ y $(58,14)$ son 301 y 319 con 68 y 80 aristas, respectivamente, de suma de conteos $2r+1$. Por eso importa el test completo de contactos. Véase [la salida](evidence/turns.txt).

**CXXII.** Para $t=9,r\ge320$, el precio local se transfiere entre cortes marcados a distancia tres si $L,x,z,R\ge r-5$. La anchura central $y$ no forma parte de este mínimo. La cuenta global se obtiene conservando todas las partidas o descartando sólo las transferencias anchas ya garantizadas. Un fallo exigiría simultáneamente un paso con extremo $\le r-6$, una franja sin capas estrechas de longitud $3\lfloor(r+24)/64\rfloor$ y la salida de cada progresión de la banda de CXIX. La familia de nueve capas de la sección 7 tiene $L=r-7$ y pérdida local $(11r-6)/12$ con $E=175r-147>0$. La identidad de la pérdida en [OrielObstacle](src/OrielObstacle.lean) se complementa con la verificación escrita de la palabra. Se comprueban los dos cortes, los cocientes y el precio en cuatro valores de $r$, empezando en 320.

**CXXIII.** En [`Myrtle.joint`](src/MyrtleJoint.lean), $t=8,r\ge200$. El recuento $M$ toma una unidad por tramo abierto con algún paso $m_i\le0$. El recuento $K$ toma una unidad por paso abierto que cumple la condición (1) en uno de los dos sentidos. La condición incluye $w=1$, $13\le q\le18$, $p\ge5$, $p+q\le23$, $L\le r-6$ y $x>4r+L+2$. Todas las anchuras $\ge r-5$ o todos los excesos $\ge2$ bastan por separado. El presupuesto puede fallar. En la familia escrita con $r=100h,\ h\ge6$ se tiene $K=h,M=1,E=15368h-64$. La suma $H$ de CXXIV vale cero. Se verifican los ejemplos para $h=6,7,17,100$ y sus reflejos.

[El control de pendientes](checks/rates.py) integra las pendientes impresas de CXXII y CXXIII desde cero, compara las 12 y 17 rectas resultantes con las definiciones de Lean y usa la pendiente izquierda en cada punto de cambio. Se recorren dos símplices de 165 ternas y se retienen 73 y 95, respectivamente, tras los filtros de los lemas. Los mínimos coinciden, incluidos los ceros. También se recuperan las siete excepciones de CXXIV antes de aplicar las cotas de los extremos. Véase [la lista](evidence/rates.txt). Estas separaciones aritméticas son finitas y de tamaño fijo. Se distinguen de una tabla por cada parámetro del problema.

## Alcance e integridad de la reproducción

Se ejecutaron los seis guiones originales en carpetas limpias. La columna de módulos incluye las dependencias de cada nota y excluye su propio fichero de consultas. Los sufijos numéricos de los guiones son los del material de origen.

| Nota | Módulos | Nuevos | Consultas de axiomas | Firmas | Fuentes fijadas | Ejecución |
|---|---:|---:|---:|---:|---|---|
| CXIX | 95 | 17 | [61](evidence/audit126.txt) | 10 | [126](checks/inputs126.sha256) | [OK](evidence/reproduce126.txt) |
| CXX | 91 | 13 | [52](evidence/audit127.txt) | 10 | [127](checks/inputs127.sha256) | [OK](evidence/reproduce127.txt) |
| CXXI | 45 | 13 | [63](evidence/audit128.txt) | 10 | [128](checks/inputs128.sha256) | [OK](evidence/reproduce128.txt) |
| CXXII | 117 | 15 | [65](evidence/audit129.txt) | 10 | [129](checks/inputs129.sha256) | [OK](evidence/reproduce129.txt) |
| CXXIII | 30 | 21 | [98](evidence/audit130.txt) | 12 | [130](checks/inputs130.sha256) | [OK](evidence/reproduce130.txt) |
| CXXIV | 23 | 14 | [57](evidence/audit131.txt) | 9 | [131](checks/inputs131.sha256) | [OK](evidence/reproduce131.txt) |

La unión sin duplicados tiene [108 módulos anteriores](checks/inherited.json), 93 módulos de prueba nuevos y seis de consultas. Se recompilaron y reprodujeron los 207 con Lean 4.37.1 y `leanchecker`. Se repitió la comprobación conjunta con [AuditIntervals](checks/AuditIntervals.lean), para [208 módulos](evidence/replay.txt) en total. Las 396 consultas originales cubren 385 nombres distintos, incluidos los 371 teoremas públicos nuevos. Al sumar 15 consultas y 15 firmas de la interfaz adicional se obtienen 411 respuestas y 76 firmas. Cinco respuestas indican ausencia de axiomas, cinco sólo `propext` y las otras 401 sólo `propext`, `Classical.choice` y `Quot.sound`. La inspección de fuentes no encontró `sorry`, `admit`, axiomas añadidos, `unsafe` ni `native_decide`. [Registro del comando conjunto](evidence/run.txt).

Los controles adicionales en Python usan enteros sin límite fijo y racionales. [contacts.py](checks/contacts.py) calcula los contactos por el máximo entre los cuatro subconjuntos de reclamaciones laterales. El evaluador y los recorridos se escribieron por separado de los programas recibidos. Comparten la especificación, las tablas y algunos testigos. Los ejemplos no sustituyen las demostraciones universales. El replay usa la misma distribución de Lean y no constituye una segunda implementación del núcleo.

Se verificaron los manifiestos SHA-256, CRC y copias de manuscritos de los 62 paquetes internos. Los 56 manuscritos anteriores y sus 56 ZIP se conservaron byte a byte frente a XI–CXVIII. Se compararon además las exportaciones nuevas con todos los archivos de origen salvo los manuscritos y sus manifiestos. Los 100, 96, 50, 122, 35 y 28 archivos respectivos conservan los bytes originales. En Git, la línea 61 de `LindenExact.lean` figura vacía. [verify.py](verify.py) restituye sus cuatro espacios antes de contrastar el hash, compilar y exportar. Los textos publicados adaptan rutas, instrucciones y presentación, y precisan dominios, ventanas y signos. El [manifiesto público](SHA256SUMS) cubre los textos publicados.

| Archivo de origen | SHA-256 |
|---|---|
| Erdos612-ii-XI-CXVIII.zip | `d8ef97cd05e256ae4b95c28c7b9976eaf1b9179d7cd54fc352f000e0bd689044` |
| Erdos612-ii-XI-CXXIV.zip | `4dba57d72a0c1aa3b9340b29321bafaa87fc3e062dfc0a64c6df825d32977913` |

La [comparación de acumulados](checks/archives.py) es opcional, para quien tenga ambos originales. Se ejecuta con `python3 -I -B checks/archives.py Erdos612-ii-XI-CXVIII.zip Erdos612-ii-XI-CXXIV.zip`. [Salida obtenida](evidence/archives.txt). El clon de la rama contiene todo lo necesario para verificar las seis notas sin esos dos archivos.
