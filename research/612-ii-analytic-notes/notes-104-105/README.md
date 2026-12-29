# Erdős #612(ii) · Notas analíticas CIV y CV

**Ivaj · Resultados parciales sobre palabras cíclicas.** [CIV](notes/104-empalmes-y-redistribucion.md) estudia cómo unir y dividir tramos. [CV](notes/105-intervalos-disjuntos-y-niveles.md) reduce el contacto simultáneo a una desigualdad de intervalos y acota la longitud de las componentes con pérdida a un mismo nivel. **No se añade ningún rango de signo.** Sigue abierta la demostración puramente analítica de la clasificación completa. La [clasificación con certificados de v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es independiente de esta extensión.

[Auditoría y alcance](AUDIT.md) · [Manifiesto](SHA256SUMS) · [Criterio de CIII](../notes-21-103/notes/103-criterio-alternante.md) · [Rangos analíticos previos](../notes-21-103/README.md) · [Índice general](../README.md)

## Qué significa la equivalencia

Para enteros fijos $r\ge2$, $t\ge1$, sea $d=t(3r-1)$. La cota eventual pide que existan $C,N_0$ tales que todo grafo simple finito conexo, sin $K_{2r+1}$, con grado mínimo **exactamente** $d$ y $n\ge N_0$ vértices tenga diámetro a lo sumo $n/(rt)+C$. Los parámetros $C,N_0$ se eligen antes que el grafo.

La [reducción previa](../../../lean/Odd/ScalarWord.lean) y el [criterio de contactos](../../../lean/Odd/Contacts.lean) identifican su fallo con la existencia de una palabra periódica de longitud $N>0$ con contactos completos y déficit $\Delta=rtN-\sum_i a_i>0$. Las anchuras enteras satisfacen $1\le a_i\le2d$, los excesos $u_i=a_{i-1}+a_i+a_{i+1}-d\ge1$ y los conteos $k_i=\lceil a_i/u_i\rceil\le2r$. Se cuentan ambos vecinos con multiplicidad.

## CV · Dos conclusiones distintas

**Intervalos disjuntos.** Para $r\ge3$ y $1\le t\le r+2$, se permite que cada cobro vecino quepa por separado en la holgura del centro. En cada fallo de la suma se marcan intervalos de 3, 4 o 5 posiciones según [CV, §3](notes/105-intervalos-disjuntos-y-niveles.md). La cota eventual equivale a

$$
\Delta\le\nu(a)\quad\text{para toda palabra de parejas}.
$$

Aquí $\nu$ cuenta el máximo número de marcas disjuntas contenidas en una vuelta de origen libre. Para $\Delta>\nu$ existe una palabra con todos los contactos, de período $N(N+1)$ y déficit al menos $\Delta$. El período indicado puede ser múltiplo del mínimo. La vuelta limita dónde se cuentan las marcas. La cuantificación sigue abarcando todas las longitudes. El [criterio de reparación por incrementos](src/BirchEquiv.lean) vale también fuera de este rango.

**Pérdida a un nivel.** Para $r\ge2$ y $t\ge1$ en una palabra con contactos completos, se eligen las capas con $a_i/u_i-r\ge\lambda>0$. Se unen las separadas por dos pasos y se incluyen las bajas intermedias y las dos extremas. Si en una componente abierta la suma de los excesos de las altas menos la de las bajas es $G>0$, hay $6m+3$ capas y $G+4m+3\le3t$. Por tanto,

| Parámetros | Cota superior en capas |
|---|---:|
| $t=9$, cualquier $r\ge2$ | 33 |
| $(r,t)=(16,9)$ o $(12,10)$ | 27 |

Las cotas se aplican también a subcadenas con los signos y la pérdida exigidos. Una alternancia cerrada se trata aparte. Las componentes de distintos niveles pueden solaparse. Estas cifras **no limitan el período completo**, el número de componentes ni los tramos de CIII. En $(5000,9)$ hay una componente de 27 capas y $G=4$ en una palabra de 31 capas con superávit de 370 065. Este ejemplo no demuestra que las cotas sean óptimas.

## CIV · Precios y redistribución

Cuando existe un precio entero de CIII, se puede elegir monótono con variaciones unitarias o nulas. [Beach.short](src/BeachShort.lean) reduce las obligaciones usando sustituciones por dos tramos más cortos. [Beach.trade](src/BeachTrade.lean) permite redistribuir tres anchuras en una ventana de cinco bajo las condiciones de CIV, §5. Para $t=9$, $m\ge1$, $r\ge400m$, la [familia de longitud $6m-1$](src/CrestMain.lean) se puede partir así, aunque ningún subtramo se puede igualar o abaratar por una ruta más corta con conteos acotados por $11r/10$.

Si $r\ge11$ y $t\ge6$, [Knoll.uniform](src/KnollBend.lean) excluye todo precio separable $P(L,x)=F(x)-G(L)$. Subsiste la posibilidad de un precio general en dos variables. Esa obstrucción y el ejemplo de CV no refutan la cota de diámetro.

## Reproducir desde la raíz de esta rama

Se necesitan Lean 4.37.1 con su biblioteca estándar y `leanchecker`, Python 3.10 o posterior y `sha256sum`. Si usa elan, seleccione esta versión con `export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1` antes de ejecutar los comandos. Mantenga en su sitio las carpetas hermanas. Se reutilizan solo 13 módulos anteriores.

~~~sh
cd research/612-ii-analytic-notes/notes-104-105
sha256sum --quiet -c SHA256SUMS
python3 verify.py --replay
~~~

El [verificador](verify.py) usa una carpeta temporal sin archivos compilados previos. Sin `--replay` se omite únicamente `leanchecker`. Véanse los [comandos para una sola nota](AUDIT.md), el [registro de ejecución](evidence/run.txt) y las [comprobaciones adicionales en Lean](checks/AuditImplications.lean).

**Asistencia de IA.** Ivaj utilizó ChatGPT y Codex para la exploración matemática, las demostraciones, la programación, las verificaciones y la edición. Los ejemplos en Python no son hipótesis de los teoremas.
