# Erdős #612(ii) · Notas analíticas CX y CXI

**Ivaj · Resultados parciales.** En el rango cuatro se obtiene un contraejemplo uniforme desde el multiplicador 32. Para el multiplicador nueve se identifica un límite del criterio de CIX. La clasificación asistida por ordenador de [v30](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) es independiente de estas pruebas. Sigue abierta la demostración puramente analítica de toda la clasificación.

[CX · Obstrucción y pagos](notes/110-obstruccion-y-pagos-paralelos.md) · [CXI · Construcción de 41 capas](notes/111-cuatro-desde-32.md) · [Auditoría](AUDIT.md) · [Manifiesto](SHA256SUMS) · [Índice de la rama](../README.md)

## Enunciado y alcance

Para enteros fijos $r\ge2$, $t\ge1$, sea $d=(3r-1)t$. La [cota eventual](../../../lean/Odd/Eventual.lean) pide que existan $C,N_0$ antes de cuantificar los grafos. En todo grafo simple finito conexo sin $K_{2r+1}$, de grado mínimo **exactamente** $d$ y orden $n\ge N_0$, el diámetro debe ser a lo sumo $n/(rt)+C$.

La [reducción anterior a palabras](../../../lean/Odd/ScalarWord.lean) y los [contactos](../../../lean/Odd/Contacts.lean) permiten refutar la cota con un ciclo admisible de $N$ anchuras positivas y suma menor que $rtN$. Estas notas empiezan en las palabras. La auditoría no recompila el proyecto de grafos ni usa el inventario de signos de v30.

### CXI · Un contraejemplo para $r=4$ y cada $t\ge32$

[Yew.negative](src/YewAll.lean) demuestra `Large.Counter 4 t` para todo entero $t\ge32$. El [teorema adicional `fortyOne`](checks/AuditCycle.lean) conserva explícitamente la longitud 41, los contactos de cierre y la suma menor que $164t$. No se afirma minimalidad del período ni del umbral.

* Frente a la región uniforme de [LXXXI](../notes-21-103/notes/081-multiplicadores-58.md), la fórmula añade el intervalo $32\le t\le57$, de 26 valores.
* El caso $(4,17)$ de [XCV](../notes-21-103/src/L/LoomR4T17.lean) ya implica $34$ y $51$ por [escala](../notes-21-103/src/C/Covered.lean). Quedan 24 fuera de esos dos resultados anteriores.
* Al probar también las fórmulas previas de XXVIII, LXX y LXXXI por debajo de sus umbrales publicados, quedan 12 fuera de esa comparación ampliada. La [auditoría](AUDIT.md) explica la diferencia. Estos recuentos se refieren al método analítico.

La [comprobación independiente](checks/affine41.py) recorre 4.032 clases afines que cubren todos los $t\ge32$. Para el déficit $\Delta(t)=164t-\sum_i a_i$ se obtiene $\Delta(t+4032)=\Delta(t)+545$. El límite de $\Delta(t)/t$ es $545/4032$. La fórmula no decide $18\le t\le31$ ni prueba la parte positiva de este rango.

### CX · Límite de un criterio y alternativa de reparto

En $t=9$ para cada $r\ge10^{65}$ es imposible que un potencial real de dos anchuras cumpla simultáneamente las tres condiciones de [CIX, §5](../notes-108-109/notes/109-reparto-optimo-en-dos-pasos.md) sobre **todas** las palabras admisibles. La construcción de un perfil mediante sumas sobre cuadrados es escrita. [Willow.noProfile](src/WillowFinal.lean) excluye el perfil entero a partir de $10^{12}$. El umbral menor solo corresponde a esa parte aritmética. La obstrucción deja abiertas otras formas de reparto y no refuta la cota de diámetro.

Para cualquier ciclo de saldos enteros, los pagos paralelos de CX, §6, conservan el saldo y el óptimo de la asignación entre vecinos. Las pasadas completas terminan en a lo sumo la demanda inicial total. La [condición de prefijos](src/WillowTail.lean) permite calcular el óptimo antes. Todavía hace falta comparar la demanda impagada y la reserva sobrante para controlar el signo global.

## Reproducción desde la rama analítica

En Linux con Python 3.10 o posterior, Lean 4.37.1, `leanchecker` y GNU `sha256sum` en la ruta de ejecutables, desde la raíz del clon ejecutar

~~~sh
set -e
cd research/612-ii-analytic-notes/notes-110-111
sha256sum --quiet -c SHA256SUMS
python3 verify.py --jobs 3 --replay
~~~

El [guion](verify.py) compila desde cero los 50 módulos de esta comprobación en un directorio temporal vacío, consulta los axiomas y reproduce los controles exactos. Necesita las fuentes anteriores de esta misma rama. Para repetir solo los controles numéricos usar `python3 verify.py --controls-only`. Para extraer y ejecutar cada entrega por separado, consultar la [guía de auditoría](AUDIT.md).

**Asistencia de IA.** ChatGPT y Codex de OpenAI participaron en la investigación, la programación, la formalización, la exposición y las comprobaciones de esta edición.
