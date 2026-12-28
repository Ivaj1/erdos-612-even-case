# Erdős 612(ii) · Resultados analíticos y pruebas reproducibles XI–XX

**Ivaj · Investigación asistida por IA · Borrador público para revisión.** Las notas dan resultados uniformes de ambos signos. La demostración puramente analítica de la clasificación completa sigue abierta en este trabajo.

## Qué se prueba

La reducción previa de Ivaj identifica el fallo de la cota eventual de diámetro $|V|/(rt)+O_{r,t}(1)$ con la existencia de una palabra periódica admisible de anchuras positivas tal que $E=\sum_{i=0}^{n-1}a_i-rtn<0$. Se trata de grafos finitos simples conexos sin $K_{2r+1}$ y con grado mínimo igual a $t(3r-1)$. Los controles de contacto redondean cada cociente $a_i/u_i$ hacia arriba, donde $u_i=a_{i-1}+a_i+a_{i+1}-t(3r-1)>0$. Se cuentan las dos posiciones vecinas incluso en periodos cortos. Las notas citan la equivalencia previa. Los nuevos archivos Lean parten de las condiciones escalares y no recompilan la equivalencia con grafos.

* **Signo positivo.** Para todo $r\ge2$ y $1\le t\le4$ se tiene $E\ge0$. XII y XIII prueban los casos 3 y 4 y reúnen los cuatro en `E612.Quartet.joined`.
* **Signo negativo.** Para $t=10$ y todo $r\ge500$, XVII construye con una sola fórmula un periodo de saldo estrictamente negativo. `E612.Ten.cyclic` comprueba también los contactos y el cierre. El mecanismo de paridad de un empalme explica una diferencia entre 9 y 10 para ese patrón. No determina la excepción $(12,10)$.
* **Caso crítico.** Para $t=9$ y todo $r\ge16$, XI, XVIII, XIX y XX prueban condiciones globales necesarias de déficit. Se tienen en cuenta todos los enlaces en orden cíclico, también cuando se concatenan varios tramos con pérdidas. XV y XVI excluyen otras familias a partir de 500 y 1500 respectivamente. Siguen faltando los empalmes que satisfacen simultáneamente las condiciones necesarias.

## Orden de lectura y de reproducción

En cada fila el archivo de pruebas tiene el mismo nombre base que la nota, con terminación `-Lean.zip`. Los números de los scripts están desplazados en una unidad respecto al número de la nota.

| Nota | Aportación | Script |
|---|---|---|
| [XI](Erdos612-ii-circulacion.md) | Transporte de saldos, redondeo módulo tres y descomposición en enlaces. Incluye las notas VIII a X. | `reproduce12.sh` |
| [XII](Erdos612-ii-tres.md) | Tercer multiplicador para todo rango. | `reproduce13.sh` |
| [XIII](Erdos612-ii-cuatro.md) | Cuarto multiplicador y unión de los casos del 1 al 4. | `reproduce14.sh` |
| [XIV](Erdos612-ii-interaccion.md) | Obstrucción desde rango 105 a dos clases de precios locales con la reserva especificada. | `reproduce15.sh` |
| [XV](Erdos612-ii-flancos.md) | Desde 500, un déficit exige un paso marcado de suma a lo sumo 28 y lateral 1 o 2. | `reproduce16.sh` |
| [XVI](Erdos612-ii-oblicuo.md) | Desde 1500, un déficit exige un lateral 1 con las condiciones de suma de la nota. | `reproduce17.sh` |
| [XVII](Erdos612-ii-diez.md) | Periodo explícito para cada rango desde 500 en el multiplicador diez. | `reproduce18.sh` |
| [XVIII](Erdos612-ii-presupuesto.md) | Potencial cóncavo, pérdida de cualquier tramo marcado a lo sumo $50159(r-1)/31500$ y superávit de la vuelta. | `reproduce19.sh` |
| [XIX](Erdos612-ii-extremos.md) | Corrección orientada, criterio de anchuras y familia que invalida el uso universal del umbral anterior. | `reproduce20.sh` |
| [XX](Erdos612-ii-niveles.md) | Transporte por niveles, pérdida acotada en cualquier intervalo tranquilo y selección de pasos interiores. | `reproduce21.sh` |

Con Lean 4.37.1, Python 3 y una terminal POSIX, descomprimir el paquete principal. Para verificar todos los originales y reproducir la última nota se puede ejecutar

```sh
sha256sum -c SHA256SUMS
python3 -m zipfile -e Erdos612-ii-niveles-Lean.zip XX
cd XX
sha256sum -c SHA256SUMS
sh reproduce21.sh
```

Descomprimir cada paquete adicional en su propio directorio. Se incluyen los módulos, las firmas y consultas de axiomas, los controles y las salidas de referencia. Los controles numéricos son independientes de las pruebas en Lean. La familia de $5022M-2$ capas de XIX se demuestra en papel con comprobaciones afines reproducibles en Python. Las tres palabras largas de XX se comprueban por series con aritmética exacta. Las desigualdades cíclicas generales de XIX y XX están formalizadas.

## Punto exacto que falta para nueve

Marcamos un corte $(A,B)=(a_{i+1},a_i)$ cuando $A+B+9<14r$ y $A+B+\max(A,B)<27r-9$. Una terna roja une marcas a distancia tres y tiene suma de excesos menor que 27. Un enlace va del final de un rojo al comienzo del siguiente. Sea $\mathcal H$ la colección de enlaces que atraviesan al menos un hueco entre marcas y $b=|\mathcal H|$. Para $T=(A,B)$ escribimos $T^*=(B,A)$ y $w_+(T)=[A-B]_+$. Si $E<0$, se ha demostrado
$$
 b\ge1,\qquad
 3\sum_{X\to Y\ \in\mathcal H}\big(w_+(X^*)+w_+(Y)\big)\ \ge\ 7c(r)b+21,
 \qquad
 c(r)=\max\left(0,\min\left(\left\lfloor\frac{r-11}{7}\right\rfloor,
                            \left\lfloor\frac{2r-52}{7}\right\rfloor\right)\right).
$$
Se debe cumplir a la vez la cota $\Sigma^+\le (3(r-1)/5+11)b-3$ de XIX, así como las de XI. El potencial $P$ de XVIII paga todos los pasos entre marcas a distancia tres, incluidos los de suma 27 y 28 y los de lateral uno. Queda demostrar que el excedente de esos pasos y de los enlaces con huecos cubre conjuntamente las cargas orientadas $P(T)-B_0(T)$ de sus extremos. Reemplazar todas las cargas por la misma cota pierde demasiado en la familia de XIX. Reducir cada enlace al mínimo garantizado por sus dos extremos y la fase pierde información incluso en el ejemplo de 982 capas.

La nota XX establece un segundo control. Sean $L$ la suma de las pérdidas de los rojos y $Z$ el número de pasos de suma 27 en los enlaces de $\mathcal H$. En una palabra deficitaria debe cumplirse
$
 L+\frac{24}{25}Z\ \ge\ \frac{34r-427}{42}\,b+3.
$
Cualquier intervalo entre marcas sin rojos pierde como mucho ocho, o cuatro si un extremo está en la banda de la nota XI, o cero si lo están ambos. Esto permite conservar por separado todos los superávits que superen ocho por paso. Además, se pueden unir los intervalos de niveles atravesados por pasos de suma 27 en cada dirección para evitar cobros duplicados. El teorema `E612.Pass.transport` obliga a que todo reparto de la sección 4 de XX fracase si hay déficit. En particular, queda por excluir la acumulación de pérdidas intercaladas con muchos pasos de suma 27 y 28 que atraviesan niveles distintos.

Un argumento completo debe justificar esa compensación o reemplazarla por otra desigualdad. Las notas tampoco dan una prueba analítica de todos los multiplicadores 5 a 8 ni de la clasificación en los rangos y excepciones restantes. No se supone monotonía en $t$, ni se usan las tablas o la triangulación de la quinta nota como prueba de estos resultados uniformes.
