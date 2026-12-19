# Hipótesis selladas — Caja A (Kerr ecuatorial vs garganta rotante de Teo)

Redactadas el 2026-12-19 ANTES de escribir código, compilar o ejecutar cualquier medición.
Convención: M = 1; b_minus = parámetro de impacto crítico prógrado (signo < 0 en la
convención del encargo), b_plus = retrógrado (> 0); D = b_plus - b_minus;
delta_x = (b_plus + b_minus)/2; D0 = 6*sqrt(3) ≈ 10.3923.

## H1 — Contracción del diámetro ecuatorial
D(a) es estrictamente decreciente en a sobre la rejilla {0, 0.3, 0.5, 0.8, 0.94, 0.99},
y la variación porcentual en a = 0.99 cae en el intervalo [-13.4 %, -8.0 %]
(es decir 9.00 <= D(0.99) <= 9.56). En a = 0.3 la variación es menor que 1 % en valor absoluto.
Falsación: cualquier par consecutivo con D no decreciente, o D(0.99) fuera de [9.00, 9.56],
o |ΔD/D0|(0.3) >= 1 %.

## H2 — Desplazamiento del centroide ≈ 2a para giro pequeño, acotado por 2.5 M
|delta_x(0.3)| está dentro del 5 % de 2a = 0.6; |delta_x| es estrictamente creciente en a;
y 1.8 <= |delta_x(0.94)| <= 2.5 y |delta_x(0.99)| < 2.5.
Falsación: cualquiera de esas desigualdades no se cumple.

## H3 — Blueshift del horizonte interno (factor 1/|Δ|)
Para a = 0.94, el cociente R = (1/|Δ(r_minus + 1e-6)|) / (1/|Δ(r_minus + 0.5)|)
está en [1.0e5, 2.0e5], y escala como 1/eps: al bajar eps de 1e-6 a 1e-7 el factor 1/|Δ|
crece por un factor en [9.9, 10.1].
Falsación: R fuera de [1e5, 2e5] o escalado fuera de [9.9, 10.1].

## H4 — Transmisión ecuatorial: 0 % (Kerr) frente a 100 % (Teo calibrado)
Para a = 0.94, con una rejilla de >= 1000 parámetros de impacto en el intervalo abierto
(b_minus, b_plus): en Kerr la fracción transmitida desde el otro espacio asintótico a
nuestro exterior es exactamente 0 %; en la garganta de Teo calibrada para reproducir
exactamente (b_minus, b_plus) la fracción es 100 % (todos los rayos con b estrictamente
dentro del intervalo cruzan la garganta sin punto de retorno).
Falsación: Kerr > 0 % o Teo < 100 % (tolerancia: ningún rayo fuera de lugar).

## H5 — Gemelos exteriores
Existe al menos un par explícito (AgujeroNegroKerr, GusanoRotanteTeo) con lectura exterior
(D, delta_x) idéntica, demostrable en Lean con aritmética entera, y con ello
`gemelos_impiden_deshacer` excluye todo decodificador determinista de la topología
a partir de (D, delta_x). Además, la lectura numérica de la H4 da (D, delta_x) de Teo
igual a la de Kerr con error relativo < 1e-12.
Falsación: Lean no lo compila o el error numérico supera 1e-12.

## H6 — Auditoría formal
KerrTeo.lean (>= 10 teoremas públicos) compila con lean.exe v4.36.0 con código de salida 0
y todos los `#print axioms` reportan solo subconjuntos de {propext, Classical.choice, Quot.sound}.
Falsación: código != 0, o aparece sorryAx u otro axioma.
