import Proofs.Measure.MeasurableMeasureTendsto4

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792

def aux_sym_3048 (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def aux_sym_65 (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def aux_sym_10311 (b : ℕ) : ℝ := aux_sym_3048 b * b
def auxDef_8745 (b : ℕ) : ℝ := aux_sym_3048 b * (8 * b)
def auxDef_611 (b : ℕ) : ℝ := 8 * b * aux_sym_3048 b
def auxDef_10824 (b : ℕ) (C₀ : ℝ) : ℝ := auxDef_611 b + |C₀| * (2 + auxDef_611 b)
def auxDef_7220 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (aux_sym_10311 b + (1 + aux_sym_10311 b) * |C₀| + 10 * b)
def auxDef_8550 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (auxDef_8745 b + 2 * |C₀| + 10 * b) + 2
def auxDef_5326 (b : ℕ) (C₀ : ℝ) : ℝ := auxDef_7220 b C₀ + auxDef_8550 b C₀ + 2
def auxDef_324 (b : ℕ) (C₀ : ℝ) : ℝ := auxDef_5326 b C₀ + 20 * b + auxDef_611 b + auxDef_10824 b C₀ + 4 * |C₀|
def auxDef_2496 (b : ℕ) (C₀ : ℝ) : ℝ := auxDef_5326 b C₀ + 20 * b + auxDef_7220 b C₀ + auxDef_10824 b C₀
def aux_sym_10846 (b : ℕ) : ℝ :=
  6 * max (max (max (auxDef_324 b (aux_sym_65 b)) (auxDef_2496 b (aux_sym_65 b))) (auxDef_5326 b (aux_sym_65 b))) (auxDef_7220 b (aux_sym_65 b))

def auxDef_11389 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (aux_sym_10846 b * k + 1)))

def logSqrtDef_6 (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def auxDef_5702 (b n : ℕ) (ε : ℝ) : ℝ := ε / logSqrtDef_6 b n ε
def auxDef_6095 (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(logSqrtDef_6 b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * auxDef_5702 b n ε) ^ b
def sqrtDef_23 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * auxDef_5702 b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (auxDef_6095 b n ε * (ε * auxDef_5702 b n ε) ^ b))))
def auxDef_3513 (b n : ℕ) (ε : ℝ) : ℝ := auxDef_6095 b n ε * (auxDef_5702 b n ε / b) ^ b
def auxDef_11294 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * auxDef_5702 b n ε)))
def auxDef_2818 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|sqrtDef_23 b n ε + ε * (ε / logSqrtDef_6 b n ε)| + 2)

def aux_decl_712 (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def aux_decl_896 (k : ℕ) : ℕ := aux_decl_712 (k ^ 2) k k

end aux_sym_5167.E.aux_sym_5792
