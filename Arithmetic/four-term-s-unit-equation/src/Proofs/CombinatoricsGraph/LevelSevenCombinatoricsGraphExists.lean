import Proofs.CoreArithmetic.CoreArithmeticNs2070CoreArithmeticOne

noncomputable section
namespace Arithmetic2.LevelSeven
open Classical Arithmetic2.CoreArithmeticNs2070

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def IsCombinatoricsGraphExistsPred26 (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure CombinatoricsGraphStruct30 : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def artinGaloisDef_26 (g : F) : F := D g / g
def combinatoricsGraphDef_306 (g h : F) : F := symbol D δ g h / 2
def sum_eq_lem_32 (g h : F) : F :=
  combinatoricsGraphDef_306 D δ g h ^ 2 + q g / g ^ 2 * artinGaloisDef_26 D h ^ 2 + q h / h ^ 2 * artinGaloisDef_26 D g ^ 2 + artinGaloisDef_26 D g * artinGaloisDef_26 D h
def size (g h : F) : Γ := max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)))
def complexAnalyticDef_2 : F := sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3)
def combinatoricsGraphDef_90 : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * sum_eq_lem_32 D δ q U b + b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) / (1 + b) ^ 2
def artinGaloisDef_1432 : F := artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 2 / u 3)

structure CoreArithmeticOneNs : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  core_arithmetic_exists_lem_1016 : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem w u ^ 2
def tensor_liouville_eq_lem : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def polynomial_rings_eq_lem_2 : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def det_deriv_eq_lem_6 : Γ := w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_le_lem w u ^ 4
def combinatoricsGraphDef_558 : F := (u 0 + u 1) * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def MatrixLinearExpansionNs : Prop := polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def prodDef_92 : Γ := if MatrixLinearExpansionNs D w u then w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7) * norm_le_lem w u ^ 3
  else if w (u 0) = norm_le_lem w u then det_deriv_eq_lem_6 D w δ u else det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 u)
def combinatoricsGraphDef_342 : Γ := max (max ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
    (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7))
  (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8) (prodDef_92 D w δ u ^ 14))
def IsCombinatoricsGraphExistsPred20 : Prop := ∃ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u
def PolynomialRingsNs1248 : Γ := if h : IsCombinatoricsGraphExistsPred20 D w u then combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 h.choose u)
  else max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def IsCombinatoricsGraphLtPred2 (E : F) : Prop := (MatrixLinearExpansionNs D w u ∧ E = combinatoricsGraphDef_90 D δ q u / u 0) ∨ ((∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i u)) ∧
  ((w (u 0) = norm_le_lem w u ∧ E = complexAnalyticDef_2 D δ q u / u 0) ∨ (w (u 0) < norm_le_lem w u ∧ w (u 2) = norm_le_lem w u ∧ w (u 3) = norm_le_lem w u ∧
    E = u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2)))
def nu_2 (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def AbelianHeightsNs112 : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E → nu_2 w (u ∘ σ) E < PolynomialRingsNs1248 D w δ u
def IsCombinatoricsGraphLtPred26 : Prop := ∀ i j, w (u i + u j) < norm_le_lem w u

def ArtinGaloisStruct12 : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def complex_analytic_eq_lem_98 : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => artinGaloisDef_26 D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u)
def sum_eq_lem_2612 : Set F := IsPolynomialRingsLePred30 400 (complex_analytic_eq_lem_98 D δ u)

def matrixDef_726 (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ c.1) c.2
  then nu_2 w (u ∘ h.choose.1) h.choose.2 else 0
def combinatoricsGraphDef_6 : List F := [combinatoricsGraphDef_90 D δ q u, complexAnalyticDef_2 D δ q u,
  u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2,
  u 0 * artinGaloisDef_26 D (u 0 / u 3) ^ 7 - u 1 * artinGaloisDef_26 D (u 1 / u 3) ^ 7]
def combinatoricsGraphDef_446 : Set F := IsPolynomialRingsLePred30 400 (complex_analytic_eq_lem_98 D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ))
def nat_deg_exists_lem (i : Fin 4) : ℤ := IsPolynomialRingsIffPred48 (w (u i)) - IsPolynomialRingsIffPred48 (norm_le_lem w u)

end Arithmetic2.LevelSeven
