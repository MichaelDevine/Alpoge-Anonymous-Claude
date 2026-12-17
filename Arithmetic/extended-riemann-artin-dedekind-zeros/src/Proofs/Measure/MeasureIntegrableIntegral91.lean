module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero8
public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]

theorem aux_sym_75 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable_mul (aux_lem_1879 x y)

theorem integral_eq_lem_114 (x : aux_sym_6440 L) : aux_sym_7623 x x = ∫ a, a ^ 2 ∂x.aux_decl_3 := by
  rw [aux_sym_7623, aux_eq_lem_8437, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem integral_eq_lem_7 (x y : aux_sym_6440 L) : aux_sym_7623 x x = ∫ p, p.1 ^ 2 ∂aux_decl_825 x y := by
  rw [integral_eq_lem_114, ← aux_eq_lem_11641 x y, integral_map (by fun_prop) (by fun_prop)]

theorem integral_eq_lem_15 (x y : aux_sym_6440 L) : aux_sym_7623 y y = ∫ p, p.2 ^ 2 ∂aux_decl_825 x y := by
  rw [integral_eq_lem_114, ← aux_eq_lem_6242 x y, integral_map (by fun_prop) (by fun_prop)]

theorem integral_lem_13 (x y : aux_sym_6440 L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂aux_decl_825 x y =
      α * aux_sym_7623 x x + β * aux_sym_7623 y y + γ * aux_sym_7623 x y := by
  have h1 := ((aux_lem_11108 x y).integrable_sq).const_mul α
  have h2 := ((aux_lem_1879 x y).integrable_sq).const_mul β
  rw [integral_add (h1.fun_add h2) ((aux_sym_75 x y).const_mul γ), integral_add h1 h2]
  simp only [integral_const_mul, ← integral_eq_lem_7 x y, ← integral_eq_lem_15 x y]
  rfl

private theorem integral_lem {x y : aux_sym_6440 L} {f : ℝ × ℝ → ℝ} (α β γ : ℝ)
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂aux_decl_825 x y = α * aux_sym_7623 x x + β * aux_sym_7623 y y + γ * aux_sym_7623 x y := by
  simp_rw [h, integral_lem_13]

theorem dist_eq_lem_85 (x y : aux_sym_6440 L) : dist x y ^ 2 = aux_sym_7623 x x + aux_sym_7623 y y - 2 * aux_sym_7623 x y := by
  rw [aux_sym_4449, integral_lem 1 1 (-2) fun _ => by ring]
  ring

theorem eq_of_nnreal_lem_257 (s t : ℝ≥0) (x y : aux_sym_6440 L) : aux_sym_7623 (aux_sym_226 s x) (aux_sym_226 t y) = s * t * aux_sym_7623 x y := by
  rw [aux_sym_7623, eq_of_nnreal_lem_490, integral_map (by fun_prop) (by fun_prop),
    integral_lem 0 0 (s * t) fun _ => by ring]
  ring

theorem aux_eq_lem_15952 (x : aux_sym_6440 L) : aux_sym_226 1 x = x :=
  aux_eq_lem_550 dense_univ fun a _ => by simp [eq_of_nnreal_lem_444 one_ne_zero]

theorem aux_eq_lem_4879 (x : aux_sym_6440 L) : aux_sym_226 0 x = const 0 :=
  aux_eq_lem_550 dense_univ fun a _ => by simp [aux_lem_33349]

theorem eq_of_nnreal_lem_37 (t : ℝ≥0) (x y : aux_sym_6440 L) : aux_sym_7623 x (aux_sym_226 t y) = t * aux_sym_7623 x y := by
  simpa [aux_eq_lem_15952] using eq_of_nnreal_lem_257 1 t x y

theorem aux_eq_zero_lem_2041 (x : aux_sym_6440 L) : aux_sym_7623 x (const 0) = 0 := by
  simpa [aux_eq_lem_4879] using eq_of_nnreal_lem_37 0 x x

theorem dist_eq_lem_105 (x : aux_sym_6440 L) : dist x (const 0) ^ 2 = aux_sym_7623 x x := by
  simp [dist_eq_lem_85, aux_eq_zero_lem_2041]

theorem aux_eq_lem_13937 (x y : aux_sym_6440 L) :
    aux_sym_7623 (aux_sym_39 x y) (aux_sym_39 x y) = aux_sym_7623 x x + aux_sym_7623 y y + 2 * aux_sym_7623 x y := by
  rw [integral_eq_lem_114, aux_lem_28969, integral_map (by fun_prop) (by fun_prop),
    integral_lem 1 1 2 fun _ => by ring]
  ring

theorem aux_eq_lem_8592 (x y : aux_sym_6440 L) : aux_sym_7623 x (aux_sym_39 x y) = aux_sym_7623 x x + aux_sym_7623 x y := by
  rw [aux_sym_7623, aux_lem_26793, integral_map (by fun_prop) (by fun_prop),
    integral_lem 1 0 1 fun _ => by ring]
  ring

theorem aux_lem_152 : AuxNs355 (aux_sym_6440 L) := by
  have : CompleteSpace (aux_sym_6440 L) := aux_lem_277
  refine AuxNs355.of_dist_lem_16 aux_lem_30340 fun x hx y hy =>
    ⟨aux_sym_226 (1 / 2) (aux_sym_39 x y), fun z _ => ?_⟩
  have := aux_le_lem_2079 z hx hy
  simp only [dist_eq_lem_85]
  rw [eq_of_nnreal_lem_257, eq_of_nnreal_lem_37, aux_eq_lem_13937]
  push_cast
  linarith

theorem aux_eq_lem_6447 (s t : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_226 (s * t) x = aux_sym_226 s (aux_sym_226 t x) := by
  refine aux_eq_lem_550 dense_univ fun a _ => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [aux_lem_33349]
  have := not_le.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs))
  by_cases ht : t = 0 <;> simp [aux_lem_33349, hs, ht, this, aux_sym_7735, div_div, div_nonpos_iff]

theorem dist_eq_of_nnreal_lem_5 (t : ℝ≥0) (x y : aux_sym_6440 L) : dist (aux_sym_226 t x) (aux_sym_226 t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_eq_lem_85, dist_eq_lem_85, eq_of_nnreal_lem_257, eq_of_nnreal_lem_257, eq_of_nnreal_lem_257]
  ring

theorem dist_eq_of_nnreal_lem_13 (s t : ℝ≥0) (x : aux_sym_6440 L) :
    dist (aux_sym_226 s x) (aux_sym_226 t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, dist_eq_lem_105, dist_eq_lem_85, eq_of_nnreal_lem_257, eq_of_nnreal_lem_257, eq_of_nnreal_lem_257]
  ring

theorem dist_eq_lem_28 (x y : aux_sym_6440 L) : dist x (aux_sym_226 (1 / 2) (aux_sym_39 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_eq_lem_85, dist_eq_lem_85, eq_of_nnreal_lem_257, eq_of_nnreal_lem_37, aux_eq_lem_13937, aux_eq_lem_8592]
  push_cast
  ring

end aux_sym_6440.AuxNs6457
end aux_sym_4249
