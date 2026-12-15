module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ κ₁ : ℝ}
  {l : ℝ≥0} {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → towerBound → ZMod (p ^ n)}

def coreArithmeticDef_610 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q =>
  if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem core_arithmetic_eq_zero_lem_144 (α : τ) : coreArithmeticDef_610 n α 0 = 0 := by
  funext q
  simp [coreArithmeticDef_610]

omit [Fintype τ] in
theorem core_arithmetic_eq_zero_lem_1048 (α : τ) (i : Fin n) : coreArithmeticDef_610 n α (i + 1) = Pi.single (α, i) 1 := by
  funext q
  simp [coreArithmeticDef_610, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : Heights.ZmodZmodStruct ζ κ κ₁ l) (hE : MatrixLinearNs1134 fun ω α => E α ω)
include h hE

theorem sum_eq_zero_lem_134 : ζ E 0 = 0 := by
  simpa using h.smul E 0 0 hE

theorem sum_mem_lem_702 {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = core_arithmetic_prop_lem_1546 s fun k => ζ E (a k) := by
  rw [core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simpa using sum_eq_zero_lem_134 h hE
  | cons k l ih => simp [h.add E _ _ hE, ih]

theorem core_arithmetic_eq_lem_15962 (α : τ) (i : Fin n) :
    ζ E (coreArithmeticDef_610 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  rw [core_arithmetic_eq_zero_lem_1048, h.sub E (⟨fun _ => α, fun _ _ _ => rfl⟩ : Unit ↪ τ) _ hE fun q hq => ?_]
  · congr 1
    funext q
    simp [Pi.single_apply, Prod.ext_iff]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨(), rfl⟩

theorem core_arithmetic_le_lem_224 (a b c : τ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (ζ E a) (ζ E (b + c)) = tensorLiouvilleDef_126 (ζ E a) (ζ E b) + tensorLiouvilleDef_126 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_12212 (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n α i)) (ζ E (coreArithmeticDef_610 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  obtain _ | i := i
  · simp [core_arithmetic_eq_zero_lem_144, sum_eq_zero_lem_134 h hE]
  obtain _ | k := k
  · simp [core_arithmetic_eq_zero_lem_144, sum_eq_zero_lem_134 h hE]
  rw [show coreArithmeticDef_610 n α (i + 1) = _ from core_arithmetic_eq_zero_lem_1048 α ⟨i, hi⟩,
    show coreArithmeticDef_610 n γ (k + 1) = _ from core_arithmetic_eq_zero_lem_1048 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Fintype.sum_eq_single (α, ⟨i, hi⟩) fun x hx => by simp [hx],
    Fintype.sum_eq_single (γ, ⟨k, hk⟩) fun y hy => by simp [hy]]
  simp [Heights.matrixMatrixDef_4, min_add_add_right]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192
