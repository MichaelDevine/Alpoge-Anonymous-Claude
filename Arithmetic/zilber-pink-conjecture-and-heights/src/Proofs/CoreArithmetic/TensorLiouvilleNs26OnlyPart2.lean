module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2

@[expose] public section

open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.TensorLiouvilleNs26
open CoreArithmeticNs3666

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem core_arithmetic_eq_lem_23902 {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem core_arithmetic_eq_lem_4392 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    matrixMatrixDef_4 σ n κ x y = matrixMatrixDef_4 σ n 1 x y * κ := by
  unfold matrixMatrixDef_4
  by_cases hxy : x = y <;> simp [hxy]

theorem witt_subspace_eq_of_zmod_lem_30 {Γ : Type} [Fintype Γ] {E : Unit → towerBound → Γ} (h : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 (E ()) := by
  have h' := MatrixLinearNs370.convex_measure_iff_lem_316.1 h
  exact h'.1 ()

theorem core_arithmetic_le_lem_982 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) (A : ℝ≥0) :
    dist x (x.convex_measure_le_lem_8 A) ≤ 2 * dist x y + dist y (y.convex_measure_le_lem_8 A) := by
  have hlip : dist (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) ≤ dist x y := by
    simpa using (FilteredRingGrading.abs_integral_eq_lem_10 A).dist_le_mul x y
  have t1 := dist_triangle x y (x.convex_measure_le_lem_8 A)
  have t2 := dist_triangle y (y.convex_measure_le_lem_8 A) (x.convex_measure_le_lem_8 A)
  rw [dist_comm (y.convex_measure_le_lem_8 A) (x.convex_measure_le_lem_8 A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
  (hE : MatrixLinearNs1134 fun ω α => E α ω)
include h hE

theorem sum_eq_zero_lem_134 : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, CoreArithmeticNs3666.zero_smul']

theorem witt_subspace_eq_lem_1662 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem core_arithmetic_le_lem_6538 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).convex_measure_le_lem_8 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).convex_measure_le_lem_8 (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end PlacedTensorLiouville.Heights.TensorLiouvilleNs26
