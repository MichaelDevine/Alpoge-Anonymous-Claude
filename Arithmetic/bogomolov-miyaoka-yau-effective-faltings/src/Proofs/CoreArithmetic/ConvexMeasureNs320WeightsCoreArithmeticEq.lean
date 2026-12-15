module

public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart24

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs320
open CoreArithmeticNs3666 MatrixLinearNs370

section Weights
variable {n : ℕ} {σ : Type}
def core_arithmetic_eq_lem_2052 (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem core_arithmetic_eq_lem_10880 (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem sum_le_lem_662 (s t : σ → ℝ≥0) : core_arithmetic_eq_lem_2052 n (s + t) = core_arithmetic_eq_lem_2052 n s + core_arithmetic_eq_lem_2052 n t := by
  funext q
  simp only [core_arithmetic_eq_lem_2052, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_le_lem_64 : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [core_arithmetic_eq_lem_10880]
theorem sum_lt_lem_50 (κ : ℝ) : mass_2 n κ (top n 1) = n * κ := by
  cases n <;> simp [mass_2, core_arithmetic_eq_lem_10880, apply_ite NNReal.toReal]
theorem sum_eq_lem_1260 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (core_arithmetic_eq_lem_2052 n s x : ℝ) * matrixMatrixDef_4 σ n κ x y * core_arithmetic_eq_lem_2052 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, core_arithmetic_eq_lem_2052, core_arithmetic_eq_lem_10880, apply_ite NNReal.toReal, matrixMatrixDef_4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : SchemesCurvesNs758 W n) (E : towerBound → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem core_arithmetic_eq_lem_17170 (c : ℝ≥0) {Δ : Type} {Z : towerBound → Δ} (h : Loc Z) : IsConvexMeasureEqPred234 W Z (convexMeasureDef_462 W c Z) :=
  ⟨(closed_abs_eq_lem_16 _).convex_measure_eq_lem_7182 c fun t => ConvexMeasureNs826.matrix_linear_exists_lem_1358 (.gen ⟨_, t, convex_measure_eq_lem_3392 h, rfl⟩),
    fun g hg => by rw [convex_measure_le_lem_3772 W g c h, hg]⟩
omit [NeZero p] in
theorem zmod_eq_zero_lem_6 {Δ : Type} (Z : towerBound → Δ) : IsConvexMeasureEqPred234 W Z 0 := ⟨(closed_abs_eq_lem_16 _).convex_measure_ne_zero_lem_168, fun g _ => convex_measure_eq_zero_lem_972 g⟩

variable (h : ZmodZmodStruct ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include hE
theorem sum_eq_zero_lem_134 : ζ E 0 = 0 := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem sum_eq_lem_2068 (s t : σ → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E (core_arithmetic_eq_lem_2052 n s)) (ζ E (core_arithmetic_eq_lem_2052 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, sum_eq_lem_1260]
theorem core_arithmetic_eq_lem_10506 (a b c : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E (b + c)) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) + CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem core_arithmetic_ne_lem_104 (α : σ) : ζ E (core_arithmetic_eq_lem_2052 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [core_arithmetic_eq_lem_2052, top, this]

variable {Δ : Type} {Z : towerBound → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem core_arithmetic_eq_lem_4848 (hy : IsConvexMeasureEqPred234 W Z y) (hy' : IsConvexMeasureEqPred234 W Z y') (a b : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) + CoreArithmeticNs3666.tensorLiouvilleDef_126 y y' := by
  have norm : ∀ a {y}, IsConvexMeasureEqPred234 W Z y → CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a ⊞₂ y) ^ 2 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (zmod_eq_zero_lem_6 Z)
    rwa [sum_eq_zero_lem_134 h hE, convex_measure_eq_lem_2852] at this
  rw [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem core_arithmetic_eq_lem_1776 (hy : IsConvexMeasureEqPred234 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => core_arithmetic_eq_lem_4848 h hE hi hy hy a
  have right := fun a b => core_arithmetic_eq_lem_4848 h hE hi hy (zmod_eq_zero_lem_6 Z) a b
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at right
  have add := core_arithmetic_eq_lem_10506 h hE (a + b) a b
  have sq : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266 (_ ⊞₂ y), left, left, right, convex_measure_eq_zero_lem_266 (ζ E (a + b)), h.add E a b hE,
      convex_measure_le_lem_3988, convex_measure_eq_zero_lem_266]
    ring
  refine (convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← convex_measure_eq_zero_lem_266, left, left, right, add]
  ring
end Family

section One
variable {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
include hE
theorem core_arithmetic_eq_lem_22922 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zeta ζ E) ^ 2 = n * κ := by
  simpa [convex_measure_eq_zero_lem_266] using! sum_eq_lem_2068 h (E := fun _ : Unit => E) (witt_subspace_eq_of_zmod_lem_30 hE) 1 1
theorem sqrt_eq_lem_10 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zeta ζ E) = √(n * κ) := by
  rw [← core_arithmetic_eq_lem_22922 h hE, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
theorem core_arithmetic_eq_lem_11646 (g : SchemesCurvesNs400) : g • zeta ζ E = zeta ζ (convex_measure_eq_lem_1760 g E) := h.zmod_eq_lem_226 _ _ g (witt_subspace_eq_of_zmod_lem_30 hE)
theorem zmod_eq_lem_262 {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 E Z) : IsConvexMeasureEqPred234 W Z (zeta ζ E) :=
  ⟨h.matrix_linear_mem_lem_128 _ _ (witt_subspace_eq_of_zmod_lem_30 hE), ConvexMeasureConeNs2.mono (fun g hg => by rw [core_arithmetic_eq_lem_11646 h hE, hg]) IsConvexMeasureExistsPred82⟩
theorem core_arithmetic_eq_of_zmod_lem_232 {Δ : Type} {Z : towerBound → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ convexMeasureDef_462 W l Z = zeta ζ E ⊞₂ convexMeasureDef_462 W l Z := h.zmod_fld_2 E Z f _ hE hi sum_le_lem_64
theorem core_arithmetic_le_of_zmod_lem_6 {E' : towerBound → ZMod (p ^ n)} (h_exp_le_hyp_114 : MatrixLinearNs1134 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_exp_le_hyp_114).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast sum_le_lem_64
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem core_arithmetic_eq_lem_5878 {Δ : Type} {Z : towerBound → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ E) (convexMeasureDef_462 W c (mvpoly_poly_eq_lem_28 E Z)) = c * (n * κ₁) := by
  have := h.zmod_fld E Z (fun q => top n 1 q.2) hE hi
  rw [convexMeasureDef_462, one_smul, sum_lt_lem_50] at this
  rw [convexMeasureDef_462, convex_measure_eq_lem_5064, ← this]
  rfl
end One

section Two
theorem core_arithmetic_eq_of_zmod_lem_170 {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (core_arithmetic_eq_lem_2052 n 1) := by
  rw [← core_arithmetic_ne_lem_104 h hE, ← core_arithmetic_ne_lem_104 h hE, ← h.add E _ _ hE, ← sum_le_lem_662]
  congr 2
  funext α
  fin_cases α <;> simp
theorem core_arithmetic_eq_of_zmod_lem_156 {A B : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : MatrixLinearNs1134 fun ω α => ![A, B] α ω := prime_integral_eq_lem.2 hu
  have h₂ : MatrixLinearNs1134 fun ω α => ![fun ω => A ω + B ω, B] α ω := prime_integral_eq_lem.2 (convex_measure_eq_lem_792 hu)
  refine (core_arithmetic_eq_of_zmod_lem_170 h h₂).trans (Eq.trans ?_ (core_arithmetic_eq_of_zmod_lem_170 h h₁).symm)
  rw [← h.wittSubspaceDef_454 ![A, B] (core_arithmetic_eq_lem_2052 n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end PlacedTensorLiouville.Heights.ConvexMeasureNs320
