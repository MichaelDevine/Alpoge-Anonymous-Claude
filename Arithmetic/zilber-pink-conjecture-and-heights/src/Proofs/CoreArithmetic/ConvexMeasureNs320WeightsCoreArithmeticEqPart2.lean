module
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs320
open CoreArithmeticNs3666 MatrixLinearNs370

section Weights
variable {n : ℕ} {σ : Type}
def core_arithmetic_eq_lem_2052 (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem core_arithmetic_eq_lem_10880 (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem sum_le_lem_662 (s t : σ → ℝ≥0) : core_arithmetic_eq_lem_2052 n (s + t) = core_arithmetic_eq_lem_2052 n s + core_arithmetic_eq_lem_2052 n t := by
  funext q
  simp only [core_arithmetic_eq_lem_2052, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_le_lem_64 : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [core_arithmetic_eq_lem_10880]
theorem sum_lt_lem_50 (κ : ℝ) : mass_2 n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [mass_2]
  | succ n => simp [mass_2, core_arithmetic_eq_lem_10880, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem sum_eq_lem_1260 [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (core_arithmetic_eq_lem_2052 n s x : ℝ) * matrixMatrixDef_4 σ n κ x y * core_arithmetic_eq_lem_2052 n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, core_arithmetic_eq_lem_2052, core_arithmetic_eq_lem_10880, matrixMatrixDef_4, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : SchemesCurvesNs758 W n) (E : towerBound → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem matrix_linear_iff_lem_780 {U : W.M.Sub Unit} (hU : U ∈ W.IsAbsExistsPred4) : U ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 Unit :=
  fun _ hε => ⟨U, CoreArithmeticNs170.ConvexMeasureNs104.gen hU, by rwa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_548]⟩
omit [NeZero p] in
private theorem core_arithmetic_eq_lem_17450 : IsConvexMeasureMemPred12 W (0 : W.M.F) := fun t => by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  · exact matrix_linear_iff_lem_780 W.convex_measure_mem_lem_316
  · exact matrix_linear_iff_lem_780 W.convex_measure_mem_lem_250
omit [NeZero p] in
theorem core_arithmetic_eq_lem_17170 (c : ℝ≥0) {Δ : Type} {Z : towerBound → Δ} (h : Loc Z) : IsConvexMeasureEqPred234 W Z (convexMeasureDef_462 W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [convexMeasureDef_462, CoreArithmeticNs3666.zero_smul']
      exact core_arithmetic_eq_lem_17450 t
    · rw [convexMeasureDef_462, FilteredRingGrading.convex_measure_eq_lem_7182 hc]
      exact matrix_linear_iff_lem_780 ⟨_, _, convex_measure_eq_lem_3392 h, rfl⟩
  · rw [convexMeasureDef_462, convex_measure_eq_lem_360, ← IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_5350 g h, hg]
omit [NeZero p] in
theorem zmod_eq_zero_lem_6 {Δ : Type} (Z : towerBound → Δ) : IsConvexMeasureEqPred234 W Z 0 := ⟨core_arithmetic_eq_lem_17450, fun g _ => convex_measure_eq_zero_lem_972 g⟩

variable (h : ZmodZmodStruct ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include hE
theorem sum_eq_zero_lem_134 : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, CoreArithmeticNs3666.zero_smul']
theorem sum_eq_lem_2068 (s t : σ → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E (core_arithmetic_eq_lem_2052 n s)) (ζ E (core_arithmetic_eq_lem_2052 n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, sum_eq_lem_1260]
theorem core_arithmetic_eq_lem_10506 (a b c : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E (b + c)) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) + CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem core_arithmetic_ne_lem_104 (α : σ) : ζ E (core_arithmetic_eq_lem_2052 n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have coeff_ne_zero_of_val_lem : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [core_arithmetic_eq_lem_2052, top, coeff_ne_zero_of_val_lem]

variable {Δ : Type} {Z : towerBound → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem core_arithmetic_eq_lem_16372 {u : W.M.F} (hu : IsConvexMeasureEqPred234 W Z u) (c : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E c ⊞₂ u) ^ 2 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E c) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (zmod_eq_zero_lem_6 Z)
  rwa [sum_eq_zero_lem_134 h hE, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at this
theorem core_arithmetic_eq_lem_4848 (hy : IsConvexMeasureEqPred234 W Z y) (hy' : IsConvexMeasureEqPred234 W Z y') (a b : σ × Fin n → ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) + CoreArithmeticNs3666.tensorLiouvilleDef_126 y y' := by
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126]
  rw [core_arithmetic_eq_lem_16372 h hE hi hy, core_arithmetic_eq_lem_16372 h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem core_arithmetic_eq_lem_1776 (hy : IsConvexMeasureEqPred234 W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : IsConvexMeasureEqPred234 W Z (0 : W.M.F) := zmod_eq_zero_lem_6 Z
  have core_arithmetic_ne_zero_lem_282 : ∀ c c' (u u' : W.M.F), IsConvexMeasureEqPred234 W Z u → IsConvexMeasureEqPred234 W Z u' →
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E c) (ζ E c') + CoreArithmeticNs3666.tensorLiouvilleDef_126 u u' :=
    fun c c' u u' hu hu' => core_arithmetic_eq_lem_4848 h hE hi hu hu' c c'
  have hz := sum_eq_zero_lem_134 h hE
  have e₁ : CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a ⊞₂ y) (ζ E b) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) := by
    simpa [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] using core_arithmetic_ne_zero_lem_282 a b y 0 hy h0
  have e₂ : CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E (a + b)) (ζ E a ⊞₂ y) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E (a + b)) (ζ E a) := by
    simpa [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578] using core_arithmetic_ne_zero_lem_282 (a + b) a 0 y h0 hy
  have e₃ : CoreArithmeticNs3666.tensorLiouvilleDef_126 y (ζ E a ⊞₂ y) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ^ 2 := by
    simpa [hz, CoreArithmeticNs3666.convex_measure_eq_lem_5090 0 y, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
      using core_arithmetic_ne_zero_lem_282 0 a y y hy hy
  have e₄ : CoreArithmeticNs3666.tensorLiouvilleDef_126 y (ζ E b) = 0 := by
    simpa [hz, CoreArithmeticNs3666.convex_measure_eq_lem_5090 0 y, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128]
      using core_arithmetic_ne_zero_lem_282 0 b y 0 hy h0
  have hab := core_arithmetic_eq_lem_10506 h hE (a + b) a b
  have hsq : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E (a + b)) ^ 2 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E b) ^ 2 +
      2 * CoreArithmeticNs3666.tensorLiouvilleDef_126 (ζ E a) (ζ E b) := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, core_arithmetic_eq_lem_10506 h hE, CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ E (a + b)),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ E (a + b)), core_arithmetic_eq_lem_10506 h hE, core_arithmetic_eq_lem_10506 h hE, CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ E b) (ζ E a)]
    ring
  have hw : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, core_arithmetic_eq_lem_16372 h hE hi hy, core_arithmetic_eq_lem_16372 h hE hi hy, e₁, hsq]
    ring
  apply CoreArithmeticNs3666.convex_measure_eq_lem_7478
  · exact ((pow_left_inj₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 hw).le
  · rw [core_arithmetic_eq_lem_16372 h hE hi hy]
    have i₁ := CoreArithmeticNs3666.convex_measure_le_lem_3684 (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := CoreArithmeticNs3666.convex_measure_le_lem_3684 y (ζ E a ⊞₂ y) (ζ E b)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ E a ⊞₂ y ⊞₂ ζ E b), CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at *
    linarith
end Family

section One
variable {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
include hE
theorem core_arithmetic_eq_lem_22922 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zeta ζ E) ^ 2 = n * κ := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, show zeta ζ E = ζ (fun _ : Unit => E) (core_arithmetic_eq_lem_2052 n 1) from rfl,
    sum_eq_lem_2068 h (witt_subspace_eq_of_zmod_lem_30 hE)]
  simp
theorem sqrt_eq_lem_10 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (zeta ζ E) = √(n * κ) := by
  rw [← core_arithmetic_eq_lem_22922 h hE, Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)]
theorem core_arithmetic_eq_lem_11646 (g : SchemesCurvesNs400) : g • zeta ζ E = zeta ζ (convex_measure_eq_lem_1760 g E) := h.zmod_eq_lem_226 (fun _ : Unit => E) _ g (witt_subspace_eq_of_zmod_lem_30 hE)
theorem zmod_eq_lem_262 {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 E Z) : IsConvexMeasureEqPred234 W Z (zeta ζ E) := by
  refine ⟨h.matrix_linear_mem_lem_128 (fun _ : Unit => E) _ (witt_subspace_eq_of_zmod_lem_30 hE), fun g hg => ?_⟩
  rw [core_arithmetic_eq_lem_11646 h hE]
  congr 1
  funext ω
  exact IsConvexMeasureExistsPred82 _ _ (congrFun hg ω)
theorem core_arithmetic_eq_of_zmod_lem_232 {Δ : Type} {Z : towerBound → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ convexMeasureDef_462 W l Z = zeta ζ E ⊞₂ convexMeasureDef_462 W l Z := h.zmod_fld_2 E Z f _ hE hi sum_le_lem_64
theorem core_arithmetic_le_of_zmod_lem_6 {E' : towerBound → ZMod (p ^ n)} (h_exp_le_hyp_114 : MatrixLinearNs1134 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_exp_le_hyp_114).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast sum_le_lem_64
    _ = l := mul_one _
theorem core_arithmetic_eq_lem_5878 {Δ : Type} {Z : towerBound → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (zeta ζ E) (convexMeasureDef_462 W c (mvpoly_poly_eq_lem_28 E Z)) = c * (n * κ₁) := by
  rw [show convexMeasureDef_462 W c (mvpoly_poly_eq_lem_28 E Z) = c • convexMeasureDef_462 W 1 (mvpoly_poly_eq_lem_28 E Z) by simp only [convexMeasureDef_462, one_smul],
    CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.zmod_fld E Z _ hE hi,
    sum_lt_lem_50]
end One

section Two
theorem core_arithmetic_eq_of_zmod_lem_170 {E : Fin 2 → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (core_arithmetic_eq_lem_2052 n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, sum_le_lem_662, h.add E _ _ hE, core_arithmetic_ne_lem_104 h hE, core_arithmetic_ne_lem_104 h hE]
theorem core_arithmetic_eq_of_zmod_lem_156 {A B : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : MatrixLinearNs1134 fun ω α => (![A, B] : Fin 2 → towerBound → ZMod (p ^ n)) α ω := prime_integral_eq_lem.2 hu
  have hSB : MatrixLinearNs1134 fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → towerBound → ZMod (p ^ n)) α ω :=
    prime_integral_eq_lem.2 (convex_measure_eq_lem_792 hu)
  have mvpoly_poly_ideal_exists_lem_42 : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → towerBound → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → towerBound → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.wittSubspaceDef_454 ![A, B] (core_arithmetic_eq_lem_2052 n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [mvpoly_poly_ideal_exists_lem_42] at this
  have l₁ := core_arithmetic_eq_of_zmod_lem_170 h hSB
  have l₂ := core_arithmetic_eq_of_zmod_lem_170 h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end PlacedTensorLiouville.Heights.ConvexMeasureNs320
