import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpEqIntegrable
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.WittSubspaceNs398
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)

theorem abs_eq_zero_lem_88 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} (h : MatrixLinearNs1650.PolynomialRingsNs74 y) : y.integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, h]
  exact integral_id_gaussianReal

theorem abs_le_lem_442 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem witt_subspace_le_lem_1156 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} (h : MatrixLinearNs1650.PolynomialRingsNs74 y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.convex_measure_le_lem_8 A) y ≤ 2 * norm_integral_eq_of_measurable_lem y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := FilteredRingGrading.measurable_abs_integral_le_lem_2 A y
  rw [show y.schemes_curves_eq_lem_2 = _ from h, MatrixLinearNs1650.PolynomialRingsNs106.measurable_eq_lem_44 (norm_integral_eq_of_measurable_lem y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|norm_integral_eq_of_measurable_lem y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, norm_integral_eq_of_measurable_lem y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_eq_lem_248 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := abs_le_lem_442 hA' (norm_integral_eq_of_measurable_lem y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := integral_eq_lem_214 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ norm_integral_eq_of_measurable_lem y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * norm_integral_eq_of_measurable_lem y ^ 4 / A ^ 2 := by
      have : 0 ≤ norm_integral_eq_of_measurable_lem y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * norm_integral_eq_of_measurable_lem y ^ 2 / A) ^ 2 := by ring


theorem lin_indep_prop_lem_46 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (core_arithmetic_eq_lem_15176 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at core_arithmetic_eq_lem_15176 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := core_arithmetic_eq_lem_15176 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := core_arithmetic_eq_lem_15176 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem witt_subspace_prop_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittSubspaceNs46 p)} (h : IsFrame M) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) (χ : WittSubspaceNs46 p) :
    IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact lin_indep_prop_lem_46 h coeff_ne_zero_of_val_lem _

theorem witt_subspace_eq_lem_766 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : CoreArithmeticNs82 top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : coreArithmeticDef_198 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [coreArithmeticDef_198, hs.2]

theorem witt_subspace_mem_lem_264 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : CoreArithmeticNs82 top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
    coreArithmeticDef_198 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (coreArithmeticDef_198 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (coreArithmeticDef_198 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [coreArithmeticDef_198, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [coreArithmeticDef_198]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section CoreArithmeticNs920
variable {A : ConvexMeasureReductionNs} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem witt_subspace_eq_lem_1806 (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ) : polynomialRingsDef_1168 S a b = polynomialRingsDef_1168 S b a := by
  unfold polynomialRingsDef_1168
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : matrixMatrixDef_4 σ n S.κ y x = matrixMatrixDef_4 σ n S.κ x y := by
    unfold matrixMatrixDef_4
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem witt_subspace_eq_lem_2118 (S : CoreArithmeticNs106 A n) (a b : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S (fun x => a x - b x) (fun x => a x - b x) = polynomialRingsDef_1168 S a a + polynomialRingsDef_1168 S b b - 2 * polynomialRingsDef_1168 S a b := by
  have h : polynomialRingsDef_1168 S (fun x => a x - b x) (fun x => a x - b x) = polynomialRingsDef_1168 S a a - polynomialRingsDef_1168 S a b - polynomialRingsDef_1168 S b a + polynomialRingsDef_1168 S b b := by
    simp only [polynomialRingsDef_1168, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, witt_subspace_eq_lem_1806 S b a]
  ring

end CoreArithmeticNs920

theorem _root_.Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.witt_subspace_eq_lem_2036 : IsCoreArithmeticEqPred412 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).IsAbsExistsPred204
  have hip : ∀ a b, tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 w a P E) (S.IsConvexMeasureExistsPred2 w b P E) = polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 w a P E) = tac_step_4 S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [tac_step_4, h0, ← hip, convex_measure_eq_zero_lem_266, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have hnormal : ∀ a, MatrixLinearNs1650.PolynomialRingsNs74 (S.IsConvexMeasureExistsPred2 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, abs_eq_zero_lem_88 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [tac_step_4, witt_subspace_eq_lem_2118, ← hip, ← hip, ← hip, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, ← abs_le_lem_16, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, C.zmod_eq_lem_226 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab witt_subspace_eq_zero_lem_174
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw witt_subspace_eq_zero_lem_174
    rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, CoreArithmeticNs106.IsConvexMeasureExistsPred2, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) →
          S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.IsConvexMeasureExistsPred2 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : coreArithmeticDef_198 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [coreArithmeticDef_198]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, matrix_linear_nonempty_lem_12⟩ := ih
        set w₀ := coreArithmeticDef_198 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have coeff_ne_zero_of_val_lem : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l => P.2 (coreArithmeticDef_198 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : WittSubspaceNs46 P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
          rw [witt_subspace_mem_lem_264 hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, witt_subspace_eq_lem_766 hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold ConvexMeasureNs2250
          rw [mat]
          exact witt_subspace_prop_of_matrix_prime_lem frame coeff_ne_zero_of_val_lem _
        · rw [← matrix_linear_nonempty_lem_12 a cond, CoreArithmeticNs106.IsConvexMeasureExistsPred2, CoreArithmeticNs106.IsConvexMeasureExistsPred2, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.wittSubspaceDef_454 E _ a (top b) (bot b) 0 _ coeff_ne_zero_of_val_lem hU frame fun m => by simpa using hl m
    have e : coreArithmeticDef_198 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = coreArithmeticDef_198 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact witt_subspace_le_lem_1156 (hnormal a) hx

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.WittSubspaceNs398
