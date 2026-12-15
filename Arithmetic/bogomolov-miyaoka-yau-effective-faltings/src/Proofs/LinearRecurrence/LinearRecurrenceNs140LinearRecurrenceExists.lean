import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.CoreArithmetic.CoreArithmeticNs290CoreArithmeticExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs964CardLePred70
import Proofs.CoreArithmetic.CoreArithmeticNs3586CoreArithmeticNe

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Order CoreArithmeticNs52 Complex

private theorem linear_recurrence_exists_of_cont_lem (hH : ContStruct8) {d : ℕ} (R : ArtinGaloisNs14 d) (x : ℝ × ℝ → ConvexMeasureNs18 d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.CoreArithmeticNs212 d)) (hg : ComplexAnalyticNs154 R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, ComplexAnalyticNs154 R.K (fun θ => x (θ, 0)) g₁ ∧ ComplexAnalyticNs154 R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (ConvexMeasureNs18 d) (MulAut (Order.CoreArithmeticNs212 d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem cont_prod_eq_of_inj_lem (hN : IsAnalyticNatDegNormEventuallyPred) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (IsConvexMeasureExistsPred82 : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → ConvexMeasureNs18 d, Continuous x ∧ ∀ t, coeff_le_lem_2 (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_18768⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => h_step_hyp_18768 (Z t)⟩
  · show (coeff_le_lem_2 (v (Z t))).Separable
    rw [h_step_hyp_18768]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp core_arithmetic_eq_lem_15176.continuousOn).comp IsConvexMeasureExistsPred82).subtype_mk _

private theorem linear_recurrence_eq_lem_18 (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem linear_recurrence_eq_lem_284 : IsCoreArithmeticEqPred1674 := by
  intro hH hN hC hB d R y hy hinj core_arithmetic_eq_of_has_deriv_lem_2
  obtain ⟨ω, hω⟩ := CoreArithmeticNs3586.tensor_liouville_exists_lem_56 y hy hinj core_arithmetic_eq_of_has_deriv_lem_2
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, h_le_hyp_1782, hHL, hY⟩ := hr
  intro m x g h_step_hyp_18768 h_step_hyp_59684
  obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_32108, h_exists_hyp_348, prop_fld_1074, h_le_hyp_1588⟩ := hY m
  have hmi : ∀ a b : ConvexMeasureNs18 d, coeff_le_lem_2 a.1 = coeff_le_lem_2 b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have h_lt_hyp_50 : ∀ l < L, ∀ x' : ℝ → ConvexMeasureNs18 d, (∀ θ, coeff_le_lem_2 (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', ComplexAnalyticNs154 R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.CoreArithmeticNs212 d)) (x₂ : ℝ → ConvexMeasureNs18 d), Continuous x₂ ∧
        (∀ θ, coeff_le_lem_2 (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ ComplexAnalyticNs154 R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ IsCombinatoricsGraphEqPred20 col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have h_step_hyp_45838 : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have h_mem_hyp_1064 : Continuous T := by
      have := h_exists_hyp_348 l
      fun_prop
    have h_eq_hyp_5220 : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((h_le_hyp_1588 l h_step_hyp_45838 θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra coeff_ne_zero_of_val_lem
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply coeff_ne_zero_of_val_lem
        apply (h_le_hyp_1588 l h_step_hyp_45838 θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((h_le_hyp_1588 l h_step_hyp_45838 θ.2).2 i).2 j hh
        have hi := h_eq_hyp_5220 θ i
        have hj := h_eq_hyp_5220 θ j
        have sum_le_lem_556 := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at sum_le_lem_556 rj
        rw [hij] at sum_le_lem_556 hi
        rcases hs with hs | hs <;> · rw [abs_le] at sum_le_lem_556 rj; linarith
    obtain ⟨sqrtDef_2, h_step_hyp_16180, h_mem_hyp_1330⟩ := cont_prod_eq_of_inj_lem hN T h_mem_hyp_1064 hTi
    have hdiag : x' = fun θ => sqrtDef_2 (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', h_mem_hyp_1330]
      simp [hT]
    have hper : ∀ a b : ℝ, sqrtDef_2 (a + 2 * Real.pi, b) = sqrtDef_2 (a, b) ∧ sqrtDef_2 (a, b + 2 * Real.pi) = sqrtDef_2 (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [h_mem_hyp_1330, h_mem_hyp_1330]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, linear_recurrence_eq_lem_18]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [prop_fld_1074 l b, ← linear_recurrence_eq_lem_18 m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := linear_recurrence_exists_of_cont_lem hH R sqrtDef_2 h_step_hyp_16180
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => sqrtDef_2 (0, θ), h_step_hyp_16180.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [h_mem_hyp_1330, h_step_hyp_32108]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((h_le_hyp_1588 l h_step_hyp_45838 0).2 i).2 j hij
        have hi := ((h_le_hyp_1588 l h_step_hyp_45838 0).2 i).1
        have hj := ((h_le_hyp_1588 l h_step_hyp_45838 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have h_step_hyp_53306 : ∀ θ : ℝ, coeff_le_lem_2 (sqrtDef_2 (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [h_mem_hyp_1330]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, h_step_hyp_57022, hrel⟩ := CombinatoricsGraphNs964.mono_prop_of_cont_inj_lem hB R (fun θ => sqrtDef_2 (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (h_step_hyp_16180.comp (by fun_prop)) (h_le_hyp_1588 l h_step_hyp_45838 0).1 hsep h_step_hyp_53306 hg₁
      refine ⟨col, hcol, h_step_hyp_57022, fun p q i j hp hq => ?_⟩
      have h_step_hyp_49946 : x' 0 = sqrtDef_2 (0, 0) := by rw [hdiag]
      rw [h_step_hyp_49946] at hp hq
      exact hrel p q i j hp hq
  have h_le_hyp_8420 : ∀ k, k ≤ L → ∀ x' : ℝ → ConvexMeasureNs18 d, Continuous x' →
      (∀ θ, coeff_le_lem_2 (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', ComplexAnalyticNs154 R.K x' g' →
      ∃ matrix_linear_eq_zero_lem_982 : List (MulAut (Order.CoreArithmeticNs212 d)), (∀ ψ ∈ matrix_linear_eq_zero_lem_982, ∃ col', Monotone col' ∧ IsCombinatoricsGraphEqPred20 col' m ψ) ∧
        g' = matrix_linear_eq_zero_lem_982.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact CoreArithmeticNs290.core_arithmetic_eq_of_cont_norm_lem hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((h_le_hyp_1588 L le_rfl θ).2 i).1)
        (fun i j hij => ((h_le_hyp_1588 L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_step_hyp_57022, -⟩ := h_lt_hyp_50 (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨matrix_linear_eq_zero_lem_982, h_step_hyp_42906, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨matrix_linear_eq_zero_lem_982 ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact h_step_hyp_42906 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, h_step_hyp_57022⟩
  have hr0 : ∀ θ, coeff_le_lem_2 (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [h_mem_hyp_2608]; exact h_step_hyp_18768 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_step_hyp_57022, hrel⟩ := h_lt_hyp_50 0 hL x hr0 g h_step_hyp_59684
  obtain ⟨matrix_linear_eq_zero_lem_982, h_step_hyp_42906, rfl⟩ := h_le_hyp_8420 (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, matrix_linear_eq_zero_lem_982, rfl, hcol, h_step_hyp_57022, h_step_hyp_42906, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [h_mem_hyp_2608]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, h_le_hyp_1782]

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
