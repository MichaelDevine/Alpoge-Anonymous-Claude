import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2184ArtinGaloisNe
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs2184

open Metric Topology Filter
open scoped MatrixGroups

def IsCombinatoricsGraphEqZeroPred2 {n : ℕ} (X : ConvexMeasureNs30 n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : IsMvpolyPolyCoeffEqZeroPred2 X.C α ∧ CoreArithmeticNs3170 X.α0 α), (fun u => α u i) '' MatrixLinearNs4

theorem core_arithmetic_eq_lem_3182 {O : Set ℂ} (hO : IsOpen O) (coeff_ne_zero_of_val_lem : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO coeff_ne_zero_of_val_lem
  exact hx2 hx1

theorem cont_eq_lem_90 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (i : Fin n) :
    ContinuousOn (fun u => matrixLinearDef_112 γ P u i) MatrixLinearNs4 :=
  fun u hu => ((differentiableAt_pi.1 (diff_prop_lem_2 γ P hu) i).continuousAt).continuousWithinAt

theorem core_arithmetic_exists_lem_1238 (w : ℂ) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 1 w = w := by simp [artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem core_arithmetic_exists_lem_674 (h_step_hyp_43494 : PolynomialRingsNs360.P.WittSubspaceStruct134) {n : ℕ} (X : ConvexMeasureNs30 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (h_step_hyp_21172 : z0 ∈ MatrixLinearNs4) (hK : z0 ∈ closure (IsCombinatoricsGraphEqZeroPred2 X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (IsCombinatoricsGraphEqZeroPred2 X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, val_fld_1804, hcov, hsurj⟩ := h_step_hyp_43494 n X.C i hi z0 h_step_hyp_21172
  obtain ⟨b, h_subset_hyp_30, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have h_mem_hyp_3664 : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsMvpolyPolyCoeffEqZeroPred2 X.C α ∧ CoreArithmeticNs3170 X.α0 α),
      (fun u => α u i) '' MatrixLinearNs4 := h_subset_hyp_30
  obtain ⟨α, ⟨hα, h_step_hyp_58940⟩, h_step_hyp_42230⟩ := Set.mem_iUnion₂.1 h_mem_hyp_3664
  obtain ⟨u1, hu1, rfl⟩ := h_step_hyp_42230
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := MatrixLinearNs4 ∩ (fun u => matrixLinearDef_112 γ P u i) ⁻¹' ball z0 ρ with hN
  have h_step_hyp_12358 : IsOpen N :=
    (cont_eq_lem_90 γ P i).isOpen_inter_preimage PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792 isOpen_ball
  have h_mem_hyp_2896 : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have h_eq_hyp_2486 := abs_mem_lem_140 γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u i = z0} with hO
  have h_not_hyp_84 : ¬ O.Countable := by
    intro hc
    apply core_arithmetic_eq_lem_3182 h_step_hyp_12358 ⟨u1, h_mem_hyp_2896⟩
    refine (hc.union h_eq_hyp_2486).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have matrix_linear_exists_lem_288 : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      matrixLinearDef_112 γ P u = arithmeticAction γ' (β.β u') := by
    intro u hu
    have huH : u ∈ MatrixLinearNs4 := hu.1.1
    have coeff_ne_zero_of_val_lem : matrixLinearDef_112 γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (matrixLinearDef_112 γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (matrix_linear_mem_lem_678 γ P huH)
    · show artinGaloisDef_534 (arithmeticAction γ (P.β u)) ∈ X.C.V
      rw [PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_19118 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 γ
        (fun k => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => matrixLinearDef_112 m.2 m.1.1
  have hA : ∀ m, IsMvpolyPolyCoeffEqZeroPred2 X.C (A m) := fun m => ⟨m.2, m.1.1, val_fld_1804 _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ MatrixLinearNs4, A m v = matrixLinearDef_112 γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := matrix_linear_exists_lem_288 u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', artin_galois_le_lem_3008 hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => h_not_hyp_84 (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ MatrixLinearNs4, A m v = matrixLinearDef_112 γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick h_mem_hyp_3572 using hex
  have hc := PolynomialRingsNs360.I.abs_mem_lem_322 n X.C X.α0 (matrixLinearDef_112 γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ h_step_hyp_58940
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (h_mem_hyp_3572 u hu).2)
  obtain ⟨u, h_mem_hyp_922, hgu⟩ : ∃ u ∈ O, CoreArithmeticNs3170 X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (matrixLinearDef_112 γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ CoreArithmeticNs3170 X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact h_not_hyp_84 (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, core_arithmetic_eq_lem_15176, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsMvpolyPolyCoeffEqZeroPred2 X.C α ∧ CoreArithmeticNs3170 X.α0 α), (fun u => α u i) '' MatrixLinearNs4
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, core_arithmetic_eq_lem_15176, ?_⟩
    show artin_galois_eq_zero_of_mvpoly_poly_lem_20 ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(h_mem_hyp_3572 u h_mem_hyp_922).1, hvw]
    exact core_arithmetic_exists_lem_1238 w

theorem core_arithmetic_mem_lem_808 (h_step_hyp_43494 : PolynomialRingsNs360.P.WittSubspaceStruct134) {n : ℕ} (X : ConvexMeasureNs30 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ MatrixLinearNs4) (hK : z ∈ closure (IsCombinatoricsGraphEqZeroPred2 X i)) : z ∈ interior (closure (IsCombinatoricsGraphEqZeroPred2 X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := core_arithmetic_exists_lem_674 h_step_hyp_43494 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end PolynomialRingsNs360.I.CoreArithmeticNs2184

namespace PolynomialRingsNs360.I

open PolynomialRingsNs360.I.CoreArithmeticNs2184

theorem core_arithmetic_subset_lem_66 (h_step_hyp_43494 : PolynomialRingsNs360.P.WittSubspaceStruct134) : polynomialRingsDef_1182 := by
  intro n X i hi
  show MatrixLinearNs4 ⊆ closure (IsCombinatoricsGraphEqZeroPred2 X i)
  have hsub : closure (interior (closure (IsCombinatoricsGraphEqZeroPred2 X i))) ∩ MatrixLinearNs4 ⊆ interior (closure (IsCombinatoricsGraphEqZeroPred2 X i)) := by
    rintro z ⟨hz, h_mem_hyp_3410⟩
    exact core_arithmetic_mem_lem_808 h_step_hyp_43494 X hi h_mem_hyp_3410
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ MatrixLinearNs4 := by
    show 0 < Complex.I.im
    simp
  have h_mem_hyp_3410 : X.α0.β Complex.I i ∈ MatrixLinearNs4 := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 _ hI i
  have h_mem_hyp_1992 : X.α0.β Complex.I i ∈ IsCombinatoricsGraphEqZeroPred2 X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsMvpolyPolyCoeffEqZeroPred2 X.C α ∧ CoreArithmeticNs3170 X.α0 α), (fun u => α u i) '' MatrixLinearNs4
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨matrix_linear_eq_lem_8072 X.C X.α0 X.val_fld_1804, matrix_linear_eq_lem_8088 X.α0⟩, Complex.I, hI, rfl⟩
  have coeff_ne_zero_of_val_lem : (MatrixLinearNs4 ∩ interior (closure (IsCombinatoricsGraphEqZeroPred2 X i))).Nonempty :=
    ⟨_, h_mem_hyp_3410, core_arithmetic_mem_lem_808 h_step_hyp_43494 X hi h_mem_hyp_3410 (subset_closure h_mem_hyp_1992)⟩
  exact (PolynomialRingsNs360.A.ComplexAnalyticNs116.convex_abs_lt_lem.subset_of_closure_inter_subset isOpen_interior coeff_ne_zero_of_val_lem
    hsub).trans interior_subset

end PolynomialRingsNs360.I

