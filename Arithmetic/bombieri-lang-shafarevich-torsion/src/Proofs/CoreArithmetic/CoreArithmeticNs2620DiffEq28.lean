import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs2620CoreArithmetic1330
import Proofs.CoreArithmetic.CoreArithmeticNs2620DiffOnDiff
import Proofs.MatrixLinear.CoreArithmeticNs2184ArtinGaloisNe
import Proofs.ConvexMeasure.ConvexMeasureNs502MatrixEq1962
import Proofs.CoreArithmetic.ICoreArithmeticEq
import Proofs.CoreArithmetic.ICoreArithmeticLt
import Proofs.CoreArithmetic.PCoreArithmeticEq
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs2620

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem diff_eq_lem_28 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => ArtinGaloisNs2456 θ (z i) (z k)) := by
  simp only [ArtinGaloisNs2456, matrixLinearDef_212, sumDef_468, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem diff_on_diff_eq_lem_24 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => MatrixLinearNs1182 θ (z i) (z k)) (matrixLinearDef_730 n) := by
  have hD : DifferentiableOn ℂ discrDef_18 MatrixLinearNs4 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => discrDef_18 (z i)) (matrixLinearDef_730 n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => discrDef_18 (z k)) (matrixLinearDef_730 n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((diff_eq_lem_28 θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem core_arithmetic_eq_lem_25026 {n : ℕ} (X : ConvexMeasureNs30 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r))
    (hθ : ∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : ArtinGaloisNs1844 n) (γ γ' : Fin n → SL(2, ℤ)) (hg : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P))
    (hg' : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ' P)) {u : ℂ} (hu : u ∈ MatrixLinearNs4) :
    coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ' P) u = coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u := by
  have hcomp : ∀ v ∈ MatrixLinearNs4, arithmeticAction (γ' * γ⁻¹) (matrixLinearDef_112 γ P v) = matrixLinearDef_112 γ' P v := by
    intro v core_arithmetic_eq_lem_15176
    rw [MatrixLinearNs1636.core_arithmetic_eq_lem_12778 (γ' * γ⁻¹) γ P core_arithmetic_eq_lem_15176, inv_mul_cancel_right]
  have h_step_hyp_58940 : CoreArithmeticNs3170 X.α0 (fun v => arithmeticAction (γ' * γ⁻¹) (matrixLinearDef_112 γ P v)) :=
    MatrixLinearNs1636.matrix_linear_prop_lem_86 X.α0 hg' (fun v core_arithmetic_eq_lem_15176 => (hcomp v core_arithmetic_eq_lem_15176).symm)
  have hΓ : IsMatrixLinearEqPred1986 X.α0 (γ' * γ⁻¹) := diff_on_diff_eq_lem_14 n X.α0 (γ' * γ⁻¹) (matrixLinearDef_112 γ P) hg h_step_hyp_58940
  have h_step_hyp_24122 := core_arithmetic_eq_lem_22670 core_arithmetic_eq_lem_17432 n X i hi k hk hik θ h_step_hyp_47926 hθ (γ' * γ⁻¹) hΓ
  have h_step_hyp_20012 := matrix_linear_eq_lem_9692 θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => h_step_hyp_24122 p)
  have hz := PolynomialRingsNs360.I.CoreArithmeticNs2184.matrix_linear_mem_lem_678 γ P hu
  show MatrixLinearNs1182 θ (matrixLinearDef_112 γ' P u i) (matrixLinearDef_112 γ' P u k) = MatrixLinearNs1182 θ (matrixLinearDef_112 γ P u i) (matrixLinearDef_112 γ P u k)
  rw [← hcomp u hu]
  exact h_step_hyp_20012 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem core_arithmetic_eq_lem_23666 {n : ℕ} (X : ConvexMeasureNs30 n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r))
    (hθ : ∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : ArtinGaloisNs1844 n) (γ : Fin n → SL(2, ℤ)) (hg : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P)) {u : ℂ} (hu : u ∈ MatrixLinearNs4) :
    coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) (u + 1) = coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u := by
  have hg1 := matrix_linear_mem_lem_1492 n X.α0 γ P hg
  rw [← core_arithmetic_eq_lem_25026 X hi hk hik θ h_step_hyp_47926 hθ P γ _ hg hg1 hu]
  simp only [coreArithmeticDef_1330, PolynomialRingsNs360.I.CoreArithmeticNs2184.matrix_linear_eq_lem_6680]

def ArtinGaloisNs2700 {n : ℕ} (α0 : ArtinGaloisNs1844 n) (𝓑 : Set (ArtinGaloisNs1844 n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ MatrixLinearNs4 ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), CoreArithmeticNs3170 α0 (matrixLinearDef_112 γ' β) ∧
    ∃ u' ∈ R, α u = matrixLinearDef_112 γ' β u'}

theorem abs_mem_lem_154 (c : ℂ) : {w | w ∈ MatrixLinearNs4 ∧ artinGaloisDef_834 w = c}.Countable := by
  by_cases h : {w | w ∈ MatrixLinearNs4 ∧ artinGaloisDef_834 w = c}.Nonempty
  · obtain ⟨polynomial_rings_lt_lem_158, hw0, hj0⟩ := h
    have := PolynomialRingsNs360.I.ConvexMeasureNs502.matrix_eq_lem_1962
    refine (Set.countable_range fun g : SL(2, ℤ) => artin_galois_eq_zero_of_mvpoly_poly_lem_20 g polynomial_rings_lt_lem_158).mono ?_
    rintro w ⟨hw, hj⟩
    have h_step_hyp_38906 : discrDef_12 (⟨polynomial_rings_lt_lem_158, hw0⟩ : UpperHalfPlane) = discrDef_12 ⟨w, hw⟩ := by
      rw [← norm_iff_lem_6, ← norm_iff_lem_6]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 _ _ h_step_hyp_38906
    refine ⟨g, ?_⟩
    show artin_galois_eq_zero_of_mvpoly_poly_lem_20 g ((⟨polynomial_rings_lt_lem_158, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem core_arithmetic_exists_of_abs_lem {n : ℕ} (C : CoreArithmeticNs2430 n) (𝓑 : Set (ArtinGaloisNs1844 n)) (matrix_linear_eq_zero_lem_172 : Set (Fin n → ℂ))
    (hcov : C.V ⊆ matrix_linear_eq_zero_lem_172 ∪ ⋃ β ∈ 𝓑, artinGaloisDef_534 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ MatrixLinearNs4) (hW : matrixLinearDef_112 γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ MatrixLinearNs4) ∧ artinGaloisDef_534 z ∈ matrix_linear_eq_zero_lem_172}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, matrixLinearDef_112 γ P u = matrixLinearDef_112 γ' β u' := by
  have hz : ∀ j, matrixLinearDef_112 γ P u j ∈ MatrixLinearNs4 := Set.mem_univ_pi.1 (PolynomialRingsNs360.I.CoreArithmeticNs2184.matrix_linear_mem_lem_678 γ P hu)
  have hV : artinGaloisDef_534 (matrixLinearDef_112 γ P u) ∈ C.V := by
    have e : artinGaloisDef_534 (matrixLinearDef_112 γ P u) = artinGaloisDef_534 (P.β u) :=
      PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_19118 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 γ (fun j => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : artinGaloisDef_534 (matrixLinearDef_112 γ P u) ∉ matrix_linear_eq_zero_lem_172 := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', h_step_hyp_26858, rfl⟩, hx⟩ := h
    have h_step_hyp_46074 : ∀ j, ∃ g : SL(2, ℤ), matrixLinearDef_112 γ P u j = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (β.β u' j) := by
      intro j
      have hb := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β (artin_galois_le_lem_3008 h_step_hyp_26858) j
      have h_step_hyp_38906 : discrDef_12 (⟨β.β u' j, hb⟩ : UpperHalfPlane) = discrDef_12 ⟨matrixLinearDef_112 γ P u j, hz j⟩ := by
        rw [← norm_iff_lem_6, ← norm_iff_lem_6]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 _ _ h_step_hyp_38906
      refine ⟨g, ?_⟩
      show matrixLinearDef_112 γ P u j = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, ← hg]
    choose γ' hγ' using h_step_hyp_46074
    exact ⟨β, hβ, γ', u', h_step_hyp_26858, funext hγ'⟩

theorem core_arithmetic_prop_lem_194 {n : ℕ} (X : ConvexMeasureNs30 n) (𝓑 : Set (ArtinGaloisNs1844 n)) (h_finite_hyp_156 : 𝓑.Finite)
    (h_mem_hyp_1504 : ∀ β ∈ 𝓑, Over β X.C) (matrix_linear_eq_zero_lem_172 : Set (Fin n → ℂ)) (hV0 : matrix_linear_eq_zero_lem_172.Finite)
    (hcov : X.C.V ⊆ matrix_linear_eq_zero_lem_172 ∪ ⋃ β ∈ 𝓑, artinGaloisDef_534 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n)
    (hP : Over P X.C) (hg : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ P)) : (ArtinGaloisNs2700 X.α0 𝓑 (matrixLinearDef_112 γ P)).Countable := by
  classical
  have := PolynomialRingsNs360.I.ConvexMeasureNs502.matrix_eq_lem_1962
  have : Countable 𝓑 := h_finite_hyp_156.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ MatrixLinearNs4) ∧ artinGaloisDef_534 z ∈ matrix_linear_eq_zero_lem_172} with h_eq_hyp_5796
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => abs_mem_lem_154 (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨artinGaloisDef_534 z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (matrixLinearDef_112 γ P) (fun p => matrixLinearDef_112 p.1 p.2.1)
  have hA : ∀ m, IsMvpolyPolyCoeffEqZeroPred2 X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, h_mem_hyp_1504 _ p.2.2, rfl⟩
  let WittSubspaceNs304 : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    matrixLinearDef_112 γ P u = matrixLinearDef_112 p.1 p.2.1 v
  have h_step_hyp_10822 : ∀ u ∈ MatrixLinearNs4, matrixLinearDef_112 γ P u ∉ W → WittSubspaceNs304 u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', h_step_hyp_26858, he⟩ := core_arithmetic_exists_of_abs_lem X.C 𝓑 matrix_linear_eq_zero_lem_172 hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', h_step_hyp_26858, he⟩
  let pick : ℂ → ι := fun u => if h : WittSubspaceNs304 u then some (Classical.choose h) else none
  have h_step_hyp_12568 : ∀ u, (h : WittSubspaceNs304 u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have h_mem_hyp_3572 : ∀ u ∈ MatrixLinearNs4, matrixLinearDef_112 γ P u ∉ W → ∃ v ∈ MatrixLinearNs4, A (pick u) v = matrixLinearDef_112 γ P u := by
    intro u hu hW'
    have h := h_step_hyp_10822 u hu hW'
    obtain ⟨v, h_mem_hyp_3984, core_arithmetic_eq_lem_15176⟩ := Classical.choose_spec h
    refine ⟨v, artin_galois_le_lem_3008 h_mem_hyp_3984, ?_⟩
    rw [h_step_hyp_12568 u h]
    exact core_arithmetic_eq_lem_15176.symm
  have hS : X.C.S.Nonempty := X.val_fld_3680.mono X.val_fld_6340
  have hc := abs_mem_lem_322 n X.C X.α0 (matrixLinearDef_112 γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W MatrixLinearNs4 pick hW
    subset_rfl h_mem_hyp_3572
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', h_step_hyp_58940⟩ := hcon
  have h := h_step_hyp_10822 u hu hW'
  obtain ⟨v, h_mem_hyp_3984, core_arithmetic_eq_lem_15176⟩ := Classical.choose_spec h
  rw [h_step_hyp_12568 u h] at h_step_hyp_58940
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, h_step_hyp_58940,
    v, h_mem_hyp_3984, core_arithmetic_eq_lem_15176⟩


theorem core_arithmetic_eq_lem_3716 (hC : IsDiffOnDiffNormExistsPred8) : PolynomialRingsNs360.I.IsMatrixLinearEqZeroPred8 := by
  intro n X i hi k hk hik θ h_step_hyp_47926 hθ
  classical
  have hS : X.C.S.Nonempty := X.val_fld_3680.mono X.val_fld_6340
  obtain ⟨𝓑, h_step_hyp_59916, h_mem_hyp_1504, matrix_linear_eq_zero_lem_172, hV0, hcov⟩ := PolynomialRingsNs360.P.core_arithmetic_eq_lem_10996 n X.C hS
  set G : Set (ArtinGaloisNs1844 n) := {β | β ∈ 𝓑 ∧ ∃ γ, CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ β)} with h_step_hyp_17858
  have hGf : G.Finite := h_step_hyp_59916.subset fun β h => h.1
  let h_step_hyp_9052 : ArtinGaloisNs1844 n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 (h_step_hyp_9052 β) β) := by
    intro β hβ
    simp only [h_step_hyp_9052, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have h_exists_hyp_302 : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ MatrixLinearNs4, g (complexAnalyticDef_42 u) = coreArithmeticDef_1330 θ i k (matrixLinearDef_112 (h_step_hyp_9052 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := exp_norm_abs_le_lem_28 θ i k (h_step_hyp_9052 β) β
    exact hC _ K (PolynomialRingsNs360.I.CoreArithmeticNs2184.diff_on_diff_eq_lem_10 ⟨_, β, h_mem_hyp_1504 β hβ.1, rfl⟩ (diff_on_diff_eq_lem_24 θ i k))
      (fun u hu => core_arithmetic_eq_lem_23666 X hi hk hik θ h_step_hyp_47926 hθ β (h_step_hyp_9052 β) (hγs β hβ) hu) hK
  choose! g hgd IsSumExistsPred28 using h_exists_hyp_302
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq h_step_hyp_48790 using hmax
  have h_ne_zero_hyp_124 : ¬ MatrixLinearNs4.Countable :=
    PolynomialRingsNs360.I.ConvexMeasureNs502.convex_measure_mem_lem_362 PolynomialRingsNs360.I.ConvexMeasureNs502.abs_lt_lem_74 ⟨Complex.I, by simp [MatrixLinearNs4]⟩
  have h_step_hyp_22106 : CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 1 X.α0) := by rw [matrix_linear_eq_lem_3610]; exact matrix_linear_eq_lem_8088 X.α0
  have h_nonempty_hyp_28 : G.Nonempty := by
    have hc := core_arithmetic_prop_lem_194 X 𝓑 h_step_hyp_59916 h_mem_hyp_1504 matrix_linear_eq_zero_lem_172 hV0 hcov 1 X.α0 X.val_fld_1804 h_step_hyp_22106
    have hns : ¬ MatrixLinearNs4 ⊆ ArtinGaloisNs2700 X.α0 𝓑 (matrixLinearDef_112 1 X.α0) := fun h => h_ne_zero_hyp_124 (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, combinatoricsGraphDef_132⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ' β) ∧
        ∃ u' ∈ R, matrixLinearDef_112 1 X.α0 u = matrixLinearDef_112 γ' β u' := by
      by_contra hcon
      exact combinatoricsGraphDef_132 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨h_le_hyp_11092, h_le_hyp_2972, h_step_hyp_42020⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf h_nonempty_hyp_28
  set M : ℝ := ‖g h_le_hyp_11092 (q h_le_hyp_11092)‖ with hM
  have h_norm_mem_hyp : ∀ β ∈ G, ∀ u' ∈ R, ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 (h_step_hyp_9052 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← IsSumExistsPred28 β hβ u' (artin_galois_le_lem_3008 hu')]
    have hq' : complexAnalyticDef_42 u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, exp_norm_eq_lem_42, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (h_step_hyp_48790 β hβ hq').trans (h_step_hyp_42020 β hβ)
  have h_step_hyp_46932 : ∀ (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n), ∀ u ∈ MatrixLinearNs4,
      u ∉ ArtinGaloisNs2700 X.α0 𝓑 (matrixLinearDef_112 γ P) → ‖coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u‖ ≤ M := by
    intro γ P u hu combinatoricsGraphDef_132
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), CoreArithmeticNs3170 X.α0 (matrixLinearDef_112 γ' β) ∧
        ∃ u' ∈ R, matrixLinearDef_112 γ P u = matrixLinearDef_112 γ' β u' := by
      by_contra hcon
      exact combinatoricsGraphDef_132 ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', h_step_hyp_26858, he⟩ := this
    have h_mem_hyp_2032 : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ P) u = coreArithmeticDef_1330 θ i k (matrixLinearDef_112 γ' β) u' := by
      simp only [coreArithmeticDef_1330, he]
    rw [e1, core_arithmetic_eq_lem_25026 X hi hk hik θ h_step_hyp_47926 hθ β (h_step_hyp_9052 β) γ' (hγs β h_mem_hyp_2032) hg' (artin_galois_le_lem_3008 h_step_hyp_26858)]
    exact h_norm_mem_hyp β h_mem_hyp_2032 u' h_step_hyp_26858
  have h_step_hyp_23802 := core_arithmetic_prop_lem_194 X 𝓑 h_step_hyp_59916 h_mem_hyp_1504 matrix_linear_eq_zero_lem_172 hV0 hcov (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092 (h_mem_hyp_1504 h_le_hyp_11092 h_le_hyp_2972.1) (hγs h_le_hyp_11092 h_le_hyp_2972)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g h_le_hyp_11092 q0‖ ≤ M := by
    intro q0 polynomial_rings_eq_lem_1442
    by_contra hlt
    push Not at hlt
    have h_step_hyp_25968 : ({0} ∪ complexAnalyticDef_42 '' ArtinGaloisNs2700 X.α0 𝓑 (matrixLinearDef_112 (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (h_step_hyp_23802.image complexAnalyticDef_42)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g h_le_hyp_11092) ⁻¹' Set.Ioi M) :=
      (hgd h_le_hyp_11092 h_le_hyp_2972).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨core_arithmetic_exists_lem_182, ⟨h_step_hyp_63472, h_step_hyp_31394⟩, h_step_hyp_22896⟩ :=
      (h_step_hyp_25968.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, polynomial_rings_eq_lem_1442, hlt⟩
    have h_ne_zero_hyp_226 : core_arithmetic_exists_lem_182 ≠ 0 := fun h => h_step_hyp_22896 (Or.inl h)
    set core_arithmetic_eq_lem_20322 := Function.Periodic.invQParam 1 core_arithmetic_exists_lem_182 with h_step_hyp_40554
    have he : complexAnalyticDef_42 core_arithmetic_eq_lem_20322 = core_arithmetic_exists_lem_182 := by
      rw [artin_galois_mem_lem_100]
      exact Function.Periodic.qParam_right_inv one_ne_zero h_ne_zero_hyp_226
    have hu2 : core_arithmetic_eq_lem_20322 ∈ MatrixLinearNs4 := by
      show 0 < core_arithmetic_eq_lem_20322.im
      rw [h_step_hyp_40554, Function.Periodic.im_invQParam]
      have h1 : ‖core_arithmetic_exists_lem_182‖ < 1 := by simpa [mem_ball, dist_zero_right] using h_step_hyp_63472
      have h2 : 0 < ‖core_arithmetic_exists_lem_182‖ := norm_pos_iff.2 h_ne_zero_hyp_226
      have h3 : Real.log ‖core_arithmetic_exists_lem_182‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have h_step_hyp_44008 : core_arithmetic_eq_lem_20322 ∉ ArtinGaloisNs2700 X.α0 𝓑 (matrixLinearDef_112 (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092) := fun h => h_step_hyp_22896 (Or.inr ⟨core_arithmetic_eq_lem_20322, h, he⟩)
    have hb := h_step_hyp_46932 (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092 core_arithmetic_eq_lem_20322 hu2 h_step_hyp_44008
    rw [← IsSumExistsPred28 h_le_hyp_11092 h_le_hyp_2972 core_arithmetic_eq_lem_20322 hu2, he] at hb
    exact absurd h_step_hyp_31394 (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd h_le_hyp_11092 h_le_hyp_2972) (closedBall_subset_ball hr1 (hq h_le_hyp_11092 h_le_hyp_2972)) (fun q hq => hball q hq)
  set κ : ℂ := g h_le_hyp_11092 (q h_le_hyp_11092) with hκ
  have h_mem_hyp_1904 : ∀ u ∈ MatrixLinearNs4, coreArithmeticDef_1330 θ i k (matrixLinearDef_112 (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092) u = κ := by
    intro u hu
    rw [← IsSumExistsPred28 h_le_hyp_11092 h_le_hyp_2972 u hu]
    exact hconst (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu)
  let F : (Fin n → ℂ) → ℂ := fun z => MatrixLinearNs1182 θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (matrixLinearDef_730 n) := (diff_on_diff_eq_lem_24 θ i k).sub_const κ
  have h0 : ∀ u ∈ MatrixLinearNs4, F (X.α0.β u) = 0 := by
    refine ((hγs h_le_hyp_11092 h_le_hyp_2972) F hF).1 fun u hu => ?_
    show coreArithmeticDef_1330 θ i k (matrixLinearDef_112 (h_step_hyp_9052 h_le_hyp_11092) h_le_hyp_11092) u - κ = 0
    rw [h_mem_hyp_1904 u hu, sub_self]
  obtain ⟨⟨h_mem_hyp_2934, PolynomialRingsNs244, -, hg1, e1, he1, hx1⟩, -⟩ := core_arithmetic_eq_lem_17432 n X i hi
  have h1 : ∀ u ∈ MatrixLinearNs4, coreArithmeticDef_1330 θ i k (matrixLinearDef_112 h_mem_hyp_2934 PolynomialRingsNs244) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have coreArithmeticDef_1336 : 1 ≤ PolynomialRingsNs244.e i := by
    have h := congrFun hx1 0
    simp only [matrixLinearDef_296, cont_measurable_norm_eq_lem, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have h_deriv_hyp_28 : PolynomialRingsNs244.e i = 0 := by omega
    rw [h_deriv_hyp_28] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := exp_norm_abs_le_lem_28 θ i k h_mem_hyp_2934 PolynomialRingsNs244
  have h_le_hyp_5262 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ MatrixLinearNs4 := by simp [MatrixLinearNs4, hy]
      have := hK coreArithmeticDef_1336 _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, h_le_hyp_5262, sub_zero] at this
  exact this

end

end PolynomialRingsNs360.I.CoreArithmeticNs2620
