import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs2184

open Metric Topology Filter
open scoped MatrixGroups

theorem artin_galois_ne_zero_of_matrix_det_lem (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at core_arithmetic_eq_of_has_deriv_lem_2
  have hd : g 1 1 = 0 := by exact_mod_cast core_arithmetic_eq_of_has_deriv_lem_2
  have diff_det_eq_of_matrix_lem_6 := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

theorem convex_measure_mem_lem_40 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z ∈ MatrixLinearNs4 := by
  have h : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 g ⟨z, hz⟩
  show 0 < (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem matrix_linear_eq_lem_6316 (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ MatrixLinearNs4) (hw : w ∈ MatrixLinearNs4) (h : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g w) :
    z = w := by
  have h1 : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 g ⟨z, hz⟩
  have h2 : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem diff_mem_lem_8 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) : DifferentiableAt ℂ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (artin_galois_ne_zero_of_matrix_det_lem g hz)

theorem polynomial_rings_mem_lem_578 {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ matrixLinearDef_730 n) :
    arithmeticAction γ z ∈ matrixLinearDef_730 n :=
  Set.mem_univ_pi.2 fun k => convex_measure_mem_lem_40 (γ k) (Set.mem_univ_pi.1 hz k)

theorem diff_on_diff_eq_lem_18 {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (arithmeticAction γ) (matrixLinearDef_730 n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (diff_mem_lem_8 (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem diff_mem_lem_4 : Differentiable ℂ complexAnalyticDef_42 := fun u => by unfold complexAnalyticDef_42; fun_prop

theorem diff_eq_lem_14 {n : ℕ} (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (complexAnalyticDef_42 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (complexAnalyticDef_42 u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (diff_mem_lem_4 u))

theorem diff_prop_lem_2 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) :
    DifferentiableAt ℂ (matrixLinearDef_112 γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (diff_mem_lem_8 (γ k) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k)).comp u (diff_eq_lem_14 P hu k)

theorem matrix_linear_mem_lem_678 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ MatrixLinearNs4) :
    matrixLinearDef_112 γ P u ∈ matrixLinearDef_730 n :=
  Set.mem_univ_pi.2 fun k => convex_measure_mem_lem_40 (γ k) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k)

theorem diff_on_diff_eq_lem_10 {n : ℕ} {C : CoreArithmeticNs2430 n} {α : ℂ → Fin n → ℂ} (hα : IsMvpolyPolyCoeffEqZeroPred2 C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (matrixLinearDef_730 n)) :
    DifferentiableOn ℂ (fun u => F (α u)) MatrixLinearNs4 := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (diff_prop_lem_2 γ P hu).differentiableWithinAt)
    (fun u hu => matrix_linear_mem_lem_678 γ P hu)

theorem matrix_linear_eq_zero_of_diff_on_diff_lem_2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f MatrixLinearNs4) {T : Set ℂ}
    (hT : T ⊆ MatrixLinearNs4) (h_mem_hyp_1064 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ MatrixLinearNs4, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ MatrixLinearNs4 ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact h_mem_hyp_1064 ((PolynomialRingsNs360.A.ComplexAnalyticNs116.abs_eq_zero_of_diff_on_diff_lem_2 f hf p hp hfp).mono hsub)

theorem matrix_linear_eq_zero_of_diff_on_diff_lem_4 {n : ℕ} {C : CoreArithmeticNs2430 n} {α α' : ℂ → Fin n → ℂ} (hα' : IsMvpolyPolyCoeffEqZeroPred2 C α')
    (hI : ¬ (α '' MatrixLinearNs4 ∩ α' '' MatrixLinearNs4).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (matrixLinearDef_730 n)) (h : ∀ u ∈ MatrixLinearNs4, F (α u) = 0) :
    ∀ u ∈ MatrixLinearNs4, F (α' u) = 0 := by
  refine matrix_linear_eq_zero_of_diff_on_diff_lem_2 (diff_on_diff_eq_lem_10 hα' hF) (T := {u | u ∈ MatrixLinearNs4 ∧ α' u ∈ α '' MatrixLinearNs4})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_30824⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, core_arithmetic_eq_lem_15176, h_step_hyp_30824⟩, rfl⟩
  · rintro u ⟨_, v, core_arithmetic_eq_lem_15176, hvu⟩
    rw [← hvu]
    exact h v core_arithmetic_eq_lem_15176

theorem abs_mem_lem_140 {n : ℕ} {C : CoreArithmeticNs2430 n} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u i = z}.Countable := by
  by_cases coeff_ne_zero_of_val_lem : {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := coeff_ne_zero_of_val_lem
  have hex : ∃ p ∈ MatrixLinearNs4, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (PolynomialRingsNs360.A.ComplexAnalyticNs116.abs_eq_zero_of_diff_on_diff_lem_2 (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((diff_eq_lem_14 P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, h_eq_hyp_7570⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact matrix_linear_eq_lem_6316 (γ i) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu i)
      (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu0 i) (h_eq_hyp_7570.trans hz.symm)

theorem abs_prop_lem_6 {n : ℕ} {C : CoreArithmeticNs2430 n} {α : ℂ → Fin n → ℂ} (hα : IsMvpolyPolyCoeffEqZeroPred2 C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ MatrixLinearNs4 ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u = z} ⊆ {u | u ∈ MatrixLinearNs4 ∧ matrixLinearDef_112 γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (abs_mem_lem_140 γ P hP hi (z i)).mono hsub

theorem matrix_linear_eq_lem_3910 (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g * ModularGroup.T ^ m) z = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (z + m) := by
  simp only [artin_galois_eq_zero_of_mvpoly_poly_lem_20, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem matrix_linear_eq_lem_6680 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (u : ℂ) :
    matrixLinearDef_112 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = matrixLinearDef_112 γ P (u + 1) := by
  funext k
  show artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ k) (P.β (u + 1) k)
  rw [matrix_linear_eq_lem_3910, ArtinGaloisNs1844.artin_galois_eq_lem_1792]
  push_cast
  rfl

end PolynomialRingsNs360.I.CoreArithmeticNs2184

namespace PolynomialRingsNs360.I

open PolynomialRingsNs360.I.CoreArithmeticNs2184

theorem matrix_linear_eq_lem_12510 : IsMatrixLinearIffPred18 := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' MatrixLinearNs4 ∩ α '' MatrixLinearNs4).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (matrixLinearDef_730 n) →
      ((∀ u ∈ MatrixLinearNs4, F (α u) = 0) ↔ ∀ u ∈ MatrixLinearNs4, F (α' u) = 0) :=
    fun F hF => ⟨matrix_linear_eq_zero_of_diff_on_diff_lem_4 hα' hI F hF, matrix_linear_eq_zero_of_diff_on_diff_lem_4 hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem matrix_linear_eq_lem_5646 : IsAbsMemPred14 := fun _ _ _ hα hS z => abs_prop_lem_6 hα hS z

theorem abs_mem_lem_322 : IsAbsExistsPred374 := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO h_mem_hyp_3572
  have hT : ∀ m ∈ {m : ι | ¬ CoreArithmeticNs3170 α0 (A m)}, {u | u ∈ MatrixLinearNs4 ∧ α u ∈ A m '' MatrixLinearNs4}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (matrix_linear_eq_lem_12510 n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => abs_prop_lem_6 hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have h_cont_hyp_88 : (⋃ z ∈ W, {u | u ∈ MatrixLinearNs4 ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => abs_prop_lem_6 hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ CoreArithmeticNs3170 α0 (A m)}, {u | u ∈ MatrixLinearNs4 ∧ α u ∈ A m '' MatrixLinearNs4}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (h_cont_hyp_88.union hBc).mono ?_
  rintro u ⟨h_mem_hyp_922, hu⟩
  by_cases h_mem_hyp_3224 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion h_mem_hyp_3224 ⟨hO h_mem_hyp_922, rfl⟩)
  · have h_step_hyp_23802 : ¬ CoreArithmeticNs3170 α0 (A (pick u)) := hu.resolve_left h_mem_hyp_3224
    obtain ⟨v, core_arithmetic_eq_lem_15176, hvu⟩ := h_mem_hyp_3572 u h_mem_hyp_922 h_mem_hyp_3224
    exact Or.inr (Set.mem_biUnion (x := pick u) h_step_hyp_23802 ⟨hO h_mem_hyp_922, v, core_arithmetic_eq_lem_15176, hvu⟩)

theorem diff_on_diff_eq_lem_14 : IsMatrixLinearEqPred1694 := by
  intro n α0 γ α hα h_ne_hyp_318 α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (arithmeticAction γ z)) (matrixLinearDef_730 n) :=
    hF.comp (diff_on_diff_eq_lem_18 γ) (fun z hz => polynomial_rings_mem_lem_578 γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (h_ne_hyp_318 F hF)

theorem matrix_linear_mem_lem_1492 : IsMatrixLinearEqPred872 := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ MatrixLinearNs4 := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [matrix_linear_eq_lem_6680, sub_add_cancel] at this
  · intro h1 u hu
    rw [matrix_linear_eq_lem_6680]
    have hu' : u + 1 ∈ MatrixLinearNs4 := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end PolynomialRingsNs360.I
