module
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearNs2920
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

open TopologicalSpace

variable {ι : Type}

private theorem deriv_eq_of_mvpoly_poly_lem_214 [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : ι → A)
    (P : MvPolynomial ι ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem deriv_tot_deg_lt_of_mvpoly_poly_lem_2 {P : MvPolynomial ι ℂ} {s : ι} (h : MvPolynomial.pderiv s P ≠ 0) :
    (MvPolynomial.pderiv s P).totalDegree < P.totalDegree := by
  have key : ∀ m ∈ (MvPolynomial.pderiv s P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single s 1 ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
    have hle := MvPolynomial.le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h)
  rw [MvPolynomial.totalDegree]
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key m hm))).2 key

private theorem deriv_exists_of_mvpoly_poly_lem_8 {P : MvPolynomial ι ℂ} (h : P.totalDegree ≠ 0) :
    ∃ s, MvPolynomial.pderiv s P ≠ 0 := by
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ P.support, m ≠ 0 := by
    by_contra! H
    refine h (Nat.eq_zero_of_le_zero ?_)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => by simp [H m hm]
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra! H
    exact hm0 (Finsupp.ext H)
  refine ⟨s, fun h0 => ?_⟩
  have hle : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hc := congrArg (fun q : MvPolynomial ι ℂ => q.coeff (m - Finsupp.single s 1)) h0
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle, AddMonoidAlgebra.coeff_zero] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) hc

private theorem polynomial_rings_eq_zero_of_witt_coeff_lem [Fintype ι] {U : Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ)))
    {a b : MatrixLinearNs2920 U} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : U, a.1 x ≠ 0 := by
    by_contra! H
    exact ha (Subtype.ext (funext H))
  set S : Set (ι → ℂ) := {y | ∀ᶠ z in nhds y, MatrixLinearNs2920.extend_2 b z = 0} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hxS : (x : ι → ℂ) ∈ S := by
    have hc : ContinuousAt (MatrixLinearNs2920.extend_2 a) x := (MatrixLinearNs2920.diff_prop_lem_32 a x.2).continuousAt
    have hax : MatrixLinearNs2920.extend_2 a x ≠ 0 := by rwa [MatrixLinearNs2920.matrix_linear_eq_lem_10724]
    filter_upwards [hc.eventually_ne hax, U.isOpen.mem_nhds x.2] with z hz h_mem_hyp_1992
    have h1 : a.1 ⟨z, h_mem_hyp_1992⟩ * b.1 ⟨z, h_mem_hyp_1992⟩ = 0 := congrArg (fun k : MatrixLinearNs2920 U => k.1 ⟨z, h_mem_hyp_1992⟩) h
    have e1 := MatrixLinearNs2920.matrix_linear_eq_lem_10724 a ⟨z, h_mem_hyp_1992⟩
    have e2 := MatrixLinearNs2920.matrix_linear_eq_lem_10724 b ⟨z, h_mem_hyp_1992⟩
    change MatrixLinearNs2920.extend_2 a z = _ at e1
    change MatrixLinearNs2920.extend_2 b z = _ at e2
    rw [← e1, ← e2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hz
  set T : Set (ι → ℂ) := {y | y ∈ U ∧ y ∉ S} with hT
  have h_coeff_sum_eq_hyp : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyS⟩
    obtain ⟨r, hr, h_poly_hyp_18⟩ := Metric.isOpen_iff.1 U.isOpen y hyU
    refine ⟨r, hr, fun z hz => ⟨h_poly_hyp_18 hz, fun h_step_hyp_3496 => hyS ?_⟩⟩
    let B : Opens (ι → ℂ) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
    have h_supp_subset_hyp_34 : Set.MapsTo id (B : Set (ι → ℂ)) U := fun w hw => h_poly_hyp_18 hw
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in nhds (⟨z, hz⟩ : B), MatrixLinearNs2920.extend_2 b w.1 = 0 :=
      (continuous_subtype_val.continuousAt (x := (⟨z, hz⟩ : B))).eventually h_step_hyp_3496
    have hg0 : MatrixLinearNs2920.matrixLinearDef_40 id contDiffOn_id h_supp_subset_hyp_34 b = 0 :=
      MatrixLinearNs2920.matrix_linear_eq_zero_of_convex_lem (convex_ball y r) _ ⟨z, hz⟩ (by
        filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw
        exact (MatrixLinearNs2920.matrix_linear_eq_lem_10724 b ⟨w.1, h_supp_subset_hyp_34 w.2⟩).symm.trans hw)
    filter_upwards [Metric.ball_mem_nhds y hr] with w hw
    have hw0 : b.1 ⟨w, h_poly_hyp_18 hw⟩ = 0 :=
      congrArg (fun k : MatrixLinearNs2920 B => k.1 ⟨w, hw⟩) hg0
    exact (MatrixLinearNs2920.matrix_linear_eq_lem_10724 b ⟨w, h_poly_hyp_18 hw⟩).trans hw0
  have core_arithmetic_eq_lem_7230 : ∀ y ∈ (U : Set (ι → ℂ)), y ∈ S := by
    by_contra! H
    obtain ⟨y, hyU, hyS⟩ := H
    obtain ⟨z, -, h_step_hyp_3496, h_eq_hyp_6356⟩ := hU S T hSo h_coeff_sum_eq_hyp
      (fun w hw => by
        by_cases h_step_hyp_60128 : w ∈ S
        exacts [Or.inl h_step_hyp_60128, Or.inr ⟨hw, h_step_hyp_60128⟩])
      ⟨x, x.2, hxS⟩ ⟨y, hyU, hyU, hyS⟩
    exact h_eq_hyp_6356.2 h_step_hyp_3496
  apply Subtype.ext
  funext y
  change b.1 y = 0
  rw [← MatrixLinearNs2920.matrix_linear_eq_lem_10724]
  exact (core_arithmetic_eq_lem_7230 y y.2).self_of_nhds

theorem MatrixLinearNs2920.matrix_linear_prop_lem_2394 {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : TopologicalSpace.Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ))) {f : ι → MatrixLinearNs2920 U}
    (hf : MatrixLinearNs2920.matrixDetDerivDef f ≠ 0) : AlgebraicIndependent ℂ f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra! H
  obtain ⟨P₀, h_step_hyp_27268, hP₀⟩ := H
  have hex : ∃ n, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧ P.totalDegree = n :=
    ⟨_, P₀, hP₀, h_step_hyp_27268, rfl⟩
  obtain ⟨P, hP, hPf, h_mem_hyp_3346⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → MvPolynomial.aeval f Q = 0 → Nat.find hex ≤ Q.totalDegree :=
    fun Q hQ hQf => Nat.find_min' hex ⟨Q, hQ, hQf, rfl⟩
  have IsPolyCoeffNatDegLePred6 : P.totalDegree ≠ 0 := by
    intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hC, hc, map_zero])
    rw [hC, MvPolynomial.aeval_C] at hPf
    have h1 : (1 : MatrixLinearNs2920 U) = 0 := by
      rw [← map_one (algebraMap ℂ (MatrixLinearNs2920 U)), ← inv_mul_cancel₀ hc, map_mul, hPf, mul_zero]
    exact hf (by rw [← mul_one (MatrixLinearNs2920.matrixDetDerivDef f), h1, mul_zero])
  obtain ⟨s, hs⟩ := deriv_exists_of_mvpoly_poly_lem_8 IsPolyCoeffNatDegLePred6
  have core_arithmetic_eq_lem_15176 : MvPolynomial.aeval f (MvPolynomial.pderiv s P) ≠ 0 := fun h0 => by
    have h1 := artin_galois_exists_of_submodule_matrix_lem _ hs h0
    have h2 := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 hs
    omega
  let J : Matrix ι ι (MatrixLinearNs2920 U) := Matrix.of fun s t : ι => MatrixLinearNs2920.matrixLinearDef_750 U (Pi.single t 1) (f s)
  have det_exists_lem_30 : J.transpose.mulVec (fun s => MvPolynomial.aeval f (MvPolynomial.pderiv s P)) = 0 := by
    funext t
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
    rw [← deriv_eq_of_mvpoly_poly_lem_214, hPf, map_zero]
  have diff_det_eq_of_matrix_lem_6 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors det_exists_lem_30 (i := s)
    (mem_nonZeroDivisors_iff_right.2 fun a ha => polynomial_rings_eq_zero_of_witt_coeff_lem hU (by rw [mul_comm]; exact ha) core_arithmetic_eq_lem_15176)
  rw [Matrix.det_transpose] at diff_det_eq_of_matrix_lem_6
  exact hf diff_det_eq_of_matrix_lem_6

end Arithmetic2.PolynomialRingsNs260
