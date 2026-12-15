import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428CoeffMvpolyPoly
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem sum_eq_lem_434 {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, AbelianHeightsNs380 (F k)) :
    AbelianHeightsNs380 fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem MatrixLinearNs2462.lift {g r : ℕ} {m : Type} [Fintype m] {U : MatrixLinearNs1134 (g + r) m} (hU : MatrixLinearNs2462 U) {β : ℂ → complexAnalyticDef_90 (g + r)}
    (hβ : IsAnalyticExpNormExistsPred2 U β) : ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ∀ i j, |(matrixLinearDef_1370 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.submodule_mem_lem_284
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def artin_galois_mem_of_matrix_lem_12 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem matrix_linear_eq_lem_714 : IsMatrixLinearEqPred136 := by
  intro _ c1 val_fld_4870 polynomial_rings_eq_lem_4406 t1 h_step_hyp_4976 root h_step_hyp_61652 fix exp_norm_le_lem_88 val_sum_le_lem_4 matrix_linear_prop_of_finrank_matrix_lem top g r m d _ _ _ U v1 C Q D a s artinGaloisDef_1108 A hU hF hS c H hdn h_lin_indep_hyp_32 hom
  obtain ⟨⟨h_step_hyp_48892, h_step_hyp_3686, ha⟩, ⟨hs, hg⟩, h_exists_hyp_20, matrix_linear_le_lem_796⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := h_step_hyp_48892.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (h_exists_hyp_20 w hw).1.2.1
  have h_eq_hyp_7670 : ∀ w ∈ D, (C.IsPrimeAbsMemPred (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => h_eq_hyp_7670 a ha (by rw [← matrix_linear_le_lem_796, det_mul, h0, zero_mul])
  have hG : C.G = C.IsPrimeAbsMemPred := funext fun v => by simp [ComplexAnalyticNs122.G, hF.all.2]
  have h_step_hyp_52054 : IsAnalyticMatrixMatrixEqPred ℂ (fun w => A * artinGaloisDef_1108 w) D := fun i j w hw =>
    matrix_linear_eq_of_matrix_lem_238 (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : IsAnalyticMatrixMatrixEqPred ℂ c D := fun i j w hw => matrix_linear_eq_of_matrix_lem_238 (fun i j => h_step_hyp_52054 i j w hw)
    (matrix_linear_eq_of_matrix_det_lem_72 (fun i j => AnalyticAt.comp (g := fun v => C.IsPrimeAbsMemPred v i j) (C.val_fld_4678 i j _ (C.sub (hW w hw))) (hs w hw))
      (h_eq_hyp_7670 w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (h_exists_hyp_20 w hw).2) (inv_ne_zero (h_eq_hyp_7670 w hw))
  have hc1 : c a = 1 := by
    simp only [c, matrix_linear_le_lem_796]
    exact mul_nonsing_inv _ (h_eq_hyp_7670 a ha).isUnit
  have h_eq_hyp_7448 := polynomial_rings_eq_lem_4406 d _ c D H h_step_hyp_48892 h_step_hyp_3686 hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → TensorLiouvilleUltraNs (g + r) (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) := fun w => (s w, fun e => artinGaloisDef_1108 w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have h_coeff_eq_hyp_48 : ∀ w ∈ D, (w, σ w) ∈ IsMvpolyPolyAbsEventuallyPred U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (h_step_hyp_48892.mem_nhds hw) fun y hy => (h_exists_hyp_20 y hy).1⟩
  obtain ⟨Γ, hΓ, h_step_hyp_60176⟩ := val_fld_4870 _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (h_coeff_eq_hyp_48 _ ha)
  set S0 := connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := h_step_hyp_3686.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_coeff_eq_hyp_48 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_step_hyp_55496 : ∀ p ∈ S0, CoreArithmeticOneNs U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := artin_galois_mem_of_matrix_lem_12 A hA.isUnit with hL
  have hcov := h_step_hyp_4976 _ _ _ Q.h S0 Γ L h_step_hyp_60176
  set S := (fun p : WittSubspaceNs134 (g + r) d (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (h_coeff_eq_hyp_48 _ ha)).image _ (by fun_prop)
  have h_step_hyp_61992 : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h_step_hyp_55496 p hp).2.1
  have h_step_hyp_7254 : ∀ w ∈ D, (w, s w, fun x : PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r) => (A * artinGaloisDef_1108 w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → IsAnalyticExpNormExistsPred2 U (fun u => (β u).2.1) ∧ ∀ x, AbelianHeightsNs380 fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) h_step_hyp_55496
      ⟨fun u hu => (analyticAt_fst.comp (hβ.matrix_linear_eq_lem_6810 u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.matrix_linear_eq_lem_6810 u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.matrix_linear_eq_lem_6810 u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.core_arithmetic_prop_of_prime_lem_8⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := sum_eq_lem_434 (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : MvpolyPolyStruct162 Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.prop_fld_1120 γ (hΓ hγ)).1, fun p hp => hU.mem _ (h_step_hyp_61992 p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := h_step_hyp_61652 g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : WittSubspaceNs134 (g + r) d (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) => sym p.2.1) '' S := ⟨_, h_step_hyp_7254 a ha, rfl⟩
  have h_step_hyp_33510 : ∀ {F : (d → ℂ) → AbelianHeightsNs14 (g + r) ℂ}, IsAnalyticMatrixMatrixEqPred ℂ F D → IsAnalyticMatrixMatrixEqPred ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have h_exists_hyp_124 := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * artinGaloisDef_1108 w) a hcov hconn.isPreconnected hΓ h_step_hyp_61992
    (hs a ha).continuousAt (h_step_hyp_33510 h_step_hyp_52054) (by rw [hG]; exact matrix_linear_le_lem_796)
    (hD.mono fun w hw => ⟨h_step_hyp_7254 w hw, hW w hw, by rw [hG]; exact h_eq_hyp_7448 w hw⟩)
  have hcst := exp_norm_le_lem_88 _ d Q.h S Γ C.IsPrimeAbsMemPred s (fun w => A * artinGaloisDef_1108 w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.val_fld_4678 i j _ (h_step_hyp_61992 p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (h_step_hyp_61992 p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.core_arithmetic_prop_of_prime_lem_8 i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (h_step_hyp_33510 h_step_hyp_52054) matrix_linear_le_lem_796
    (by rw [matrix_linear_le_lem_796]; exact h_eq_hyp_7670 a ha) (hD.mono h_step_hyp_7254) hdn
  have mvpoly_poly_ideal_exists_lem_42 := matrix_linear_prop_of_finrank_matrix_lem g r d 𝔫 c a (h_step_hyp_33510 hc) hc1 (hD.mono fun w hw => by
    have := val_sum_le_lem_4 g r Γ _ 𝔫 _ hcst (hn.matrix_linear_prop_lem_2132 _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.prop_fld_1120 γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.prop_fld_1120 γ (hΓ hγ)).2⟩) _ ⟨_, h_step_hyp_7254 w hw, rfl⟩ (h_eq_hyp_7670 w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, h_step_hyp_7254, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn h_lin_indep_hyp_32 h_exists_hyp_124 mvpoly_poly_ideal_exists_lem_42 _ hT B hB
  exact (show ev _ (OptimalSubvarieties.toC B) ∈ E from h ▸ hE x hx)

end OptimalSubvarieties.MatrixLinearNs1428
