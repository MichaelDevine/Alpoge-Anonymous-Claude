import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsMvpoly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_analytic_prop_of_mvpoly_poly_lem_2 (sqrtNormIntegralDef : ArtinGaloisNs94) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (core_arithmetic_iff_lem_756 : IsMatrixLinearIffPred122) (h_step_hyp_42168 : IsMatrixLinearIffPred6) (h_step_hyp_43216 : IsMatrixLinearMemPred62) (h_step_hyp_21946 : IsMatrixLinearIffPred28) (h_step_hyp_18844 : AnalyticStruct) (germ : IsMvpolyPolyAnalyticEventuallyPred)
    (tan : IsHasDerivEventuallyPred4) (least : IsComplexAnalyticLePred2) (fin : IsPolynomialRingsEqPred1350) (matrix_eq_lem_630 : DerivStruct22) (h_step_hyp_15002 : IsMatrixLinearExistsPred512) (h_step_hyp_824 : MvpolyPolyContStruct2) (polynomial_rings_eq_lem_5770 : MatrixStruct110) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct) (complex_analytic_eq_lem_526 : HasSumCoeffSumStruct)
    (h_step_hyp_14704 : IsFinrankLinIndepSubmoduleExistsPred) (mvpoly_poly_deriv_eq_lem_82 : IsMvpolyPolyIdealNeZeroPred8) {g r M L : ℕ} {c₀ : tensorLiouvilleDef_74 g r M} (X : ComplexAnalyticNs30 g r M L c₀) (hΛ : ∀ γ ∈ artin_galois_eq_lem_4852 g r M, MatrixLinearNs1276 γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (h_mem_hyp_2602 : ∀ P ∈ 𝒢, Over K P) (h_ideal_hyp_52 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ IsCoeffMvpolyPolyEqPred K R ∧ ∀ v ∈ X.U.Ω, zmodDef_250 R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : EuclideanPlaneR2 (g + r) → ℂ)
    {v : complexAnalyticDef_90 (g + r)} (core_arithmetic_eq_lem_15176 : v ∈ X.U.Ω) {y : AbelianHeightsNs14 (g + r) ℂ} (hy : y.det ≠ 0)
    (h_eq_hyp_4292 : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (h_step_hyp_13630 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, OptimalSubvarieties.ArtinGaloisNs1668 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ submodule_abs_mem_lem_20 𝔫 (sym v), derivDef_6 (F.linear_recurrence_le_lem (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      OptimalSubvarieties.finrankDef_12 𝔫 (sym v) + z ≤ IsAbsExistsPred332 K σ + artinGaloisDef_56 K (co M (sym v)) ∧
      (∃ T₀ ∈ OptimalSubvarieties.submoduleAbsDef 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T₁ → F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) K (sym v) ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔮 T₁) →
        ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ h_step_hyp_35684, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔫 h_step_hyp_35684 ∧ h_step_hyp_35684 ≤ 𝔮 ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have h_analytic_hyp_26 : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.matrix_linear_eq_lem_6810 u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, h_step_hyp_42378, h_step_hyp_3202⟩ := h_step_hyp_15002 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r) => y q.1 q.2
  obtain ⟨Q, AbelianHeightsNs490, s, artinGaloisDef_1108, hS, hsa, hga, hQ, h_abs_le_hyp_118, h_step_hyp_23160, h_step_hyp_24300, h_step_hyp_13654, hδ⟩ := mvpoly_poly_deriv_eq_lem_82 _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v core_arithmetic_eq_lem_15176 X.mu.sep X.full h𝒢 h_mem_hyp_2602 (h_ideal_hyp_52 ▸ X.complex_analytic_exists_of_deriv_inj_lem) hai
    (fun p => h_step_hyp_42378 _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => h_step_hyp_42378 _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine artin_galois_le_lem_2018 (sup_le_sup_left (Subfield.closure_mono ?_) K) (h_step_hyp_824 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => h_analytic_hyp_26 v core_arithmetic_eq_lem_15176 _) (X.C.artin_galois_eq_lem_7100 v (hW v core_arithmetic_eq_lem_15176))
        (h_analytic_hyp_26 v core_arithmetic_eq_lem_15176 j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds core_arithmetic_eq_lem_15176) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v core_arithmetic_eq_lem_15176).2]; rfl⟩)) (fun i j => h_step_hyp_3202 (i, j)) hy h_eq_hyp_4292
  obtain ⟨⟨h_step_hyp_48892, h_step_hyp_3686, ha⟩, ⟨hs, hg⟩, h_exists_hyp_20, matrix_linear_le_lem_796⟩ := id hS
  have h_step_hyp_61992 : ∀ w ∈ AbelianHeightsNs490, s w ∈ X.U.Ω := fun w hw => (h_exists_hyp_20 w hw).1.2.1
  have h_eq_hyp_7670 : ∀ u ∈ X.U.Ω, (X.C.IsPrimeAbsMemPred u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → AbelianHeightsNs14 (g + r) ℂ := fun w => artinGaloisDef_1108 w * (X.C.IsPrimeAbsMemPred (s w))⁻¹ with h_step_hyp_26430
  have hc0 : IsAnalyticMatrixMatrixEqPred ℂ c0 AbelianHeightsNs490 := fun i j w hw => matrix_linear_eq_of_matrix_lem_238 (fun i j => hg i j w hw)
    (matrix_linear_eq_of_matrix_det_lem_72 (fun i j => AnalyticAt.comp (g := fun u => X.C.IsPrimeAbsMemPred u i j) (X.C.val_fld_4678 i j _ (h_step_hyp_61992 w hw)) (hs w hw))
      (h_eq_hyp_7670 _ (h_step_hyp_61992 w hw))) i j
  have hcd : ∀ w ∈ AbelianHeightsNs490, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (h_exists_hyp_20 w hw).2 (inv_ne_zero (h_eq_hyp_7670 _ (h_step_hyp_61992 w hw)))
  have hD0 : ∀ j, convexMeasureDef_96 ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (h_step_hyp_13630 j)
  obtain ⟨sk, μ, h_mem_hyp_4110, hμ⟩ := polynomial_rings_eq_lem_5770 _ _ K a (artinGaloisDef_26 c0) hai h_step_hyp_24300
  have hdn := schemes_curves_eq_lem_1218 _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) h_mem_hyp_4110 hμ hD0
  obtain ⟨h_lin_indep_hyp_32, hom⟩ := complex_analytic_eq_lem_526 _ _ c0 AbelianHeightsNs490 a sk μ h_step_hyp_48892 h_step_hyp_3686.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := h_step_hyp_24300 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) h_mem_hyp_4110 (fun i k => (hμ i k).1) hdn
  set A := X.C.IsPrimeAbsMemPred v * y⁻¹ with combinatoricsGraphDef_90
  have h_step_hyp_49166 : A * y = X.C.IsPrimeAbsMemPred v := by rw [← hga, matrix_linear_le_lem_796, hsa]
  have hA : A.det ≠ 0 := fun h0 => h_eq_hyp_7670 v core_arithmetic_eq_lem_15176 (by rw [← h_step_hyp_49166, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := complex_analytic_eq_of_submodule_matrix_lem h_step_hyp_48892 ha hc0 hA hdn h_lin_indep_hyp_32 hom
  have IsTensorLiouvillePropPred10 := fin g r _ _ X.U X.v1 X.C Q AbelianHeightsNs490 a s artinGaloisDef_1108 A X.mu X.full hS
  have hc : (fun w => A * artinGaloisDef_1108 w * (X.C.IsPrimeAbsMemPred (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at IsTensorLiouvillePropPred10
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, h_step_hyp_7254, h_finrank_le_hyp_74⟩ := IsTensorLiouvillePropPred10 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  rw [hsa] at h_finrank_le_hyp_74
  obtain ⟨𝒩, h_mem_hyp_2676, hKN, -, hN⟩ := matrix_eq_lem_630 _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((h_mem_hyp_2676 _).2 (h_abs_le_hyp_118 n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (h_analytic_hyp_26 _ (h_step_hyp_61992 a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (h_step_hyp_14704 _).1 _ _ z (sym v) (fun i => artinGaloisDef_26 (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (h_step_hyp_14704 _).2 _ _ A y _ (h_step_hyp_49166 ▸ h_eq_hyp_7670 v core_arithmetic_eq_lem_15176) h_eq_hyp_4292 (h_step_hyp_49166 ▸ X.C.flag v core_arithmetic_eq_lem_15176) (h_step_hyp_13654 i))
    (fun j => by rw [core_arithmetic_eq_zero_lem_820, matrix_linear_eq_of_matrix_lem_930 A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (h_step_hyp_23160 (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨h_step_hyp_32212, hsub, -⟩ := hn.matrix_linear_prop_lem_2132 _ ⟨_, h_step_hyp_7254 a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ AbelianHeightsNs490, sym (s w) ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 (sym v) := fun w hw => hsub ⟨_, h_step_hyp_7254 w hw, rfl⟩
  have matrix_linear_eq_lem_10524 : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.linear_recurrence_le_lem, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, h_step_hyp_32212, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (h_step_hyp_48892.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := artin_galois_eq_lem_1002 (h_analytic_hyp_26 v core_arithmetic_eq_lem_15176 (X.ι k)).differentiableAt (sym w)
    rw [core_arithmetic_eq_lem_766] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds core_arithmetic_eq_lem_15176)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((matrixLinearDef_920.map_add v (t • w)).trans (congrArg _ (matrixLinearDef_920.map_smul t w))).symm
    simp only [h2, core_arithmetic_eq_lem_766, (X.rat _ h).2]
  · have h1 := h_finrank_le_hyp_74 E matrix_linear_eq_of_mvpoly_poly_lem_12
    have h2 := matrix_linear_le_lem_2348 K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => complex_analytic_mem_lem_144 hKc).exists_mem_open h_step_hyp_48892 ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => linear_recurrence_mem_of_coeff_val_lem hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (h_exists_hyp_20 w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact core_arithmetic_le_lem_10 (hQ _ k) fun i => hwK i trivial) ((h_exists_hyp_20 w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [matrix_linear_eq_lem_10524 _ (h_step_hyp_61992 w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (h_step_hyp_61992 w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := complex_analytic_prop_of_mvpoly_poly_lem_16 sqrtNormIntegralDef complex_analytic_eq_lem_634 core_arithmetic_iff_lem_756 h_step_hyp_42168 h_step_hyp_43216 h_step_hyp_21946 h_step_hyp_18844 germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * artinGaloisDef_1108 w) x.1 x.2)) h_step_hyp_48892 h_step_hyp_3686 ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => matrix_linear_eq_of_matrix_lem_238 (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) h_step_hyp_7254 hq fun w hw =>
      hloc ⟨X.mu.mem _ (h_step_hyp_61992 w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((h_mem_hyp_2676 _).2 (h_abs_le_hyp_118 _)) _)
        have h2 : AnalyticOnNhd ℂ ψ AbelianHeightsNs490 := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (h_analytic_hyp_26 _ (h_step_hyp_61992 w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [matrix_linear_eq_lem_10524 v core_arithmetic_eq_lem_15176, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v core_arithmetic_eq_lem_15176).1), ← hsa] at h0
        rw [matrix_linear_eq_lem_10524 _ (h_step_hyp_61992 w hw), artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_hyp_3686.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end OptimalSubvarieties.MatrixLinearNs1428
