module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586
public import Proofs.MatrixLinear.ConvexMeasureNs62ZmodExistsPrime
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart3
public import Proofs.PolynomialRings.ConvexMeasureNs62ZmodPrime18
public import Proofs.ComplexAnalytic.ConvexMeasureNs62MvpolyPolyEq
public import Proofs.ComplexAnalytic.ConvexMeasureNs62ComplexAnalyticEqPart2
public import Proofs.PolynomialRings.ConvexMeasureNs62PolynomialRingsMvpoly

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma matrix_linear_eq_of_matrix_lem_536 {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma matrix_zmod_eq_lem {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma zmod_eq_lem_96 {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_536, ← matrix_linear_eq_of_matrix_lem_536, inv_mul_cancel, mul_inv_cancel, matrix_zmod_eq_lem]
  exact ⟨rfl, rfl⟩

private lemma det_eq_of_matrix_lem_46 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma matrix_eq_lem_2998 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma complex_analytic_eq_lem_926 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [matrix_eq_lem_2998 γ x, matrix_eq_lem_2998 γ y]
  exact dist_smul _ _ _

private lemma complex_analytic_eq_lem_280 {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def mvpolyPolyDef_690 {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma coeff_iff_of_mvpoly_poly_lem_18 {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ mvpolyPolyDef_690 v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma mvpoly_poly_coeff_le_lem_46 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ mvpolyPolyDef_690 v := fun a ha =>
    coeff_iff_of_mvpoly_poly_lem_18.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ mvpolyPolyDef_690 v := fun k =>
    Subring.add_mem _ (coeff_iff_of_mvpoly_poly_lem_18.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      mvpolyPolyDef_690 v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact coeff_iff_of_mvpoly_poly_lem_18.1 hmem e

end Helpers

theorem complex_analytic_prop_of_matrix_det_lem_2 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K)
    (h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (matrix_linear_mem_lem_1702 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (prop_fld_236 : discrMatrixDef τ₀ ∈ K) (hj₁ : discrMatrixDef τ₁ ∈ K) (h0 : discrMatrixDef τ₁ ≠ 0)
    (h1728 : discrMatrixDef τ₁ ≠ 1728) (hu : v' ⟨_, prop_fld_236⟩ = 1) (hu' : v' (⟨_, prop_fld_236⟩ - 1728) = 1)
    (h_step_hyp_19986 : ∀ k a, absZmodDef_24 k p a τ₀ ∈ K) (h_step_hyp_42484 : ∀ k a, absZmodDef_24 k p a τ₁ ∈ K)
    (h_step_hyp_10114 : ∀ a, a ≠ 0 → v' (⟨_, h_step_hyp_42484 0 (S.mulVec a)⟩ - ⟨_, h_step_hyp_19986 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (h_eq_hyp_3334 : v' (⟨_, hj₁⟩ - ⟨_, prop_fld_236⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_hyp_3308 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h_mem_hyp_660 : IsPrimeZmodEqPred4 := core_arithmetic_prop_lem_1950.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := matrix_linear_prop_of_matrix_det_lem_88 hp' ψ S hS matrix_linear_mem_lem_1702
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    zmod_exists_of_prime_lem hp' K v' hcyc h_step_hyp_16442 τ₀ prop_fld_236 hu hu' h_step_hyp_19986 (N * s.card)
  have h_finrank_le_hyp_74 : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, hδ, mul_one, (zmod_eq_lem_96 γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), CoreArithmeticNs3652 p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' h_eq_hyp_6124 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, h_eq_hyp_6124, mul_one, (zmod_eq_lem_96 γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], complex_analytic_eq_lem_926]
    exact hz
  obtain ⟨h_step_hyp_48752, h_step_hyp_18556⟩ := hu₁ τ₀ fun a _ => ⟨h_step_hyp_19986 0 a, h_step_hyp_19986 0 a, by simp⟩
  have h_step_hyp_28838 : ∀ a, absZmodDef_24 0 p a (γ⁻¹ • τ₁) = absZmodDef_24 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← h_mem_hyp_660 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨h_step_hyp_41884, h_step_hyp_39290⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(h_step_hyp_28838 a).symm ▸ h_step_hyp_42484 0 (S.mulVec a), h_step_hyp_19986 0 a, ?_⟩
    have e : (⟨absZmodDef_24 0 p a (γ⁻¹ • τ₁), (h_step_hyp_28838 a).symm ▸ h_step_hyp_42484 0 (S.mulVec a)⟩ : K) =
        ⟨_, h_step_hyp_42484 0 (S.mulVec a)⟩ := Subtype.ext (h_step_hyp_28838 a)
    rw [e]
    exact h_step_hyp_10114 a ha
  have hs' : ∀ X ∈ s, CombinatoricsGraphNs160 ψ X ∧ CoreArithmeticNs3616 X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, h_eq_hyp_5318, hQi, h_le_hyp_1082, h_step_hyp_57580, ⟨k₀, hk₀⟩, h_irred_hyp_62⟩ :=
    polynomial_rings_prop_of_matrix_det_lem_2 hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have h_ne_zero_hyp_442 : discrMatrixDef τ₀ ≠ 0 := fun h => by
    have e : (⟨_, prop_fld_236⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_ne_hyp_246 : discrMatrixDef τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, prop_fld_236⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, prop_fld_236⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    mvpoly_poly_coeff_le_lem_46 v' _ hu.le (Q.coeff i) (hQi i) m
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, prop_fld_236⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact complex_analytic_prop_of_mvpoly_poly_lem_6 (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, prop_fld_236⟩) rfl
      (core_arithmetic_mem_lem_484 γ τ₀).symm ⟨h_ne_zero_hyp_442, h_ne_hyp_246⟩ ⟨by rwa [core_arithmetic_mem_lem_484], by rwa [core_arithmetic_mem_lem_484]⟩ _ (h_le_hyp_1082 i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := h_irred_hyp_62 k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have diff_det_eq_of_matrix_lem_6 : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, det_eq_of_matrix_lem_46, det_eq_of_matrix_lem_46, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.convex_measure_eq_of_cont_lem_46 ψ g 1 τ₀ (h • w) hψ).2, ← (hR.convex_measure_eq_of_cont_lem_46 ψ' 1 h τ₀ w diff_det_eq_of_matrix_lem_6).1, hψ',
        ← mul_assoc, (zmod_eq_lem_96 h).2, one_mul]
    have h_eq_hyp_9734 : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, h_step_hyp_30152⟩ := hle ψ' diff_det_eq_of_matrix_lem_6
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (complex_analytic_eq_lem_280 (f := fun w => T₁ ((γ⁻¹ * h) • w)) (h_finrank_le_hyp_74 _) τ₁)
    rw [h_eq_hyp_9734]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact h_step_hyp_30152.trans le_self_add
  have h_cont_hyp_2 : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (complex_analytic_eq_lem_280 (h_finrank_le_hyp_74 γ⁻¹) τ₁).continuousAt
  have h_step_hyp_8874 : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_lt_hyp_1960
  have h_coeff_lt_hyp : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul h_cont_hyp_2
  have h_eventually_hyp_138 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H' z :=
    h_step_hyp_3308.mono fun z hz => by
      simp only [h_lt_hyp_1960]
      rw [hk₀, hz]
      ring
  have h_mem_hyp_38 : H' τ₁ ∈ K := by
    simp only [h_lt_hyp_1960, h_step_hyp_8874]
    exact mul_mem (mul_mem hHK h_step_hyp_48752) h_step_hyp_41884
  obtain ⟨log_height_le_lem_26, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := complex_analytic_prop_of_mvpoly_poly_lem_24 Q h_eq_hyp_5318 F h_step_hyp_57580 τ₀ τ₁ ⟨_, prop_fld_236⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have h_eq_hyp_1620 := polynomial_rings_prop_of_mvpoly_poly_lem_472 v' Q h_eq_hyp_5318 ⟨_, prop_fld_236⟩ ⟨_, prop_fld_236⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε prop_fld_734 (by rw [sub_self, map_zero]; exact zero_le) h_eq_hyp_3334 hint polynomial_rings_le_of_mvpoly_poly_lem_152
    log_height_le_lem_26 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 k₀ H' h_coeff_lt_hyp h_eventually_hyp_138 h_mem_hyp_38)
  have hyv : (⟨H' τ₁, h_mem_hyp_38⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, h_step_hyp_48752⟩ * ⟨_, h_step_hyp_41884⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [h_lt_hyp_1960, h_step_hyp_8874])
  rw [hyv, map_mul, map_mul, h_step_hyp_18556, h_step_hyp_39290, mul_one, mul_one] at h_eq_hyp_1620
  refine h_eq_hyp_1620.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end Corollaries.ConvexMeasureNs62
