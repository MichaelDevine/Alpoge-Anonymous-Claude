module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
public import Proofs.Valuation.ValuationMvpolyPoly10
public import Proofs.Valuation.ValuationMatrixSubringNeZero
public import Proofs.Matrix.MatrixDetTraceEq23
public import Proofs.Valuation.ValuationMvpolyPoly9
public import Proofs.MvPolynomial.MvpolySubfieldComplexEq
public import Proofs.MvPolynomial.MvpolyPolyRingHom60
public import Proofs.Valuation.ValuationMvpolyPolyLe11

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma aux_eq_lem_6163 {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_10 {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma zmod_eq_lem_24 {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← aux_eq_lem_6163, ← aux_eq_lem_6163, inv_mul_cancel, mul_inv_cancel, zmod_eq_lem_10]
  exact ⟨rfl, rfl⟩

private lemma det_eq_lem_14 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma matrix_eq_lem_343 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma dist_eq_lem_140 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [matrix_eq_lem_343 γ x, matrix_eq_lem_343 γ y]
  exact dist_smul _ _ _

private lemma complex_analytic_lem_43 {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def mvpolySubringCoeffDef {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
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

private lemma coeff_iff_of_valuation_mvpoly_lem_2 {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ mvpolySubringCoeffDef v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma mvpoly_coeff_le_of_valuation_lem {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ mvpolySubringCoeffDef v := fun a ha =>
    coeff_iff_of_valuation_mvpoly_lem_2.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ mvpolySubringCoeffDef v := fun k =>
    Subring.add_mem _ (coeff_iff_of_valuation_mvpoly_lem_2.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      mvpolySubringCoeffDef v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact coeff_iff_of_valuation_mvpoly_lem_2.1 hmem e

end Helpers

theorem le_of_valuation_matrix_lem {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K)
    (h_step_14477 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (aux_sym_6778 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (aux_sym_1391 : aux_sym_10519 τ₀ ∈ K) (hj₁ : aux_sym_10519 τ₁ ∈ K) (h0 : aux_sym_10519 τ₁ ≠ 0)
    (h1728 : aux_sym_10519 τ₁ ≠ 1728) (hu : v' ⟨_, aux_sym_1391⟩ = 1) (hu' : v' (⟨_, aux_sym_1391⟩ - 1728) = 1)
    (h_step_17685 : ∀ k a, zmodComplexDef_17 k p a τ₀ ∈ K) (h_step_37497 : ∀ k a, zmodComplexDef_17 k p a τ₁ ∈ K)
    (h_step_8903 : ∀ a, a ≠ 0 → v' (⟨_, h_step_37497 0 (S.mulVec a)⟩ - ⟨_, h_step_17685 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (h_step_18966 : v' (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_2868 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h_step_8035 : matrixZmodDef_19 := aux_lem_16417.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := matrix_zmod_eq_of_det_lem_3 hp' ψ S hS aux_sym_6778
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    zmod_complex_ne_zero_of_valuation_lem hp' K v' hcyc h_step_14477 τ₀ aux_sym_1391 hu hu' h_step_17685 (N * s.card)
  have h_step_23904 : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [aux_eq_lem_6163, aux_eq_lem_6163, hδ, mul_one, (zmod_eq_lem_24 γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), AuxNs6266 p B (fun z => T₂ (δ • z)) φ ∧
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
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' h_step_35303 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [aux_eq_lem_6163, aux_eq_lem_6163, h_step_35303, mul_one, (zmod_eq_lem_24 γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], dist_eq_lem_140]
    exact hz
  obtain ⟨h_step_43150, h_step_16399⟩ := hu₁ τ₀ fun a _ => ⟨h_step_17685 0 a, h_step_17685 0 a, by simp⟩
  have h_step_25479 : ∀ a, zmodComplexDef_17 0 p a (γ⁻¹ • τ₁) = zmodComplexDef_17 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← h_step_8035 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨h_step_36956, h_step_34723⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(h_step_25479 a).symm ▸ h_step_37497 0 (S.mulVec a), h_step_17685 0 a, ?_⟩
    have e : (⟨zmodComplexDef_17 0 p a (γ⁻¹ • τ₁), (h_step_25479 a).symm ▸ h_step_37497 0 (S.mulVec a)⟩ : K) =
        ⟨_, h_step_37497 0 (S.mulVec a)⟩ := Subtype.ext (h_step_25479 a)
    rw [e]
    exact h_step_8903 a ha
  have hs' : ∀ X ∈ s, AuxNs1222 ψ X ∧ aux_sym_9908 X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, h_step_30683, hQi, h_step_3913, h_step_50956, ⟨k₀, hk₀⟩, h_step_34492⟩ :=
    mvpoly_poly_le_of_valuation_lem hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have h_step_13120 : aux_sym_10519 τ₀ ≠ 0 := fun h => by
    have e : (⟨_, aux_sym_1391⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_step_29899 : aux_sym_10519 τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, aux_sym_1391⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, aux_sym_1391⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    mvpoly_coeff_le_of_valuation_lem v' _ hu.le (Q.coeff i) (hQi i) m
  have aux_sym_8976 : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, aux_sym_1391⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact le_of_mvpoly_subfield_lem (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, aux_sym_1391⟩) rfl
      (aux_eq_lem_5892 γ τ₀).symm ⟨h_step_13120, h_step_29899⟩ ⟨by rwa [aux_eq_lem_5892], by rwa [aux_eq_lem_5892]⟩ _ (h_step_3913 i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := h_step_34492 k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have aux_sym_6395 : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, det_eq_lem_14, det_eq_lem_14, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.aux_sym_7223 ψ g 1 τ₀ (h • w) hψ).2, ← (hR.aux_sym_7223 ψ' 1 h τ₀ w aux_sym_6395).1, hψ',
        ← mul_assoc, (zmod_eq_lem_24 h).2, one_mul]
    have h_step_55675 : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, h_step_26621⟩ := hle ψ' aux_sym_6395
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (complex_analytic_lem_43 (f := fun w => T₁ ((γ⁻¹ * h) • w)) (h_step_23904 _) τ₁)
    rw [h_step_55675]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact h_step_26621.trans le_self_add
  have h_step_1450 : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (complex_analytic_lem_43 (h_step_23904 γ⁻¹) τ₁).continuousAt
  have h_step_7805 : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_step_47210
  have h_step_5511 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul h_step_1450
  have h_step_31927 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H' z :=
    h_step_2868.mono fun z hz => by
      simp only [h_step_47210]
      rw [hk₀, hz]
      ring
  have h_step_389 : H' τ₁ ∈ K := by
    simp only [h_step_47210, h_step_7805]
    exact mul_mem (mul_mem hHK h_step_43150) h_step_36956
  obtain ⟨aux_sym_2075, aux_sym_5102⟩ := poly_ring_hom_eq_of_mvpoly_lem Q h_step_30683 F h_step_50956 τ₀ τ₁ ⟨_, aux_sym_1391⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have h_step_9445 := le_of_valuation_mvpoly_lem_3 v' Q h_step_30683 ⟨_, aux_sym_1391⟩ ⟨_, aux_sym_1391⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε aux_sym_3785 (by rw [sub_self, map_zero]; exact zero_le) h_step_18966 hint aux_sym_8976
    aux_sym_2075 _ (aux_sym_5102 k₀ H' h_step_5511 h_step_31927 h_step_389)
  have hyv : (⟨H' τ₁, h_step_389⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, h_step_43150⟩ * ⟨_, h_step_36956⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [h_step_47210, h_step_7805])
  rw [hyv, map_mul, map_mul, h_step_16399, h_step_34723, mul_one, mul_one] at h_step_9445
  refine h_step_9445.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end AuxNs3019.AuxNs273
