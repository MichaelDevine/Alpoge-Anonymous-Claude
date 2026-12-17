module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
public import Proofs.Valuation.ValuationMvpolyPoly10
public import Proofs.Matrix.MatrixDetTraceEq23
public import Proofs.Valuation.ValuationMvpolyPoly9
public import Proofs.MvPolynomial.MvpolyPolyRingHom60
public import Proofs.Valuation.ValuationMvpolyPolyLe11
import Proofs.General.AuxLemmas1051

@[expose] public section

namespace AuxNs3019.AuxNs273


open aux_sym_4157 IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma det_zmod_eq_lem (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma zmod_eq_lem_226 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_96 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_226, mul_inv_cancel]
  simp

private lemma matrix_zmod_eq_lem_22 (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, zmod_eq_lem_96, Matrix.one_mulVec]

private lemma matrix_zmod_ne_zero_lem_4 (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := matrix_zmod_eq_lem_22 g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma zmod_complex_lem_8 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma mem_of_ring_hom_subfield_lem_4 {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ aux_sym_540 p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one zmod_complex_lem_8.pow_eq_one
  have hle : aux_sym_540 p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma matrix_det_eq_of_complex_lem_5 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, det_zmod_eq_lem, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, det_zmod_eq_lem, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.aux_sym_7223 ψ g h τ (h • z) hψ).2]
  have e := (hR.aux_sym_7223 _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, zmod_eq_lem_96, Matrix.one_mul] at e

end Helpers

theorem le_of_weierstrass_galois_lem_4 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : aux_decl_720 L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : algHomComapDef_4 w'' w) (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (aux_sym_4971 W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (aux_sym_9549 : numberFieldValuationRingHomDef κ w'' K hK v')
    (h_step_828 : subfieldZmodComplexDef K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (aux_sym_6778 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (h_step_13602 : P.τ = γ₀ • τ₀) (aux_sym_1391 : aux_sym_10519 τ₀ ∈ K) (hj₁ : aux_sym_10519 τ₁ ∈ K)
    (h0 : aux_sym_10519 τ₁ ≠ 0) (h1728 : aux_sym_10519 τ₁ ≠ 1728)
    (h_step_17685 : ∀ k a, zmodComplexDef_17 k p a τ₀ ∈ K) (h_step_37497 : ∀ k a, zmodComplexDef_17 k p a τ₁ ∈ K)
    (h_step_8903 : ∀ k a, a ≠ 0 → v' (⟨_, h_step_37497 k (S.mulVec a)⟩ - ⟨_, h_step_17685 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (h_step_27818 : v' (⟨_, aux_sym_1391⟩ - (c : K)) ≤ ε)
    (h_step_36533 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_2868 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, h_step_8035, h_step_25124, -, aux_sym_7253, h_step_18403, -⟩ := aux_lem_16417
  obtain ⟨h_step_40867, h_step_23508, -, aux_sym_5952, -, -⟩ := aux_lem_26786
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := mem_of_ring_hom_subfield_lem_4 hζ K hK
  obtain ⟨g, hg⟩ := exists_of_weierstrass_valuation_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 aux_lem_5317 h_step_40867 aux_sym_5952
    aux_lem_1193 aux_lem_33229 hΔ hp' hζ P hwv h_step_33581 hc hjc K hK v' aux_sym_9549 h_step_828
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : numberFieldValuationRingHomDef_4 κ w'' p (auxDef_13531 c) τ₀ (complexDef_102 c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (matrix_zmod_ne_zero_lem_4 γ₀ ha)
    have e₁ : zmodComplexDef_17 (auxDef_13531 c) p a τ₀ =
        zmodComplexDef_17 (auxDef_13531 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [h_step_13602, h_step_8035]
    have e₂ : zmodComplexDef_17 (auxDef_13531 c) p a (g₁ • complexDef_102 c) =
        zmodComplexDef_17 (auxDef_13531 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • complexDef_102 c) := by
      rw [← h_step_8035 (auxDef_13531 c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : zmodComplexDef_17 (auxDef_13531 c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : zmodComplexDef_17 (auxDef_13531 c) p a (g₁ • complexDef_102 c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, h_step_32501, s, hscard, hs⟩ := matrix_zmod_eq_of_det_lem_3 hp' ψ S hS aux_sym_6778
  have hm₁ : numberFieldValuationRingHomDef_4 κ w'' p (auxDef_13531 c) τ₁ (complexDef_102 c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← h_step_32501]; exact matrix_zmod_eq_lem_22 γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : zmodComplexDef_17 (auxDef_13531 c) p (S.mulVec a) ((γ * g₁) • complexDef_102 c) =
        zmodComplexDef_17 (auxDef_13531 c) p a (g₁ • complexDef_102 c) := by
      rw [← h_step_32501, mul_smul, h_step_8035]
    have hk₂ : zmodComplexDef_17 (auxDef_13531 c) p (S.mulVec a) ((γ * g₁) • complexDef_102 c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨h_step_37497 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, h_step_17685 (auxDef_13531 c) a⟩ : K)]
    exact Valuation.map_add_lt _ (h_step_8903 _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, h_step_35534, hu₁⟩ := zmod_complex_le_of_valuation_lem h_step_8035 h_step_25124 h_step_18403
    aux_lem_8941 aux_sym_5952 aux_lem_33229 hp' hζ hwv h_step_33581 hc K hK v' aux_sym_9549 h_step_828 hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, h_step_12123, hu₂⟩ := zmod_complex_le_of_valuation_lem h_step_8035 h_step_25124 h_step_18403
    aux_lem_8941 aux_sym_5952 aux_lem_33229 hp' hζ hwv h_step_33581 hc K hK v' aux_sym_9549 h_step_828 hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, AuxNs1222 ψ X ∧
      aux_sym_9908 X (g₁ • complexDef_102 c) ((γ * g₁) • complexDef_102 c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, h_step_6688⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact h_step_6688 _, hneg⟩
  obtain ⟨Q, ιF, _, F, h_step_30683, hQi, h_step_3913, h_step_37700, ⟨k₀, hk₀⟩, h_step_34492⟩ :=
    mvpoly_poly_le_of_valuation_lem hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := h_step_34492 i
    obtain ⟨ψ', hψ', h_step_33794⟩ := matrix_det_eq_of_complex_lem_5 hR hψ g' h'
    obtain ⟨B, φ, aux_sym_4200, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 aux_sym_4200.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, h_step_33794, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨aux_sym_2075, aux_sym_5102⟩ :=
    poly_ring_hom_eq_of_mvpoly_lem Q h_step_30683 F h_step_37700 τ₀ τ₁ ⟨_, aux_sym_1391⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_step_47210
  obtain ⟨B, φ, aux_sym_4200, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 aux_sym_4200.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have h_step_5511 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have h_step_54944 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H' z := by
    filter_upwards [h_step_2868] with z hz
    rw [hk₀, hz, h_step_47210]
    ring
  have h_step_389 : H' τ₁ ∈ K := by
    simp only [h_step_47210, ofComplex_apply]
    exact mul_mem (mul_mem hHK h_step_35534) h_step_12123
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have h_step_16630 : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have h_step_7618 : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have h_step_9445 := le_of_valuation_mvpoly_lem_3 v' Q h_step_30683 (c : K) ⟨_, aux_sym_1391⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) h_step_16630 ε hε aux_sym_3785 h_step_27818 h_step_36533
    (fun i d => mvpoly_coeff_le_of_valuation_lem_3 v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => eq_zero_of_mvpoly_subfield_lem_2 h_step_23508 aux_sym_5952 hc (Q.coeff i) g₁ (γ * g₁) _ (h_step_3913 i) d hd)
    aux_sym_2075 _ (aux_sym_5102 k₀ H' h_step_5511 h_step_54944 h_step_389)
  have aux_sym_1515 : v' ⟨H' τ₁, h_step_389⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, h_step_389⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, h_step_35534⟩ * ⟨T₂ τ₁, h_step_12123⟩ := by
      ext
      simp [h_step_47210, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← aux_sym_1515]
  refine h_step_9445.trans (NNReal.rpow_le_rpow_of_exponent_ge hε aux_sym_3785 ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast h_step_16630) h_step_7618
  push_cast at h3 ⊢
  linarith

end AuxNs3019.AuxNs273
