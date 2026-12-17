module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq13
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section h_step_38747

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma aux_le_lem_8337 {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ aux_sym_7900 u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  have aux_sym_6589 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log aux_sym_6589, WithZero.exp_zero]
    exact h
  unfold aux_sym_7900
  omega

private lemma aux_eq_zero_lem_1230 {x : K} (h : u.valuation K x = 1) :
    aux_sym_7900 u x = 0 := by
  simp [aux_sym_7900, h]

private lemma aux_eq_lem_3400 {x : K} (hx : x ≠ 0) (h : aux_sym_7900 u x = 0) :
    u.valuation K x = 1 := by
  have aux_sym_6589 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [aux_sym_7900] using h
  rw [← WithZero.exp_log aux_sym_6589, hl, WithZero.exp_zero]

private lemma aux_le_lem_8091 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end h_step_38747

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrass_alg_hom_eq_lem_3 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma weierstrass_alg_hom_ne_zero_lem {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma eq_of_weierstrass_lem_41 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = aux_sym_4971 W ^ 4 * (aux_sym_4971 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : aux_sym_4971 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [aux_sym_4971, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, aux_sym_4971]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma alg_hom_eq_lem_271 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine aux_eq_lem_3400 w ((map_ne_zero _).2 hx0) ?_
  rw [alg_hom_eq_lem_345 hwv, aux_eq_zero_lem_1230 v hx, mul_zero]

theorem zmod_eq_of_weierstrass_matrix_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (aux_sym_7253 : zmodDef_293) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569) (aux_sym_5952 : auxDef_3268)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (hj₁ : v.valuation F (aux_sym_4971 W) ≤ 1) (aux_sym_1391 : ¬ v.valuation F (aux_sym_4971 W) < 1)
    (hj₂ : ¬ v.valuation F (aux_sym_4971 W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : AuxNs3302 w σ) (hM : AuxNs2996 P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ aux_sym_7900 v (aux_sym_4971 W) := aux_le_lem_8337 v hj₁
  have h_step_9721 : v.valuation F (aux_sym_4971 W) = 1 := le_antisymm hj₁ (not_lt.1 aux_sym_1391)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast aux_le_lem_8091 v 1728
  have h_step_43817 : v.valuation F (aux_sym_4971 W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨aux_sym_3518, h_step_316⟩ : ∃ aux_sym_3518 : L, aux_sym_3518 = algebraMap F L (aux_sym_4971 W) := ⟨_, rfl⟩
  have h_step_26083 : w.valuation L aux_sym_3518 = 1 := by rw [h_step_316]; exact alg_hom_eq_lem_271 hwv h_step_9721
  have h_step_51511 : w.valuation L (aux_sym_3518 - 1728) = 1 := by
    rw [h_step_316, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact alg_hom_eq_lem_271 hwv h_step_43817
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have h_step_692 : C ^ 12 = aux_sym_3518 ^ 4 * (aux_sym_3518 - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, eq_of_weierstrass_lem_41 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_step_316]
  have h_step_31245 : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, h_step_692, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, h_step_26083, h_step_51511]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := alg_hom_le_of_weierstrass_ring_hom_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp hζ P hwv h_step_35262
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, h_step_31245, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have h_step_52860 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← weierstrass_alg_hom_eq_lem_3 σ, hM a]
  have h_step_18966 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, h_step_52860] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := alg_hom_eq_of_weierstrass_ring_hom_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp hζ P hwv h_step_35262
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, h_step_31245, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have aux_sym_6094 : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have h_step_29088 : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact weierstrass_alg_hom_ne_zero_lem σ
        (fun h' => ha (P.aux_sym_8880 (by rw [h', map_zero]))) h
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    have h1 := hsep _ _ h_step_29088 ha aux_sym_8036.1 aux_sym_8036.2
    have h2 := h_step_18966 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_step_6784 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_step_8352 p {1, -1} M 1 h_step_6784 hμ fun a => by
    rcases aux_sym_6094 a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end AuxNs3019
