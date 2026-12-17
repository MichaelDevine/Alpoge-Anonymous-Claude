module
public import Proofs.NumberField.NumberFieldPolyMatrixEq12
public import Proofs.NumberField.NumberFieldValuationPolyIff
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation5
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq16
public import Proofs.NumberField.NumberFieldMatrixDetLe16
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq10
public import Proofs.Weierstrass.WeierstrassGaloisNumberField15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma aux_lem_9719 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : aux_sym_9908 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    have aux_sym_8919 := congrArg Complex.re h0
    simp at aux_sym_6739 aux_sym_8919
    have hc : g 1 0 = 0 := by
      rcases aux_sym_6739 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using aux_sym_8919
    have aux_sym_6395 := g.2
    rw [Matrix.det_fin_two] at aux_sym_6395
    simp [hc, hd] at aux_sym_6395
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma aux_lem_3749 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : aux_sym_9908 X τ σ)
    (hY : aux_sym_9908 Y σ ρ) : aux_sym_9908 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma of_matrix_lem_51 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : aux_sym_9908 A τ τ) : aux_sym_9908 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  aux_lem_3749 (aux_lem_3749 (aux_lem_9719 g⁻¹ (inv_smul_smul g τ)) h) (aux_lem_9719 g rfl)

variable {F : Type} [Field F] [NumberField F]

private lemma aux_lt_lem_70 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : aux_sym_7900 v x = 1) : v.valuation F x < 1 := by
  unfold aux_sym_7900 at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma aux_eq_lem_3400 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : aux_sym_7900 v x = 0) : v.valuation F x = 1 := by
  unfold aux_sym_7900 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma alg_hom_eq_zero_of_number_field_comap_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : aux_sym_7900 q x = 0) :
    aux_sym_7900 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold aux_sym_7900
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, aux_eq_lem_3400 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma aux_eq_lem_4226 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma aux_lem_6237 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, aux_sym_7900 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have aux_sym_6589 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [aux_sym_7900, aux_sym_6589], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, aux_sym_6589]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma matrix_det_ne_zero_of_weierstrass_lem_3 (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (h_step_54900 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    (aux_sym_7610 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → aux_sym_9908 A τ₀ τ₀ →
      (∃ x : M, ιM x = aux_sym_10519 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : aux_sym_7900 q ϖ = 1) (h_step_615 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : aux_sym_4971 W ≠ 0 ∧ aux_sym_4971 W ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 W) = 0 ∧ aux_sym_7900 q (aux_sym_4971 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (h_step_35598 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_3737 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_step_35598.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ aux_sym_9908 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_step_35598 ∧ ιM j₀ = aux_sym_10519 τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (aux_sym_4971 W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀ ∧
        w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, h_step_45515, aux_sym_1391, aux_sym_446⟩ := matrix_det_le_of_number_field_lem hT ι l hl h_step_20083 ιM h_step_54900
    (fun τ₀ A h₁ h₂ => (aux_sym_7610 τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (aux_sym_4971 W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have h_step_18966 : w'.valuation M (algebraMap L M (algebraMap K L (aux_sym_4971 W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (aux_sym_4971 W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans aux_sym_446).trans_lt h_step_615)
  have h_step_33973 : q.valuation K (aux_sym_4971 W) ≤ 1 := (aux_eq_lem_3400 hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := alg_hom_zmod_ne_zero_of_weierstrass_lem hT ι p W e he τ hτ hΔ l hl h_step_20083 aux_sym_2101 ιM h_step_54900 hζ
    (fun τ₀ A h₁ h₂ => (aux_sym_7610 τ₀ A h₁ h₂).2) q hq w hw w' hw' h_step_33973 τ₀ A hA h_step_45515 j₀ aux_sym_1391 h_step_18966
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = aux_sym_10519 (g • τ₀) := aux_sym_1391.trans ((hT.aux_sym_1287.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', h_step_8968, h_step_8301, h_step_26698⟩ := matrix_det_eq_of_weierstrass_lem_2 hT ι p hp W e he τ hτ hΔ l hl
    h_step_20083 aux_sym_2101 ιM h_step_54900 q hq w hw w' hw' hj σ hσ h_step_35598 h_step_3737 (g • τ₀) _ hA₁ (of_matrix_lem_51 g h_step_45515) j₀ hj₁ h_step_18966 hg
  exact ⟨g • τ₀, A', j₀, h_step_8968, h_step_8301, h_step_26698, hj₁, aux_sym_446, hg⟩

private lemma zmod_ne_of_matrix_det_lem_2 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have aux_sym_3145 : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have h_step_42554 : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have h_step_44196 : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have h_step_11541 : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 aux_sym_3145
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h_step_42554
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [h_step_44196, h_step_11541, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := h_step_45515
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have aux_sym_8919 : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have aux_sym_6739 : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have aux_sym_5150 : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 aux_sym_6739).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * aux_sym_8919 + ((a : ℝ) - d - 2 * c * τ₀.re) * aux_sym_5150
  have h_step_19628 : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have h_step_24874 : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have h_step_41247 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have h_step_55512 : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast aux_sym_2101
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have aux_sym_6142 : u ^ 2 + 4 * b' * c' = 0 := by
    rw [h_step_41247] at h_step_19628 h_step_24874
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [h_step_41247, aux_sym_6142, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have h_step_55332 : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at aux_sym_5150; push_cast at aux_sym_5150; linarith
    exact_mod_cast this
  have aux_sym_989 : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, h_step_55332] at aux_sym_8919; push_cast at aux_sym_8919; linarith
    exact_mod_cast this
  rw [hc0, aux_sym_989, h_step_55332] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem zmod_ne_of_weierstrass_galois_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) (h_step_27671 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : aux_sym_4971 W ≠ 0 ∧ aux_sym_4971 W ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 W) = 0 ∧ aux_sym_7900 q (aux_sym_4971 W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, h_step_34633, h_step_26969, ιM, h_step_54900, hζ, aux_sym_7610⟩ := number_field_matrix_ne_zero_of_prime_lem hT ι p l hl
  obtain ⟨w', hw'⟩ := aux_eq_lem_4226 (M := Mf) w
  obtain ⟨ϖ, hϖ, h_step_615⟩ := aux_lem_6237 q w hw w' hw'
  obtain ⟨τ₀, A', j₀, aux_sym_6395, h_step_6688, aux_sym_5060, -⟩ := matrix_det_ne_zero_of_weierstrass_lem_3 hT ι p hp W hΔ e he τ hτ l hl
    h_step_20083 aux_sym_2101 ιM h_step_54900 hζ aux_sym_7610 q hq w hw w' hw' ϖ hϖ h_step_615 hj σ hσ M hM
  have aux_sym_7039 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have h_step_8052 : 3 * l < p := by exact_mod_cast h_step_27671.trans_le aux_sym_7039
  have h_step_17588 : 4 * l < p ^ 2 := by nlinarith
  exact zmod_ne_of_matrix_det_lem_2 hl h_step_17588 aux_sym_6395 h_step_6688 s (aux_sym_5060.trans hs)

open Classical in
theorem alg_hom_of_weierstrass_galois_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, weierstrassComplexDef_10 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_step_8417 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p)
    (h_step_27671 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (aux_sym_4971 (W i) = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 (W i) = 1728 ∧ l % 4 = 1) ∨
      (aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧ aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_step_19888 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    auxDef_1744 p A N ρ (algebraMap K L (aux_sym_4971 (W 0))) (algebraMap K L (aux_sym_4971 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728
  · exact alg_hom_of_weierstrass_galois_lem_2 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_step_8417 l hl
      h_step_20083 aux_sym_2101 h_step_27671 q hq hj w hw hs σ hσ M hM h_step_19888
  have hgen : ∀ i, aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧
      aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0 := by
    intro i
    have hi : aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, h_step_34633, h_step_26969, ιM, h_step_54900, hζ, aux_sym_7610⟩ := number_field_matrix_ne_zero_of_prime_lem hT ι p l hl
  obtain ⟨w', hw'⟩ := aux_eq_lem_4226 (M := Mf) w
  obtain ⟨ϖ, hϖ, h_step_615⟩ := aux_lem_6237 q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have h_step_9445 : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      aux_sym_7900 w ρ := by
    rcases h_step_19888 with h | ⟨hW, h_step_1097, hx, a, c, J, h_step_10191, h_step_55578, h_step_35628, h_step_21458⟩
    · have h_step_6957 := fun i => matrix_det_ne_zero_of_weierstrass_lem_3 hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl h_step_20083 aux_sym_2101 ιM h_step_54900 hζ aux_sym_7610 q hq w hw w' hw' ϖ hϖ h_step_615 (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ aux_sym_6395 h_step_6688 aux_sym_5060 aux_sym_1391 aux_sym_446 hmt using h_step_6957
      obtain ⟨X₀, h_step_36059, h_step_34893⟩ := matrix_le_of_det_trace_lem hT p l hl h_step_27671 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (aux_sym_6395 0) (aux_sym_6395 1) (h_step_6688 0) (h_step_6688 1) ψ (hψ ▸ ht) (Or.inl (by rw [aux_sym_5060 0, aux_sym_5060 1]; exact h))
      exact le_of_weierstrass_galois_lem hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_step_8417 l hl h_step_20083 aux_sym_2101 ιM h_step_54900 hζ aux_sym_7610
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' aux_sym_6395 h_step_6688 j₀ aux_sym_1391 aux_sym_446 hmt X₀ h_step_36059 _
        (fun k aux_sym_6640 hk => h_step_34893 k aux_sym_6640 (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, aux_sym_6395, h_step_6688, aux_sym_5060, aux_sym_1391, aux_sym_446, hmt⟩ := matrix_det_ne_zero_of_weierstrass_lem_3 hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl h_step_20083 aux_sym_2101 ιM h_step_54900 hζ aux_sym_7610 q hq w hw w' hw' ϖ hϖ h_step_615 (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, h_step_36059, h_step_34893⟩ := matrix_le_of_det_trace_lem hT p l hl h_step_27671 τ₀ τ₀ A' A' aux_sym_6395 aux_sym_6395 h_step_6688 h_step_6688 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, h_step_10191, h_step_55578, h_step_35628, by rw [aux_sym_5060]; exact h_step_21458⟩)
      have hwv : ∀ (k : Fin 3) v, weierstrassAlgHomDef_6 k p (W 1) (e 1 v) = weierstrassAlgHomDef_6 k p (W 0) (e 0 v) := by
        intro k v
        simp only [weierstrassAlgHomDef_6, ← hx v, hW]
      refine le_of_weierstrass_galois_lem hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_step_8417 l hl h_step_20083 aux_sym_2101 ιM h_step_54900 hζ aux_sym_7610
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => aux_sym_6395) (fun _ => h_step_6688)
        (fun _ => j₀) (fun _ => aux_sym_1391) ?_ ?_ X₀ h_step_36059 _ (fun k aux_sym_6640 hk => h_step_34893 k aux_sym_6640 (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨aux_sym_446, ?_⟩
        simpa only [hW] using aux_sym_446
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v aux_sym_6589 => ?_⟩
        rw [hwv]
        exact hmt k v aux_sym_6589
  unfold auxDef_1744 auxDef_9287
  rw [alg_hom_eq_zero_of_number_field_comap_lem q w hw (hgen 0).2.2.1, alg_hom_eq_zero_of_number_field_comap_lem q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert h_step_9445 using 1
  ring

end AuxNs3019
