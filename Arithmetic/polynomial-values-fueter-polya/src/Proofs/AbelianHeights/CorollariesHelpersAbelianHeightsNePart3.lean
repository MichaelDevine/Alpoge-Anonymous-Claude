module
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart8
public import Proofs.MatrixLinear.CorollariesIdealIff8
public import Proofs.AbelianHeights.CorollariesMvpolyPoly310Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights212Part2
public import Proofs.MatrixLinear.CorollariesMatrixLinearMatrix
public import Proofs.AbelianHeights.CorollariesIdealEqPrime
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsNePart4

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma abelian_heights_ne_zero_lem_90 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : CoreArithmeticNs3616 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
    simp at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hc : g 1 0 = 0 := by
      rcases core_arithmetic_eq_of_has_deriv_lem with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using core_arithmetic_eq_of_has_deriv_lem_2
    have diff_det_eq_of_matrix_lem_6 := g.2
    rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
    simp [hc, hd] at diff_det_eq_of_matrix_lem_6
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma core_arithmetic_iff_lem_136 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : CoreArithmeticNs3616 X τ σ)
    (hY : CoreArithmeticNs3616 Y σ ρ) : CoreArithmeticNs3616 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma abelian_heights_prop_of_matrix_lem_4 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : CoreArithmeticNs3616 A τ τ) : CoreArithmeticNs3616 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  core_arithmetic_iff_lem_136 (core_arithmetic_iff_lem_136 (abelian_heights_ne_zero_lem_90 g⁻¹ (inv_smul_smul g τ)) h) (abelian_heights_ne_zero_lem_90 g rfl)

variable {F : Type} [Field F] [NumberField F]

private lemma val_lt_of_prime_spectrum_lem_2 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : valPrimeSpectrumDef_6 v x = 1) : v.valuation F x < 1 := by
  unfold valPrimeSpectrumDef_6 at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma val_eq_lem_126 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : valPrimeSpectrumDef_6 v x = 0) : v.valuation F x = 1 := by
  unfold valPrimeSpectrumDef_6 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma abelian_heights_eq_zero_of_prime_spectrum_ideal_lem_2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : valPrimeSpectrumDef_6 q x = 0) :
    valPrimeSpectrumDef_6 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold valPrimeSpectrumDef_6
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, val_eq_lem_126 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma prime_spectrum_ideal_eq_lem {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma val_eq_lem_114 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, valPrimeSpectrumDef_6 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have core_arithmetic_eq_lem_15176 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [valPrimeSpectrumDef_6, core_arithmetic_eq_lem_15176], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, core_arithmetic_eq_lem_15176]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma abelian_heights_prop_of_galois_prime_lem_6 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (abs_eq_lem_1044 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      (∃ x : M, ιM x = discrMatrixDef τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : valPrimeSpectrumDef_6 q ϖ = 1) (h_irred_hyp : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv W) = 0 ∧ valPrimeSpectrumDef_6 q (jInv W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (h_matrix_hyp_50 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_hyp_4242 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix_hyp_50.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ CoreArithmeticNs3616 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix_hyp_50 ∧ ιM j₀ = discrMatrixDef τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (jInv W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀ ∧
        w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, h_mem_hyp_3518, prop_fld_236, polynomial_rings_eq_lem_148⟩ := matrix_linear_prop_of_prime_spectrum_ideal_norm_lem hT ι l hl h_mem_hyp_1610 ιM h_step_hyp_62016
    (fun τ₀ A h₁ h₂ => (abs_eq_lem_1044 τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (jInv W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have h_eq_hyp_3334 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (jInv W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans polynomial_rings_eq_lem_148).trans_lt h_irred_hyp)
  have h_mem_hyp_2638 : q.valuation K (jInv W) ≤ 1 := (val_eq_lem_126 hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := abelian_heights_prop_of_prime_inj_lem_6 hT ι p W e he τ hτ hΔ l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ
    (fun τ₀ A h₁ h₂ => (abs_eq_lem_1044 τ₀ A h₁ h₂).2) q hq w hw w' hw' h_mem_hyp_2638 τ₀ A hA h_mem_hyp_3518 j₀ prop_fld_236 h_eq_hyp_3334
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = discrMatrixDef (g • τ₀) := prop_fld_236.trans ((hT.card_prod_le_lem_2.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', h_step_hyp_10192, h_step_hyp_9450, h_step_hyp_30248⟩ := abelian_heights_prop_of_galois_prime_lem_12 hT ι p hp W e he τ hτ hΔ l hl
    h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 q hq w hw w' hw' hj σ hσ h_matrix_hyp_50 h_step_hyp_4242 (g • τ₀) _ hA₁ (abelian_heights_prop_of_matrix_lem_4 g h_mem_hyp_3518) j₀ hj₁ h_eq_hyp_3334 hg
  exact ⟨g • τ₀, A', j₀, h_step_hyp_10192, h_step_hyp_9450, h_step_hyp_30248, hj₁, polynomial_rings_eq_lem_148, hg⟩

private lemma zmod_ne_of_matrix_det_lem_2 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have matrix_linear_le_lem_662 : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have h_step_hyp_48100 : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have h_step_hyp_49946 : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have h_step_hyp_13094 : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 matrix_linear_le_lem_662
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h_step_hyp_48100
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [h_step_hyp_49946, h_step_hyp_13094, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := h_mem_hyp_3518
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have core_arithmetic_eq_of_has_deriv_lem_2 : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have core_arithmetic_eq_of_has_deriv_lem : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have matrix_det_le_of_cont_lem : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * core_arithmetic_eq_of_has_deriv_lem_2 + ((a : ℝ) - d - 2 * c * τ₀.re) * matrix_det_le_of_cont_lem
  have h_prod_le_hyp_10 : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have h_le_hyp_6928 : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have h_eq_hyp_7178 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have h_lt_hyp_2278 : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast combinatorics_graph_ne_zero_lem_98
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have core_arithmetic_exists_lem_758 : u ^ 2 + 4 * b' * c' = 0 := by
    rw [h_eq_hyp_7178] at h_prod_le_hyp_10 h_le_hyp_6928
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [h_eq_hyp_7178, core_arithmetic_exists_lem_758, mul_zero]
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
  have h_step_hyp_62492 : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at matrix_det_le_of_cont_lem; push_cast at matrix_det_le_of_cont_lem; linarith
    exact_mod_cast this
  have polynomial_rings_eq_lem_496 : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, h_step_hyp_62492] at core_arithmetic_eq_of_has_deriv_lem_2; push_cast at core_arithmetic_eq_of_has_deriv_lem_2; linarith
    exact_mod_cast this
  rw [hc0, polynomial_rings_eq_lem_496, h_step_hyp_62492] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_18 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) (h_log_le_hyp_540 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv W) = 0 ∧ valPrimeSpectrumDef_6 q (jInv W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, h_step_hyp_39188, h_step_hyp_30556, ιM, h_step_hyp_62016, hζ, abs_eq_lem_1044⟩ := matrix_linear_eq_of_matrix_det_lem_38 hT ι p l hl
  obtain ⟨w', hw'⟩ := prime_spectrum_ideal_eq_lem (M := Mf) w
  obtain ⟨ϖ, hϖ, h_irred_hyp⟩ := val_eq_lem_114 q w hw w' hw'
  obtain ⟨τ₀, A', j₀, diff_det_eq_of_matrix_lem_6, h_eq_hyp_1168, mvpoly_poly_coeff_eq_lem_106, -⟩ := abelian_heights_prop_of_galois_prime_lem_6 hT ι p hp W hΔ e he τ hτ l hl
    h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' ϖ hϖ h_irred_hyp hj σ hσ M hM
  have matrix_linear_eq_lem_8968 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have h_eq_hyp_1388 : 3 * l < p := by exact_mod_cast h_log_le_hyp_540.trans_le matrix_linear_eq_lem_8968
  have h_step_hyp_19882 : 4 * l < p ^ 2 := by nlinarith
  exact zmod_ne_of_matrix_det_lem_2 hl h_step_hyp_19882 diff_det_eq_of_matrix_lem_6 h_eq_hyp_1168 s (mvpoly_poly_coeff_eq_lem_106.trans hs)

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_10 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_hyp_2296 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    (h_log_le_hyp_540 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧ valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_step_hyp_22504 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap K L (jInv (W 0))) (algebraMap K L (jInv (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, jInv (W i) = 0 ∨ jInv (W i) = 1728
  · exact abelian_heights_prop_of_galois_prime_lem_20 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_hyp_2296 l hl
      h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_540 q hq hj w hw hs σ hσ M hM h_step_hyp_22504
  have hgen : ∀ i, jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧
      valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0 := by
    intro i
    have hi : jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, h_step_hyp_39188, h_step_hyp_30556, ιM, h_step_hyp_62016, hζ, abs_eq_lem_1044⟩ := matrix_linear_eq_of_matrix_det_lem_38 hT ι p l hl
  obtain ⟨w', hw'⟩ := prime_spectrum_ideal_eq_lem (M := Mf) w
  obtain ⟨ϖ, hϖ, h_irred_hyp⟩ := val_eq_lem_114 q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have h_eq_hyp_1620 : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      valPrimeSpectrumDef_6 w ρ := by
    rcases h_step_hyp_22504 with h | ⟨hW, h_step_hyp_1286, hx, a, c, J, h_mem_hyp_828, h_step_hyp_62786, h_lt_hyp_1466, h_mem_hyp_1720⟩
    · have h_mem_hyp_568 := fun i => abelian_heights_prop_of_galois_prime_lem_6 hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' ϖ hϖ h_irred_hyp (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ diff_det_eq_of_matrix_lem_6 h_eq_hyp_1168 mvpoly_poly_coeff_eq_lem_106 prop_fld_236 polynomial_rings_eq_lem_148 hmt using h_mem_hyp_568
      obtain ⟨X₀, h_step_hyp_40824, h_step_hyp_39496⟩ := matrix_linear_prop_of_matrix_det_lem_32 hT p l hl h_log_le_hyp_540 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (diff_det_eq_of_matrix_lem_6 0) (diff_det_eq_of_matrix_lem_6 1) (h_eq_hyp_1168 0) (h_eq_hyp_1168 1) ψ (hψ ▸ ht) (Or.inl (by rw [mvpoly_poly_coeff_eq_lem_106 0, mvpoly_poly_coeff_eq_lem_106 1]; exact h))
      exact abelian_heights_prop_of_galois_prime_lem hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_hyp_2296 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' diff_det_eq_of_matrix_lem_6 h_eq_hyp_1168 j₀ prop_fld_236 polynomial_rings_eq_lem_148 hmt X₀ h_step_hyp_40824 _
        (fun k schemes_curves_mem_lem_272 hk => h_step_hyp_39496 k schemes_curves_mem_lem_272 (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, diff_det_eq_of_matrix_lem_6, h_eq_hyp_1168, mvpoly_poly_coeff_eq_lem_106, prop_fld_236, polynomial_rings_eq_lem_148, hmt⟩ := abelian_heights_prop_of_galois_prime_lem_6 hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' ϖ hϖ h_irred_hyp (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, h_step_hyp_40824, h_step_hyp_39496⟩ := matrix_linear_prop_of_matrix_det_lem_32 hT p l hl h_log_le_hyp_540 τ₀ τ₀ A' A' diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6 h_eq_hyp_1168 h_eq_hyp_1168 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, h_mem_hyp_828, h_step_hyp_62786, h_lt_hyp_1466, by rw [mvpoly_poly_coeff_eq_lem_106]; exact h_mem_hyp_1720⟩)
      have hwv : ∀ (k : Fin 3) v, abelianHeightsDef_476 k p (W 1) (e 1 v) = abelianHeightsDef_476 k p (W 0) (e 0 v) := by
        intro k v
        simp only [abelianHeightsDef_476, ← hx v, hW]
      refine abelian_heights_prop_of_galois_prime_lem hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_hyp_2296 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 hζ abs_eq_lem_1044
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => diff_det_eq_of_matrix_lem_6) (fun _ => h_eq_hyp_1168)
        (fun _ => j₀) (fun _ => prop_fld_236) ?_ ?_ X₀ h_step_hyp_40824 _ (fun k schemes_curves_mem_lem_272 hk => h_step_hyp_39496 k schemes_curves_mem_lem_272 (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨polynomial_rings_eq_lem_148, ?_⟩
        simpa only [hW] using polynomial_rings_eq_lem_148
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v core_arithmetic_eq_lem_15176 => ?_⟩
        rw [hwv]
        exact hmt k v core_arithmetic_eq_lem_15176
  unfold PrimeSpectrumMatrixDetStruct primeSpectrumPrimeSpectrumDef_8
  rw [abelian_heights_eq_zero_of_prime_spectrum_ideal_lem_2 q w hw (hgen 0).2.2.1, abelian_heights_eq_zero_of_prime_spectrum_ideal_lem_2 q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert h_eq_hyp_1620 using 1
  ring

end Corollaries
