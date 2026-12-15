module
public import Proofs.ArtinGalois.CorollariesArtinGaloisPrime
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart6

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_hyp_43856

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma abelian_heights_eq_of_prime_spectrum_lem_42 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 u (x * y) = valPrimeSpectrumDef_6 u x + valPrimeSpectrumDef_6 u y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma abelian_heights_eq_of_prime_spectrum_lem_16 (x : K) (n : ℕ) : valPrimeSpectrumDef_6 u (x ^ n) = n * valPrimeSpectrumDef_6 u x := by
  simp [valPrimeSpectrumDef_6, WithZero.log_pow]

private lemma val_ne_zero_lem_110 {x : K} (h : u.valuation K x = 1) : valPrimeSpectrumDef_6 u x = 0 := by
  simp [valPrimeSpectrumDef_6, h]

private lemma val_eq_lem_288 {x : K} (hx : x ≠ 0) (h : valPrimeSpectrumDef_6 u x = 0) :
    u.valuation K x = 1 := by
  have core_arithmetic_eq_lem_15176 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [valPrimeSpectrumDef_6] using h
  rw [← WithZero.exp_log core_arithmetic_eq_lem_15176, hl, WithZero.exp_zero]

private lemma val_ne_zero_lem_48 {x : K} (h : 0 < valPrimeSpectrumDef_6 u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at h
  have core_arithmetic_eq_lem_15176 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [valPrimeSpectrumDef_6] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp core_arithmetic_eq_lem_15176, WithZero.exp_zero] at hl

private lemma val_le_lem_128 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma artin_galois_eq_lem_7778 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma val_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (h : valPrimeSpectrumDef_6 u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_hyp_16442 : u.valuation K (6 * p) = 1 :=
    val_eq_lem_288 u (mul_ne_zero (by norm_num) hp0) h
  have h_val_le_hyp_14 : u.valuation K 6 ≤ 1 := by exact_mod_cast val_le_lem_128 u 6
  have h_val_le_hyp_16 : u.valuation K 2 ≤ 1 := by exact_mod_cast val_le_lem_128 u 2
  have h_le_hyp_12092 : u.valuation K 3 ≤ 1 := by exact_mod_cast val_le_lem_128 u 3
  rw [map_mul] at h_step_hyp_16442
  have core_arithmetic_eq_lem_23628 : u.valuation K 6 = 1 := artin_galois_eq_lem_7778 h_val_le_hyp_14 (val_le_lem_128 u p) h_step_hyp_16442
  have h2 : u.valuation K 2 = 1 := by
    refine artin_galois_eq_lem_7778 h_val_le_hyp_16 h_le_hyp_12092 ?_
    rw [← map_mul]
    norm_num [core_arithmetic_eq_lem_23628]
  refine ⟨artin_galois_eq_lem_7778 (val_le_lem_128 u p) h_val_le_hyp_14 (by rw [mul_comm]; exact h_step_hyp_16442), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_23628, h2]
  simp

private lemma core_arithmetic_eq_lem_17072 {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < valPrimeSpectrumDef_6 u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact val_ne_zero_lem_48 u hj),
    h1728]

private lemma val_eq_lem_352 {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < valPrimeSpectrumDef_6 u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact val_ne_zero_lem_48 u hj),
    h1728]

private lemma val_eq_lem_58 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have core_arithmetic_eq_lem_15176 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have h_ne_zero_hyp_608 : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log core_arithmetic_eq_lem_15176, h_ne_zero_hyp_608, WithZero.exp_zero]

private lemma val_eq_lem_224 {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have h_val_hyp_138 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, val_eq_lem_58 u hp hμ, one_pow]
  have h_abs_hyp_36 : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (h_val_hyp_138 i)
  have IsSumExistsPred28 : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ h_abs_hyp_36
  refine le_antisymm ?_ IsSumExistsPred28
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [val_eq_lem_58 u hp hμ, map_one, max_self]

end h_step_hyp_43856


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma abelian_heights_prop_lem_212 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma matrix_zmod_prop_of_prime_lem {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), AbelianHeightsOrderNs P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.prop_fld_1518 _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.inj_eq_lem_460 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.inj_eq_lem_460 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma abelian_heights_eq_lem_3198 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv W ^ 4 * (jInv W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_10
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (core_arithmetic_eq_lem_15176 : (0 < valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v (jInv W)) ∨
      (0 < valPrimeSpectrumDef_6 v (jInv W - 1728) ∧ ¬ (2 : ℤ) ∣ valPrimeSpectrumDef_6 v (jInv W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w σ ∧
      AbelianHeightsOrderNs P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_eq_hyp_1024 := (val_eq_of_prime_lem_12 v h_le_hyp_9886).2
  have h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0 := by
    have := abelian_heights_eq_of_prime_spectrum_lem_44 hwv (6 * p : F)
    rw [h_le_hyp_9886, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨h_eq_hyp_6708, h_step_hyp_21076⟩ := val_eq_of_prime_lem_12 w h_le_hyp_9434
  have hj0 : 0 ≤ valPrimeSpectrumDef_6 v (jInv W) := by
    rcases core_arithmetic_eq_lem_15176 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [val_ne_zero_lem_110 v (val_eq_lem_352 v h_eq_hyp_1024 h)]
  obtain ⟨a, -, ha⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_20 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp
    hζ P hwv h_le_hyp_9886 hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨combinatoricsGraphDef_230, h_lt_hyp_4⟩ : ∃ combinatoricsGraphDef_230 : L, combinatoricsGraphDef_230 = algebraMap F L (jInv W) := ⟨_, rfl⟩
  have he0 : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have h_mem_hyp_2608 : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have deriv_coeff_nat_deg_le_lem_6 : ξ ^ 12 = combinatoricsGraphDef_230 ^ 4 * (combinatoricsGraphDef_230 - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, abelian_heights_eq_lem_3198 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_lt_hyp_4]
    ring
  have h12 : combinatoricsGraphDef_230 ≠ 0 → combinatoricsGraphDef_230 - 1728 ≠ 0 →
      12 * valPrimeSpectrumDef_6 w ξ = 4 * valPrimeSpectrumDef_6 w combinatoricsGraphDef_230 + 6 * valPrimeSpectrumDef_6 w (combinatoricsGraphDef_230 - 1728) := fun h0 h1 => by
    have := abelian_heights_eq_of_prime_spectrum_lem_16 w ξ 12
    rw [deriv_coeff_nat_deg_le_lem_6, abelian_heights_eq_of_prime_spectrum_lem_42 w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) h_mem_hyp_2608,
      abelian_heights_eq_of_prime_spectrum_lem_42 w (pow_ne_zero _ h0) (pow_ne_zero _ h1), abelian_heights_eq_of_prime_spectrum_lem_16, abelian_heights_eq_of_prime_spectrum_lem_16,
      val_ne_zero_lem_110 w hY] at this
    push_cast at this
    linarith
  have h_dvd_hyp_104 : ¬ (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ) ∣ valPrimeSpectrumDef_6 w ξ := by
    rintro ⟨k, hk⟩
    have he : (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases core_arithmetic_eq_lem_15176 with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have h_step_hyp_29518 : valPrimeSpectrumDef_6 w combinatoricsGraphDef_230 = primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v (jInv W) := by
        rw [h_lt_hyp_4]; exact abelian_heights_eq_of_prime_spectrum_lem_44 hwv _
      have h_lt_hyp_1296 : 0 < valPrimeSpectrumDef_6 w combinatoricsGraphDef_230 := by rw [h_step_hyp_29518]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := core_arithmetic_eq_lem_17072 w h_step_hyp_21076 h_lt_hyp_1296
      have h0 : combinatoricsGraphDef_230 ≠ 0 := by
        rintro rfl
        simp [valPrimeSpectrumDef_6] at h_lt_hyp_1296
      have h1 : combinatoricsGraphDef_230 - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [val_ne_zero_lem_110 w hj1, h_step_hyp_29518, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have h_step_hyp_29518 : valPrimeSpectrumDef_6 w (combinatoricsGraphDef_230 - 1728) =
          primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v (jInv W - 1728) := by
        rw [← abelian_heights_eq_of_prime_spectrum_lem_44 hwv, map_sub, map_ofNat, h_lt_hyp_4]
      have h_lt_hyp_1296 : 0 < valPrimeSpectrumDef_6 w (combinatoricsGraphDef_230 - 1728) := by
        rw [h_step_hyp_29518]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := val_eq_lem_352 w h_step_hyp_21076 h_lt_hyp_1296
      have h0 : combinatoricsGraphDef_230 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : combinatoricsGraphDef_230 - 1728 ≠ 0 := by
        intro h
        rw [h] at h_lt_hyp_1296
        simp [valPrimeSpectrumDef_6] at h_lt_hyp_1296
      have := h12 h0 h1
      rw [val_ne_zero_lem_110 w hj1, h_step_hyp_29518, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, matrix_linear_mem_of_ideal_lem_42⟩ := artin_galois_prop_of_prime_spectrum_galois_lem_8 hwv ξ h_dvd_hyp_104
  obtain ⟨M, hM⟩ := matrix_zmod_prop_of_prime_lem P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have h_step_hyp_42392 : w.valuation L ζ = 1 := val_eq_lem_58 w hp0 hζ1
  have h_step_hyp_4922 : σ ζ = ζ := by
    by_contra coeff_ne_zero_of_val_lem
    have prop_fld_972 : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => coeff_ne_zero_of_val_lem (by rwa [mul_inv_eq_one₀ prop_fld_972] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ h_step_hyp_42392.le
    rw [hdiff, map_mul, h_step_hyp_42392, one_mul, val_eq_lem_224 w hp0 hμ hμ1 h_eq_hyp_6708] at hlt
    exact lt_irrefl _ hlt
  have diff_det_eq_of_matrix_lem_6 : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [h_step_hyp_4922] at hc
    have zmodDef_48 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, zmodDef_48, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at diff_det_eq_of_matrix_lem_6
  have h_lt_hyp_1186 : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 diff_det_eq_of_matrix_lem_6 with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply matrix_linear_mem_of_ideal_lem_42
  have h_step_hyp_59742 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← abelian_heights_prop_lem_212 σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, h_step_hyp_59742]
  rcases h_lt_hyp_1186 with h | h
  · rw [h]
  · rw [h, hX]
    simp


end Corollaries
