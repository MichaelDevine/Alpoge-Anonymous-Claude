import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.ArtinGalois.ArtinGaloisNs1436IdealNormIdeal
import Proofs.AbelianHeights.ArtinGaloisNs1436AbAbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace AbelianHeightsNs446.G.ArtinGaloisNs1862

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem artin_galois_eq_lem_10508 {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem artin_galois_eq_lem_9390 {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section h_step_hyp_49622

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem ideal_eq_of_prime_spectrum_ideal_norm_lem (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (algebraMap E F x) =
      Core.primeSpectrumPrimeSpectrumDef_4 v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have h_le_hyp_12796 : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      h_le_hyp_12796 ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [artin_galois_eq_lem_10508 h_le_hyp_12796 _ hbf]
    exact artin_galois_eq_lem_9390 (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end h_step_hyp_49622


theorem artin_galois_eq_lem_4542 {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def artinGaloisDef_304 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem artin_galois_eq_lem_2154 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : artinGaloisDef_304 v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [artinGaloisDef_304, hx]

theorem artin_galois_eq_lem_7398 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : artinGaloisDef_304 v x = ⊤ := by
  simp [artinGaloisDef_304, hx]

def artinGaloisDef_482 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (artinGaloisDef_304 v) (artin_galois_eq_lem_7398 v rfl) (by simp [artinGaloisDef_304])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [artin_galois_eq_lem_7398]
      by_cases hy : y = 0
      · subst hy; simp [artin_galois_eq_lem_7398]
      by_cases hxy : x + y = 0
      · rw [artin_galois_eq_lem_7398 v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have h_val_hyp_100 : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [artin_galois_eq_lem_2154 v hx, artin_galois_eq_lem_2154 v hy, artin_galois_eq_lem_2154 v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log h_val_hyp_100 hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log h_val_hyp_100 hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [artin_galois_eq_lem_7398]
      by_cases hy : y = 0
      · subst hy; simp [artin_galois_eq_lem_7398]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [artin_galois_eq_lem_2154 v hx, artin_galois_eq_lem_2154 v hy, artin_galois_eq_lem_2154 v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem artin_galois_eq_lem_7512 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    artinGaloisDef_482 v x = artinGaloisDef_304 v x := rfl

section h_step_hyp_29810

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem ideal_iff_of_prime_spectrum_lem_28 (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.primeSpectrumPrimeSpectrumDef_4 v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem ideal_prop_of_prime_spectrum_lem_4 (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (algebraMap E F x) = Core.primeSpectrumPrimeSpectrumDef_4 v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← ideal_iff_of_prime_spectrum_lem_28 v r, ← ideal_iff_of_prime_spectrum_lem_28 w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem ideal_norm_ideal_eq_of_prime_spectrum_val_lem (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : artinGaloisDef_482 (v.valuation E) x = (k : WithTop ℤ)) :
    Core.primeSpectrumPrimeSpectrumDef_4 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [artin_galois_eq_lem_7512, show artinGaloisDef_304 (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [artin_galois_eq_lem_7512, artin_galois_eq_lem_2154 _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, artin_galois_eq_lem_4542 _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end h_step_hyp_29810

end

end AbelianHeightsNs446.G.ArtinGaloisNs1862

namespace AbelianHeightsNs446.G

open NumberField IsDedekindDomain

theorem artin_galois_eq_lem_9186 : ArtinGaloisNs170 := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver polynomial_rings_lt_lem_158.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := ArtinGaloisNs1862.ideal_eq_of_prime_spectrum_ideal_norm_lem polynomial_rings_lt_lem_158 w
  exact ⟨polynomial_rings_lt_lem_158, _, hc, hx⟩

theorem artin_galois_eq_lem_3446 : AbelianHeightsNs526 := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, h_ideal_hyp_142⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := h_ideal_hyp_142
  obtain ⟨hc, -, hx⟩ := ArtinGaloisNs1862.ideal_eq_of_prime_spectrum_ideal_norm_lem v w
  exact ⟨w, _, hc, hx⟩

theorem artin_galois_eq_lem_5874 : PrimeSpectrumStruct36 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := ArtinGaloisNs1862.ideal_prop_of_prime_spectrum_lem_4 v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨ArtinGaloisNs1862.artinGaloisDef_482 (v.valuation E), ArtinGaloisNs1862.artinGaloisDef_482 (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    ArtinGaloisNs1862.ideal_norm_ideal_eq_of_prime_spectrum_val_lem v, ArtinGaloisNs1862.ideal_norm_ideal_eq_of_prime_spectrum_val_lem w⟩
  rw [ArtinGaloisNs1862.artin_galois_eq_lem_7512, ArtinGaloisNs1862.artin_galois_eq_lem_7512]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, ArtinGaloisNs1862.artin_galois_eq_lem_7398 _ rfl, ArtinGaloisNs1862.artin_galois_eq_lem_7398 _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have h_step_hyp_52698 : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [ArtinGaloisNs1862.artin_galois_eq_lem_2154 _ hx, ArtinGaloisNs1862.artin_galois_eq_lem_2154 _ h_step_hyp_52698]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end AbelianHeightsNs446.G

namespace AbelianHeightsNs446.G

open NumberField IsDedekindDomain

theorem artin_galois_ne_zero_lem_76 : FinrankStruct92 := by
  classical
  intro E F _ _ _ _ φ t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
  have h_ne_zero_hyp_498 : φ t ≠ 0 := (map_ne_zero φ).mpr matrix_linear_exists_lem_1318
  have h_ne_hyp_176 : φ t ≠ 1 := fun h => core_arithmetic_eq_lem_1284 (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, IsCoreArithmeticExistsPred60, hSE, hE⟩ := artin_galois_eq_lem_6640 E t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
  obtain ⟨-, SmoothHypersurfaces, h_mem_hyp_232, hF⟩ := artin_galois_eq_lem_6640 F (φ t) h_ne_zero_hyp_498 h_ne_hyp_176
  have h_finrank_lt_hyp_2 : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have h_eq_hyp_4166 : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ h_finrank_lt_hyp_2, mul_div_cancel₀ _ h_eq_hyp_4166]
  letI : Algebra E F := φ.toAlgebra
  have mvpoly_poly_ideal_exists_lem_42 : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, h_ideal_hyp_142⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_ideal_hyp_142⟩
  choose up mvpoly_poly_ideal_exists_lem_42 using mvpoly_poly_ideal_exists_lem_42
  have inj : Function.Injective up := by
    intro v v' h_eq_hyp_9068
    have h1 := (mvpoly_poly_ideal_exists_lem_42 v).over
    have h2 := (mvpoly_poly_ideal_exists_lem_42 v').over
    rw [h_eq_hyp_9068] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have h_step_hyp_3934 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 u x = 1 := fun u x => ((abelian_heights_eq_lem_2968 _ u).1 x).symm
  calc ∑ v ∈ IsCoreArithmeticExistsPred60, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ IsCoreArithmeticExistsPred60, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := mvpoly_poly_ideal_exists_lem_42 v
        obtain ⟨hc, hNN, -⟩ := ArtinGaloisNs1862.ideal_eq_of_prime_spectrum_ideal_norm_lem v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ IsCoreArithmeticExistsPred60.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ SmoothHypersurfaces, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.mp hw
          haveI := mvpoly_poly_ideal_exists_lem_42 v
          obtain ⟨hc, -, hx⟩ := ArtinGaloisNs1862.ideal_eq_of_prime_spectrum_ideal_norm_lem v (up v)
          have h_step_hyp_23802 := (hSE v).mp core_arithmetic_eq_lem_15176
          refine (h_mem_hyp_232 (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, h_step_hyp_3934, h_step_hyp_3934, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact h_step_hyp_23802
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end AbelianHeightsNs446.G
