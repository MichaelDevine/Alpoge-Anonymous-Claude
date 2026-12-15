import Proofs.ArtinGalois.WittSubspaceNs940GaloisCardStruct

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
open NumberField IsDedekindDomain

namespace ArtinGaloisNs540

section WittSubspaceNs360
variable {L : Type} [Field L] [NumberField L]

theorem val_le_lem_128 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem ideal_val_iff_lem (w : WittSubspaceNs940.primeSpectrumDef_62 L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem ideal_eq_of_coprime_lem {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q m : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem prime_spectrum_ideal_prop_lem {q : ℕ} (hq : q.Prime) : ∃ w : WittSubspaceNs940.primeSpectrumDef_62 L, WittSubspaceNs940.LiesOver2 w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem val_lt_lem_2 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) : 0 <
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (ideal_val_iff_lem w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  linarith

theorem val_eq_zero_lem_10 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {y : L} (h : w.valuation L y = 1) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y = 0 := by
  simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, h]

theorem val_eq_zero_lem_16 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  linarith

theorem val_le_lem_174 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {y : L} (h : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (val_eq_zero_lem_16 (not_lt.1 h')) (not_le.2 h)

theorem val_ne_zero_lem_108 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} {y : L} (hw : WittSubspaceNs940.LiesOver2 w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    WittSubspaceNs940.wittSubspaceDef_478 w q y :=
  div_nonneg (by exact_mod_cast val_eq_zero_lem_16 h) (by exact_mod_cast (val_lt_lem_2 hw).le)

theorem val_iff_lem_434 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} {y : L} (h :
    WittSubspaceNs940.wittSubspaceDef_478 w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [WittSubspaceNs940.wittSubspaceDef_478, val_eq_zero_lem_10 h1] at h

theorem artin_galois_not_lem_46 {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have polynomial_rings_eq_lem_496 : b ≠ 0 := ne_bot_of_gt hab
  have diff_on_diff_exists_lem_8 : b.log ≤ 0 := by
    rw [← WithZero.exp_log polynomial_rings_eq_lem_496, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log polynomial_rings_eq_lem_496, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log polynomial_rings_eq_lem_496, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def primeSpectrumDef_6 (w : WittSubspaceNs940.primeSpectrumDef_62 L) : WittSubspaceNs940.primeSpectrumDef_62 L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem artin_galois_eq_lem_3426 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (r : 𝓞 L) :
    (primeSpectrumDef_6 g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (primeSpectrumDef_6 g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (primeSpectrumDef_6 g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (primeSpectrumDef_6 g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((primeSpectrumDef_6 g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (artin_galois_not_lem_46 (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (artin_galois_not_lem_46 ((primeSpectrumDef_6 g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem val_eq_lem_442 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) : (primeSpectrumDef_6 g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, artin_galois_eq_lem_3426, artin_galois_eq_lem_3426]

theorem artin_galois_eq_lem_6232 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (primeSpectrumDef_6 g w) y
    = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (g y) := by
  simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, val_eq_lem_442]

theorem artin_galois_eq_lem_8538 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ) (y : L) : WittSubspaceNs940.wittSubspaceDef_478
    (primeSpectrumDef_6 g w) q y = WittSubspaceNs940.wittSubspaceDef_478 w q (g y) := by
  simp [WittSubspaceNs940.wittSubspaceDef_478, artin_galois_eq_lem_6232]

theorem val_iff_lem_140 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) :
    WittSubspaceNs940.LiesOver2 (primeSpectrumDef_6 g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← ideal_val_iff_lem, val_eq_lem_442, map_natCast]
  exact (ideal_val_iff_lem w q).2 hw.2

section Below
variable {F : Type} [Field F] [NumberField F]

theorem val_iff_lem_112 (τ : F →ₐ[ℚ] L) {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2
    w q) :
    ∃ P : WittSubspaceNs940.primeSpectrumDef_62 F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have coeff_ne_zero_of_val_lem : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : WittSubspaceNs940.primeSpectrumDef_62 F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, coeff_ne_zero_of_val_lem⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem val_iff_lem_6 {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem val_iff_lem_70 {P : WittSubspaceNs940.primeSpectrumDef_62 F} {w : WittSubspaceNs940.primeSpectrumDef_62 L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [val_iff_lem_6 _ hy, val_iff_lem_6 _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem galois_finrank_card_le_lem_6 [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def artinGaloisDef_382 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem artin_galois_eq_lem_10224 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (artinGaloisDef_382 σ γ i) y := by
  simp [artinGaloisDef_382]

end Below

theorem val_eq_lem_138 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem artin_galois_eq_of_coprime_lem_10 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    WittSubspaceNs940.LiesOver2 w q) (hγ : WittSubspaceNs940.IsSchemesCurvesExistsPred16 w γ)
    (hN : Nat.Coprime q N) (val_fld_4070 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have prop_fld_972 : ζ ≠ 0 := by
    rintro rfl
    simp [val_fld_4070] at hζ
  by_contra coeff_ne_zero_of_val_lem
  set δ := γ ζ / ζ with hδ
  have h_step_hyp_44218 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => coeff_ne_zero_of_val_lem ((div_eq_one_iff_eq prop_fld_972).1 h)
  have h_val_hyp_200 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, val_eq_lem_138 val_fld_4070 hζ, div_one]
    exact hγ ζ (val_eq_lem_138 val_fld_4070 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h_step_hyp_44218]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h_val_hyp_200
    rw [val_eq_lem_138 val_fld_4070 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h_step_hyp_44218, one_pow])]
  exact ideal_eq_of_coprime_lem hw hN ((ideal_val_iff_lem w N).1 hlt)

def IsExpLtPred2 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ) : NNReal := ⟨Real.exp (1 / WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w
    (q : L)), (Real.exp_pos _).le⟩

theorem log_exp_ne_zero_lem_2 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) : 1 <
    IsExpLtPred2 w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast val_lt_lem_2 hw)))

theorem log_eq_lem_4 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (log_exp_ne_zero_lem_2 hw) y) = WittSubspaceNs940.wittSubspaceDef_478 w q y := by
  have core_arithmetic_eq_lem_15176 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (log_exp_ne_zero_lem_2 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow]
  have h1 : (WithZero.unzero core_arithmetic_eq_lem_15176).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero core_arithmetic_eq_lem_15176]
    rfl
  rw [h1, Real.log_zpow, show ((IsExpLtPred2 w q : NNReal) : ℝ) = Real.exp (1 / WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  push_cast
  ring

theorem artin_galois_le_lem_3352 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) (z : L) :
    max (WittSubspaceNs940.wittSubspaceDef_478 w q z) 0 + WittSubspaceNs940.wittSubspaceDef_478 w q (1 - z) ≤
        WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) z := by
  unfold WittSubspaceNs940.linearRecurrenceDef_36
  rcases le_or_gt 0 (WittSubspaceNs940.wittSubspaceDef_478 w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -WittSubspaceNs940.wittSubspaceDef_478 w q z ≤ 0)]
    linarith [le_max_left (WittSubspaceNs940.wittSubspaceDef_478 w q (1 - z)) 0]
  have h_step_hyp_30152 : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (val_lt_lem_2 hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact val_le_lem_174 h_step_hyp_30152)
  have h2 : WittSubspaceNs940.wittSubspaceDef_478 w q (1 - z) = WittSubspaceNs940.wittSubspaceDef_478 w q z :=
      by simp [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -WittSubspaceNs940.wittSubspaceDef_478 w q z)]
  linarith

theorem log_norm_le_lem_12 (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖φ y‖) z := by
  unfold WittSubspaceNs940.linearRecurrenceDef_36
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def IsPrimeValAbsExistsPred2 (y : L) : Set Nat.Primes := {q | ∃ w : WittSubspaceNs940.primeSpectrumDef_62 L, WittSubspaceNs940.LiesOver2 w q
    ∧ w.valuation L y ≠ 1}

theorem prime_spectrum_prime_abs_mem_lem {y : L} (hy : y ≠ 0) : (IsPrimeValAbsExistsPred2 y).Finite := by
  have hsub : IsPrimeValAbsExistsPred2 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | WittSubspaceNs940.LiesOver2 w q} := by
    rintro q ⟨w, hw, core_arithmetic_eq_lem_15176⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra coeff_ne_zero_of_val_lem
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
  exact ideal_eq_of_coprime_lem hq hc hq'.2

theorem artin_galois_eq_zero_of_prime_lem_6 {y : L} {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : Nat.Primes} (hw :
    WittSubspaceNs940.LiesOver2 w q)
    (hq : q ∉ IsPrimeValAbsExistsPred2 y) :
    WittSubspaceNs940.wittSubspaceDef_478 w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, val_iff_lem_434 h⟩

def IsValLePred14 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem artin_galois_le_lem_1036 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) (e : ℕ) : 0 ≤ IsValLePred14 w y e := by
  unfold IsValLePred14
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem artin_galois_le_lem_564 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : WittSubspaceNs940.primeSpectrumDef_62 L) (H : Fin s
    → WittSubspaceNs940.LinearRecurrenceSymbolsNs d) :
    WittSubspaceNs940.IsValEqPred ζ x w H ≤ 1 := by
  unfold WittSubspaceNs940.IsValEqPred
  split_ifs <;> norm_num

omit [NumberField L] in
theorem artin_galois_ne_zero_lem_578 {d s : ℕ} {ζ : L} {x : Fin d → L} {matrixLinearDef_1292 : Fin d → Fin s → L}
    {H : Fin s → WittSubspaceNs940.LinearRecurrenceSymbolsNs d}
    (matrix_eq_zero_lem_168 : WittSubspaceNs940.matrixDetDerivDef ζ x matrixLinearDef_1292 H ≠ 0) (a : Fin s) : (H a).ArtinGaloisStruct12 ζ x ≠ 0 := by
  intro h
  apply matrix_eq_zero_lem_168
  unfold WittSubspaceNs940.matrixDetDerivDef
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end WittSubspaceNs360

theorem artin_galois_prop_of_galois_matrix_lem (h_step_hyp_51326 : WittSubspaceNs940.GaloisCardStruct) (hFI : CoreArithmeticNs1682.GaloisStruct14)
    (hIP : WittSubspaceNs940.GaloisValStruct) (h_ne_zero_hyp_832 : WittSubspaceNs940.IsGaloisMatrixDetExistsPred)
    (h_ne_zero_hyp_538 : WittSubspaceNs940.MatrixDetLogStruct) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : WittSubspaceNs940.ArtinGaloisNs1996 ζ (fun i => σ i x₀) matrixLinearDef_1292) (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun a => matrixLinearDef_1292 (A a)).det ≠ 0)
    (h_le_hyp_6002 : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hW : WittSubspaceNs940.LiesOver2
        W q) (P : Fin d → WittSubspaceNs940.primeSpectrumDef_62 F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → WittSubspaceNs940.LinearRecurrenceSymbolsNs d, (WittSubspaceNs940.matrixDetDerivDef ζ
        (fun i => σ i x₀) matrixLinearDef_1292 H ≠ 0 ∧ (∀ a, (H a).IsLinearRecurrenceEqZeroPred) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, WittSubspaceNs940.IsLinearRecurrenceMemPred W γ ∧ WittSubspaceNs940.IsCoreArithmeticPropPred12 ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 W q) (σ (A a) x₀) -
          IsValLePred14 W (σ (A a) x₀)
          (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + WittSubspaceNs940.wittSubspaceDef_478 W q
            (d.factorial : L)) + 1 else 0) -
        WittSubspaceNs940.wittSubspaceDef_478 W q (Matrix.of fun a => matrixLinearDef_1292 (A a)).det ≤
      -WittSubspaceNs940.wittSubspaceDef_478 W q (WittSubspaceNs940.matrixDetDerivDef ζ
          (fun i => σ i x₀) matrixLinearDef_1292 H) - WittSubspaceNs940.IsValEqPred ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, matrix_eq_zero_lem_168, hineq⟩ := h_ne_zero_hyp_538 L ζ (fun i => σ i x₀) matrixLinearDef_1292 A
        (W.adicAbv (log_exp_ne_zero_lem_2 hW)) hgen.ne diff_det_eq_of_matrix_lem_6
    refine ⟨H, ⟨matrix_eq_zero_lem_168, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have h_step_hyp_22396 : ∑ a, WittSubspaceNs940.linearRecurrenceDef_36
        (fun y => -Real.log (W.adicAbv (log_exp_ne_zero_lem_2 hW) y)) (σ (A a) x₀) =
        ∑ a, WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold WittSubspaceNs940.linearRecurrenceDef_36
      dsimp only
      rw [log_eq_lem_4 hW (hgen.ne _).1, log_eq_lem_4 hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (log_exp_ne_zero_lem_2 hW) ((d.factorial : ℕ) : L)) =
        -WittSubspaceNs940.wittSubspaceDef_478 W q (d.factorial : L) := by
      rw [← log_eq_lem_4 hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (log_exp_ne_zero_lem_2 hW) (Matrix.of fun a => matrixLinearDef_1292 (A a)).det) =
        WittSubspaceNs940.wittSubspaceDef_478 W q (Matrix.of fun a => matrixLinearDef_1292 (A a)).det := log_eq_lem_4 hW diff_det_eq_of_matrix_lem_6
    have hJ' : Real.log (W.adicAbv (log_exp_ne_zero_lem_2 hW) (WittSubspaceNs940.matrixDetDerivDef ζ
        (fun i => σ i x₀) matrixLinearDef_1292 H)) =
        -WittSubspaceNs940.wittSubspaceDef_478 W q (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 H) := by
      rw [← log_eq_lem_4 hW matrix_eq_zero_lem_168]
      ring
    rw [h_step_hyp_22396, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 W q) (σ (A a) x₀) - IsValLePred14 W (σ
        (A a) x₀)
        (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat) ≤ ∑ a, WittSubspaceNs940.linearRecurrenceDef_36
            (WittSubspaceNs940.wittSubspaceDef_478 W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [artin_galois_le_lem_1036 W (σ (A a) x₀)
                                        (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat]
    linarith [artin_galois_le_lem_564 ζ (fun i => σ i x₀) W H]
  · have h_card_hyp_48 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := h_step_hyp_51326 L W q hW h_card_hyp_48
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h_step_hyp_56862 : WittSubspaceNs940.IsCoreArithmeticPropPred12 ζ (fun i => σ i x₀) γ (artinGaloisDef_382 σ γ) :=
      ⟨artin_galois_eq_of_coprime_lem_10 hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          artin_galois_eq_lem_10224 σ γ i x₀⟩
    have h_eq_hyp_1520 : ∀ i, WittSubspaceNs940.LiesOver2 (P i) q := fun i =>
        ⟨hW.1, (ideal_val_iff_lem (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (ideal_val_iff_lem W q).2 hW.2))⟩
    have he : ∀ i, 0 < (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P i) (q : F)).toNat ∧ (γ ^ (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := val_lt_lem_2 (h_eq_hyp_1520 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, matrix_eq_zero_lem_168, hineq⟩ := h_ne_zero_hyp_832 hFI L ζ (fun i => σ i x₀) matrixLinearDef_1292 A W q γ (artinGaloisDef_382 σ γ)
      (fun i => (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt h_le_hyp_6002 h_card_hyp_48) hγ h_step_hyp_56862 he diff_det_eq_of_matrix_lem_6
    refine ⟨H, ⟨matrix_eq_zero_lem_168, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, artinGaloisDef_382 σ γ, hγ, h_step_hyp_56862, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, IsValLePred14]
    linarith

theorem matrix_log_ne_zero_of_det_lem (h_ne_zero_hyp_538 : WittSubspaceNs940.MatrixDetLogStruct) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun a => matrixLinearDef_1292 (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → WittSubspaceNs940.LinearRecurrenceSymbolsNs d, (WittSubspaceNs940.matrixDetDerivDef ζ x matrixLinearDef_1292 H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).IsLinearRecurrenceEqZeroPred) ∧
      ∑ a, WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => matrixLinearDef_1292 (A a)).det‖ ≤
            Real.log ‖φ (WittSubspaceNs940.matrixDetDerivDef ζ x matrixLinearDef_1292 H)‖ := by
  obtain ⟨H, hH, matrix_eq_zero_lem_168, hineq⟩ := h_ne_zero_hyp_538 L ζ x matrixLinearDef_1292 A (NumberField.place φ) hx diff_det_eq_of_matrix_lem_6
  refine ⟨H, ⟨matrix_eq_zero_lem_168, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end ArtinGaloisNs540
end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
