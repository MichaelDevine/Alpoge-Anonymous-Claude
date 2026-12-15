module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section WittSubspaceNs1140

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem abelian_heights_eq_of_prime_spectrum_lem_42 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x * y) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem abelian_heights_eq_of_prime_spectrum_lem_16 (x : L) (n : ℕ) : valPrimeSpectrumDef_6 w (x ^ n) = n * valPrimeSpectrumDef_6 w x := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem artin_galois_eq_of_prime_spectrum_lem_20 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x / y) = valPrimeSpectrumDef_6 w x - valPrimeSpectrumDef_6 w y := by
  simp only [valPrimeSpectrumDef_6, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem abelian_heights_eq_zero_of_prime_spectrum_lem_4 : valPrimeSpectrumDef_6 w (0 : L) = 0 := by
  simp [valPrimeSpectrumDef_6]

private theorem abelian_heights_le_lem_142 (n : ℕ) : 0 ≤ valPrimeSpectrumDef_6 w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold valPrimeSpectrumDef_6
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem abelian_heights_le_of_val_lem_6 {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -valPrimeSpectrumDef_6 w y ≤ 3 * max (-valPrimeSpectrumDef_6 w C) (-valPrimeSpectrumDef_6 w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [valPrimeSpectrumDef_6, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end WittSubspaceNs1140

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem val_le_lem_246 (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem abelian_heights_eq_lem_2380 (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem abelian_heights_eq_of_prime_lem_32 {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ matrixZmodPrimeDef p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : matrixZmodPrimeDef p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold matrixZmodPrimeDef
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem abelian_heights_eq_of_matrix_prime_lem_12 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x = ModularForm.eta τ ^ s * zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) x := by
  simp only [zmodMatrixZmodDef_8, Finset.sum_apply, matrixZmodDef_28, contDef_28, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem abelian_heights_eq_lem_2548 : IsAbelianHeightsEqPred542 := by
  intro h_eq_hyp_6096 h_step_hyp_56518 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, absDef_164, h_step_hyp_23958⟩ := hz
  obtain ⟨g, hg, h_step_hyp_40776⟩ := h_step_hyp_56518 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have h_witt_ne_zero_hyp : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, abelian_heights_eq_zero_of_prime_spectrum_lem_4]
    have h1 := abelian_heights_le_lem_142 w p
    have h2 := min_le_left (0 : ℤ) (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)))
    omega
  have h_step_hyp_61604 : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [absDef_164.2.1, absDef_164.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← h_step_hyp_61604]
      exact (map_ne_zero ι).mpr h_witt_ne_zero_hyp
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, h_step_hyp_23958, abelian_heights_eq_of_matrix_prime_lem_12, h_step_hyp_61604, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_7886⟩ := abelian_heights_eq_lem_2380 ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨h_step_hyp_1298, -⟩ := h_eq_hyp_6096 p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le core_arithmetic_eq_lem_15176 absDef_164.1
    (by rw [hcoe, map_pow, absDef_164.2.1]; ring) (by rw [hcoe, h_step_hyp_61604]) (by
      intro γ i
      obtain ⟨r, hr⟩ := abelian_heights_eq_of_prime_lem_32 ι (IsCyclotomicExtension.zeta_spec p F L) (h_step_hyp_40776 γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [h_eq_hyp_7886, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := h_step_hyp_1298 (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [h_eq_hyp_7886, h_eq_hyp_7886, h_eq_hyp_7886] at hle
  have hV := val_le_lem_246 w hb hle
  have h_ne_zero_hyp_1830 : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_witt_ne_zero_hyp)
  have h_le_hyp_8346 : valPrimeSpectrumDef_6 w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * valPrimeSpectrumDef_6 w (p : L) + 24 * valPrimeSpectrumDef_6 w (z x) - s * valPrimeSpectrumDef_6 w (algebraMap F L W.Δ) := by
    rw [artin_galois_eq_of_prime_spectrum_lem_20 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_witt_ne_zero_hyp),
      abelian_heights_eq_of_prime_spectrum_lem_42 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), abelian_heights_eq_of_prime_spectrum_lem_16, abelian_heights_eq_of_prime_spectrum_lem_16, abelian_heights_eq_of_prime_spectrum_lem_16]
    push_cast
    ring
  have h_step_hyp_26980 : valPrimeSpectrumDef_6 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * valPrimeSpectrumDef_6 w (z x) - (s + 3) * valPrimeSpectrumDef_6 w (algebraMap F L W.Δ) := by
    rw [artin_galois_eq_of_prime_spectrum_lem_20 w (pow_ne_zero _ hzx) (pow_ne_zero _ h_witt_ne_zero_hyp), abelian_heights_eq_of_prime_spectrum_lem_16, abelian_heights_eq_of_prime_spectrum_lem_16, hk]
    push_cast
    ring
  rw [h_step_hyp_26980]
  by_cases h_eq_hyp_1426 : W.c₄ = 0
  · have hj : valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)) = 0 := by
      simp [jInv, h_eq_hyp_1426, abelian_heights_eq_zero_of_prime_spectrum_lem_4]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [h_eq_hyp_1426]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := abelian_heights_le_of_val_lem_6 w h_ne_zero_hyp_1830 h_witt_ne_zero_hyp h_witt_ne_zero_hyp hV
    rw [h_le_hyp_8346, max_self] at h
    rw [hj, min_self]
    linarith
  · have h_mem_hyp_3170 : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr h_eq_hyp_1426
    have hj : valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)) =
        3 * valPrimeSpectrumDef_6 w (algebraMap F L W.c₄) - valPrimeSpectrumDef_6 w (algebraMap F L W.Δ) := by
      rw [jInv, map_div₀, map_pow, artin_galois_eq_of_prime_spectrum_lem_20 w (pow_ne_zero _ h_mem_hyp_3170) h_witt_ne_zero_hyp, abelian_heights_eq_of_prime_spectrum_lem_16]
      push_cast
      ring
    have h := abelian_heights_le_of_val_lem_6 w h_ne_zero_hyp_1830 (pow_ne_zero _ h_mem_hyp_3170) h_witt_ne_zero_hyp hV
    rw [h_le_hyp_8346, abelian_heights_eq_of_prime_spectrum_lem_16, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * valPrimeSpectrumDef_6 w (algebraMap F L W.c₄)) (valPrimeSpectrumDef_6 w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * valPrimeSpectrumDef_6 w (algebraMap F L W.c₄) - valPrimeSpectrumDef_6 w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end Arithmetic2.Variants.MatrixLinearNs12
