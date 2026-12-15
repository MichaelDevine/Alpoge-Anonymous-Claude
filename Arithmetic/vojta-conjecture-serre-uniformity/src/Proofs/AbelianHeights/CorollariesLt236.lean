module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrime
public import Proofs.ArtinGalois.CorollariesCardDvdPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart32
public import Proofs.AbelianHeights.CorollariesWittSubspaceLe

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma val_lt_lem_236 {y : L} (hy : valPrimeSpectrumDef_6 P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [valPrimeSpectrumDef_6, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold valPrimeSpectrumDef_6 at hy
    omega

open Classical in
private lemma val_prop_lem_6 (hW : AbelianHeightsStruct50 (P.valuation L) W) {S : W.toAffine.Point}
    (hS : AbelianHeightsNs280 (P.valuation L) S) (n : ℕ) :
    AbelianHeightsNs280 (P.valuation L) (n • S) := by
  have h0 : AbelianHeightsNs280 (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : AbelianHeightsNs280 (P.valuation L) (-S) := by
    simpa using AbelianHeightsNs280.core_arithmetic_prop_lem_12 hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using AbelianHeightsNs280.core_arithmetic_prop_lem_12 hW ih hneg

private lemma abelian_heights_ne_zero_of_zmod_lem_2 (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • IsAbsZmodPropPred12 p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [IsAbsZmodPropPred12] using congrFun h 1
  | some t => simpa [IsAbsZmodPropPred12] using congrFun h 0

private lemma zmod_ne_zero_lem_58 {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem abelian_heights_le_lem_1122 (hD : PrimeSpectrumPrimeStruct2 p v P u W e ρ)
    (h : ∀ σ ∈ primeSpectrumDef_48 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * valPrimeSpectrumDef_6 v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := primeSpectrumDef_48 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have h_norm_lt_hyp_74 : 0 < Nat.card H := Nat.card_pos
  have h_ideal_norm_ideal_lt_hyp_4 : 0 < Nat.card (primeSpectrumDef_48 F P) := Nat.card_pos
  have h_lt_hyp_2024 := hD.abelian_heights_lt_of_prime_spectrum_val_lem_2
  obtain ⟨c0, hc0⟩ : ∃ c, valPrimeSpectrumDef_6 v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.sum_fld] at hs
    omega
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -12 * valPrimeSpectrumDef_6 v (p : F) ≤ valPrimeSpectrumDef_6 v (ρ c0) := by
    rw [← hD.sum_fld, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, valPrimeSpectrumDef_6 v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.combinatorics_graph_ne_zero_of_nat_deg_lem c
    omega
  set g := IsAbsZmodPropPred12 p c0
  have h_eq_hyp_4880 : valPrimeSpectrumDef_6 P (abelianHeightsDef_502 W p (e g)) = Nat.card (primeSpectrumDef_48 F P) * valPrimeSpectrumDef_6 v (ρ c0) := by
    rw [← hD.ratio, hD.abelian_heights_eq_of_prime_spectrum_lem_6]
  have h_le_hyp_11472 : valPrimeSpectrumDef_6 P (abelianHeightsDef_502 W p (e g)) < 0 := by
    rw [h_eq_hyp_4880]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast h_ideal_norm_ideal_lt_hyp_4) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (abelian_heights_le_lem_858 hD.good hn).not_gt (val_lt_lem_236 h_le_hyp_11472)
  have core_arithmetic_exists_lem_758 := zmod_ne_zero_lem_58 hk
  have core_arithmetic_eq_lem_7230 : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := zmod_ne_zero_lem_58 hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ core_arithmetic_exists_lem_758]
    rcases val_prop_lem_6 hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact abelian_heights_ne_zero_of_zmod_lem_2 c0 hm0)
    · rwa [hmul]
  have matrix_linear_eq_lem_5150 : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ valPrimeSpectrumDef_6 P ((m • e g).xRep 0) := by
      refine card_dvd_of_prime_spectrum_lem P H inf_le_left fun σ hσ => ?_
      have h_step_hyp_52930 : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 h_step_hyp_52930 _
    have hneg := core_arithmetic_eq_lem_7230 m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold valPrimeSpectrumDef_6 at hq
    have polynomial_rings_eq_lem_1442 : q < 0 := by nlinarith
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 := Finset.prod_le_prod fun m hm => pow_le_pow_left' (matrix_linear_eq_lem_5150 m hm) 6
  rw [← prod_mem_lem_206 hD.good core_arithmetic_eq_lem_7230, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at mvpoly_poly_tot_deg_le_lem_206
  have diff_on_diff_exists_lem_8 := WithZero.le_log_of_exp_le mvpoly_poly_tot_deg_le_lem_206
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at diff_on_diff_exists_lem_8
  push_cast at diff_on_diff_exists_lem_8
  have h_step_hyp_30152 : valPrimeSpectrumDef_6 P (abelianHeightsDef_502 W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold valPrimeSpectrumDef_6
    linarith
  rw [h_eq_hyp_4880] at h_step_hyp_30152
  have hcard : (Nat.card (primeSpectrumDef_48 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (primeSpectrumDef_48 F P) := by positivity
  have h_ne_zero_hyp_280 : (0 : ℤ) < Nat.card H := by exact_mod_cast h_norm_lt_hyp_74
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ valPrimeSpectrumDef_6 v (ρ c0) + 12 * valPrimeSpectrumDef_6 v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (primeSpectrumDef_48 F P) by linarith) h_lt_hyp_2024.le,
    mul_pos h_ne_zero_hyp_280 (show (0 : ℤ) < p - 1 - 24 * valPrimeSpectrumDef_6 v (p : F) by linarith)]

end Corollaries
