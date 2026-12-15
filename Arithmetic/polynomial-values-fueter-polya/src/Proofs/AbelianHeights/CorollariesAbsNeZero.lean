module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart37
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart32

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma abs_ne_zero_of_zmod_lem_4 (c : Option (ZMod p)) : IsAbsZmodPropPred12 p c ≠ 0 := by
  intro h
  cases c with
  | none =>
    have h1 := congrFun h 1
    simp [IsAbsZmodPropPred12] at h1
  | some t =>
    have h0 := congrFun h 0
    simp [IsAbsZmodPropPred12] at h0

private lemma abelian_heights_ne_zero_of_zmod_lem_4 {a : Fin 2 → ZMod p} (ha : a ≠ 0) {k : ℕ}
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hk.2
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  exact smul_ne_zero hkp ha

theorem abelian_heights_le_of_zmod_lem (hD : PrimeSpectrumPrimeStruct2 p v P u W e ρ)
    (h : ∃ σ ∈ primeSpectrumDef_48 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0) :
    (p : ℤ) + 1 ≤ 12 * valPrimeSpectrumDef_6 v (p : F) := by
  classical
  obtain ⟨σ, hσ, -, c, hc0, hc1, norm_le_lem_26, h_cont_hyp_160⟩ := h
  have det_exists_lem_30 := abelian_heights_ne_zero_of_prime_inj_lem hD.good e hD.injective c hc0 hc1 norm_le_lem_26
    (fun a ha => by rw [← h_cont_hyp_160 a]; exact (hσ _ ha).1)
  have hneg : ∀ c' : Option (ZMod p), valPrimeSpectrumDef_6 v (ρ c') ≤ -1 := by
    intro c'
    have hx : ∀ k ∈ Finset.Ico 1 p,
        1 < P.valuation L ((k • e (IsAbsZmodPropPred12 p c')).xRep 0) := by
      intro k hk
      have coeff_ne_zero_of_val_lem : e (k • IsAbsZmodPropPred12 p c') ≠ 0 := by
        rw [← map_zero e]
        exact hD.injective.ne (abelian_heights_ne_zero_of_zmod_lem_4 (abs_ne_zero_of_zmod_lem_4 c') hk)
      rw [← map_nsmul]
      rcases det_exists_lem_30 _ (abelian_heights_ne_zero_of_zmod_lem_4 (abs_ne_zero_of_zmod_lem_4 c') hk) with h0 | h1
      · exact absurd h0 coeff_ne_zero_of_val_lem
      · exact h1
    have hp1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.2 ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
    have zmodDef_48 : 1 < P.valuation L (algebraMap F L (ρ c')) := by
      rw [hD.ratio, prod_mem_lem_206 hD.good hx,
        Finset.one_lt_prod_iff_of_one_le (fun k hk => one_le_pow_of_one_le' (hx k hk).le 6)]
      exact ⟨1, hp1, one_lt_pow' (hx 1 hp1) (by norm_num)⟩
    have hP : valPrimeSpectrumDef_6 P (algebraMap F L (ρ c')) < 0 := by
      have h0 : (0 : ℤ) < WithZero.log (P.valuation L (algebraMap F L (ρ c'))) :=
        WithZero.lt_log_of_exp_lt (by simpa using zmodDef_48)
      simp only [valPrimeSpectrumDef_6]
      omega
    rw [hD.abelian_heights_eq_of_prime_spectrum_lem_6] at hP
    have := neg_of_mul_neg_right hP (Int.natCast_nonneg _)
    omega
  have hsum : ∑ c' : Option (ZMod p), valPrimeSpectrumDef_6 v (ρ c') ≤ ∑ _c' : Option (ZMod p), (-1 : ℤ) :=
    Finset.sum_le_sum fun c' _ => hneg c'
  rw [hD.sum_fld, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card] at hsum
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_neg, mul_one] at hsum
  omega

end Corollaries
