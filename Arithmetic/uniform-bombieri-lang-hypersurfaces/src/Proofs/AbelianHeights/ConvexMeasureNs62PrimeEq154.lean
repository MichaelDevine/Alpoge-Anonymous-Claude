module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.AbelianHeights.ConvexMeasureNs62MatrixCardExists
import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart6
import Proofs.AbelianHeights.ConvexMeasureNs62Le128
import Proofs.AbelianHeights.ConvexMeasureNs62LogPrimeSum

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem prime_eq_lem_154 : IsArtinGaloisEqPred1800 := by
  intro hFE hIM hLP h_le_hyp_9956 h_le_hyp_8456 B hB F _ _ W p d hW hp hd h_eq_hyp_5498 h_step_hyp_47866 h_eq_hyp_7758
  have : Fact p.Prime := ⟨hp⟩
  have h_le_hyp_14906 : 1000 ≤ p := le_trans (by norm_num) h_eq_hyp_5498
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p h_le_hyp_14906 hW
  have : Finite (F →+* L) := finrank_card_le_lem_30 F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    matrix_card_exists_of_finrank_prime_lem hLP h_le_hyp_9956 hB f hW hd h_le_hyp_14906 h_step_hyp_47866 h_eq_hyp_7758 hab
  choose h_eq_hyp_2736 M₀ h_step_hyp_8892 h_step_hyp_56070 h_step_hyp_21684 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then h_eq_hyp_2736 a b h else ∅ with h_step_hyp_60654
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with h_step_hyp_22732
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ IsMatrixZmodMatrixEqZeroPred ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valPrimeSpectrumDef_6 w (6 * p * M a b : L) = 0 →
        0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [h_step_hyp_60654, h_step_hyp_22732]
    split_ifs
    exact h_step_hyp_21684 a b hab
  have h_lt_hyp_2154 : ∀ a b, 0 < M a b := by
    intro a b
    simp only [h_step_hyp_22732]
    split_ifs with h
    · exact h_step_hyp_8892 a b h
    · exact one_pos
  have h_step_hyp_39898 : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [h_step_hyp_22732]
    split_ifs
    exact h_step_hyp_56070 a b hab
  set absDef_100 : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set h_step_hyp_20902 : ℕ := ∏ x ∈ absDef_100, M x.1 x.2 with h_lt_hyp
  have h_ne_zero_hyp_302 : h_step_hyp_20902 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (h_lt_hyp_2154 x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with h_step_hyp_50862
  have h_mem_hyp_1020 : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [h_step_hyp_50862, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (jInv W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ h_step_hyp_20902), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ h_step_hyp_20902), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := sum_le_of_prime_lem_42 (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(h_mem_hyp_1020 l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) := by
    have := finrank_sum_le_of_prime_spectrum_ideal_lem (jInv W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_mem_hyp_1020 l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (ideal_norm_ideal_finrank_le_lem_20 _))
    exact_mod_cast hd
  have h_log_le_hyp_966 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (absDef_100.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : absDef_100.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc absDef_100.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (finrank_card_le_lem_4 F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ h_step_hyp_20902), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := sum_le_of_prime_lem_42 h_ne_zero_hyp_302 (R.filter (fun l => l ∣ h_step_hyp_20902)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_mem_hyp_1020 l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [h_lt_hyp, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (h_lt_hyp_2154 x.1 x.2).ne')]
    calc ∑ x ∈ absDef_100, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ absDef_100, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast h_lt_hyp_2154 x.1 x.2) ?_
          exact_mod_cast h_step_hyp_39898 x.1 x.2 hx'
      _ = absDef_100.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := abelian_heights_prop_of_finrank_matrix_lem hIM h_le_hyp_8456 f hW hd h_eq_hyp_5498 Ψ M hΨ (R.filter (fun l => ¬ l ∣ h_step_hyp_20902))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(h_mem_hyp_1020 l hl.1.1.1).1, (h_mem_hyp_1020 l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v core_arithmetic_eq_lem_15176
        by_contra hlt
        exact hl.1.2 ⟨v, core_arithmetic_eq_lem_15176, lt_of_not_ge hlt⟩)
  have val_fld_1424 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast val_fld_1424.trans hd
  have h_diff_hyp_104 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (jInv W) + log p ^ 3 := by positivity
  have h_step_hyp_36200 : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have val_fld_2760 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diff_hyp_104 2
    have h_le_hyp_9790 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have h_step_hyp_50432 : 2 * ht (jInv W) + log p ^ 3 ≤ 2 * (ht (jInv W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (jInv W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (jInv W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (jInv W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [log_prime_sum_ne_zero_lem, ← h_step_hyp_50862, hsplit]
  linarith

end Corollaries.ConvexMeasureNs62
