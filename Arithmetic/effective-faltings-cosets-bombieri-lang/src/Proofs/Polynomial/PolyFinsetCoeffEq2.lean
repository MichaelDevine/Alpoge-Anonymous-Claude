module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011

namespace AuxNs1171

open Polynomial ArithmeticFunction

open scoped Classical in
theorem aux_eq_lem_1195 (c : ℤ) (k X : ℕ) : polyFinsetCardDef_6 (C c) k X = if primeDef_131 k c then X else 0 := by
  unfold polyFinsetCardDef_6
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem aux_eq_lem_7646 (c : ℤ) (n : ℕ) : aux_sym_6625 (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold aux_sym_6625
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem finset_mem_lem_18 (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * aux_sym_6625 (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [aux_eq_lem_7646]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases aux_sym_2075 : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr aux_sym_2075
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast aux_sym_2075
    simp only [hcast, hmem, aux_sym_2075, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [aux_sym_2075]

open scoped Classical in
theorem aux_eq_lem_4742 (hM : AuxNs6540) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    polySumDef_29 (C c) k = if primeDef_131 k c then 1 else 0 := by
  classical
  unfold polySumDef_29
  simp_rw [finset_mem_lem_18 c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end AuxNs1171

open Polynomial AuxNs1171 in
theorem aux_lem_6709 (hM : AuxNs6540) : AuxNs1171 := by
  intro f hsep aux_sym_8921 k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero aux_sym_8921
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, aux_eq_lem_1195, aux_eq_lem_4742 hM c hc k (by omega)]
  split_ifs <;> simp

end aux_sym_5167.AuxNs6011
