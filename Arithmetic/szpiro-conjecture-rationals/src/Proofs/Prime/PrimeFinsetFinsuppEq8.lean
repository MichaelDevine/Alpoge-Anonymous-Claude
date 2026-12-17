module
public import Proofs.Computability.CoprimeComputableFinset2

public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

private theorem prod_eq_of_prime_lem_5 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem of_prime_lem_95 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ aux_sym_2112 A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_step_50881 := Nat.prime_iff_prime_int.mp hp
  have h_step_19903 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases h_step_50881.dvd_or_dvd h_step_19903 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact h_step_50881.dvd_of_dvd_pow h

private theorem of_prime_lem_131 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ aux_sym_2112 A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have h_step_50881 := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases h_step_50881.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact h_step_50881.dvd_of_dvd_pow h

private theorem eq_of_prime_lem_100 {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem aux_le_lem_7813 {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (aux_sym_6589 : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (h_step_23599 : ¬ (4 ≤ α ∧ 6 ≤ β)) (aux_sym_969 : p = 2 → 12 ≤ k) (aux_sym_9068 : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu aux_sym_6589 hG
    have := aux_sym_969 rfl
    clear aux_sym_9068 hn1 hn2 hab hba hw
    omega
  · norm_num at hu aux_sym_6589 hG
    have := aux_sym_9068 rfl
    clear aux_sym_969 hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at aux_sym_6589
    clear aux_sym_969 aux_sym_9068
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem aux_lem_910 : auxDef_3439 := by
  intro h_step_1483 A B h_step_23599 hA hB hD
  obtain ⟨-, -, -, -, h_step_35456⟩ := h_step_1483 A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (aux_sym_2112 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have aux_sym_5044 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have aux_sym_4104 : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : auxDef_10842 A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at aux_sym_5044 ⊢; exact aux_sym_5044)
  have hgA : (auxDef_10842 A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (auxDef_10842 A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (auxDef_9697 A B).natAbs * auxDef_10842 A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (auxDef_11545 A B).natAbs * auxDef_10842 A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (auxDef_5766 A B).natAbs * auxDef_10842 A B = (aux_sym_2112 A B).natAbs := by
    have h : auxDef_5766 A B * auxDef_10842 A B = aux_sym_2112 A B := by
      rw [auxDef_5766, add_mul, auxDef_9697, auxDef_11545, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, aux_sym_2112]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2) =
      (auxDef_9697 A B).natAbs * (auxDef_11545 A B).natAbs * (auxDef_5766 A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [h_step_35456, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (auxDef_9697 A B).natAbs
  set V := (auxDef_11545 A B).natAbs
  set W := (auxDef_5766 A B).natAbs
  set g := auxDef_10842 A B
  have h_step_23455 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ aux_sym_5044)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ aux_sym_4104)
  have h_step_30850 : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have h_step_44645 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero h_step_23455 hV0) h_step_30850
  have hr : aux_sym_9553 (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : aux_sym_8484 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : aux_sym_9248 A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have aux_sym_2439 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 aux_sym_2439, aux_sym_2439]
  have hK : auxDef_6670 ≠ 0 := by norm_num [auxDef_6670]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have h_step_17396 : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero h_step_23455 hV0) h_step_30850, Nat.factorization_mul h_step_23455 hV0]
    rfl
  have h_step_52971 : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization h_step_44645, h_step_17396]
  have h_step_44396 : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have h_step_3470 : (aux_sym_9553 (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (aux_sym_9553 (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [aux_sym_9553, prod_eq_of_prime_lem_5 fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => h_step_52971.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have h_step_50472 : (aux_sym_8484 A B).factorization p ≤ 1 ∧ (1 ≤ (aux_sym_8484 A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [aux_sym_8484, prod_eq_of_prime_lem_5 fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, h_step_22107⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, h_step_52971] at h_step_22107
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← eq_of_prime_lem_100 Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul h_step_23455 hg, Finsupp.add_apply]
  have h_step_6581 : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← eq_of_prime_lem_100 Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have h_step_44254 : W.factorization p + g.factorization p = (aux_sym_2112 A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul h_step_30850 hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd aux_sym_5044 aux_sym_4104, Finsupp.inf_apply]
  rw [eq_of_prime_lem_100 Nat.prime_two 2 3 ha,
    eq_of_prime_lem_100 Nat.prime_three 3 2 hb] at hfg
  have h_step_30032 : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, aux_sym_10106⟩
    have h_step_6129 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have h_step_25839 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr aux_sym_10106)
    push_cast at h_step_6129 h_step_25839
    exact h_step_23599 p hp ⟨h_step_6129, h_step_25839⟩
  have hK2 : p = 2 → 12 ≤ auxDef_6670.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have h_step_2971 : p = 3 → 14 ≤ auxDef_6670.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have h_step_9493 : 5 ≤ p → 1 ≤ (aux_sym_2112 A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ aux_sym_9248 A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (aux_sym_2112 A B).natAbs.factorization p →
      1 ≤ (aux_sym_9248 A B).factorization p := fun h5 hδ => by
    have h := h_step_9493 h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (aux_sym_2112 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (aux_sym_9248 A B).factorization p :=
    fun h5 hδ hα => by
      have h := h_step_9493 h5 hδ
      rw [ite_eq_left ((h_step_44396 hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (aux_sym_2112 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (h_step_44396 hB).mp (of_prime_lem_95 hp h5 ((h_step_44396 hD).mpr hδ) ((h_step_44396 hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (aux_sym_2112 A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (h_step_44396 hA).mp (of_prime_lem_131 hp h5 ((h_step_44396 hD).mpr hδ) ((h_step_44396 hB).mpr hβ))
  have h_step_24319 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact aux_le_lem_7813 (by omega) h_step_3470 h_step_50472 hfU h_step_6581 h_step_44254 hfg h_step_30032 hK2 h_step_2971 hN1 hN2 hAB hBA

end AuxNs3019.AuxNs2509
