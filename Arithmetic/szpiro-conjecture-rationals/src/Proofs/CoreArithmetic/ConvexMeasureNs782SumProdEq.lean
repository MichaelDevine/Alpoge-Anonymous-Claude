module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

private theorem sum_prod_eq_of_prime_lem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem core_arithmetic_dvd_of_prime_lem_20 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ wittSubspaceDef_222 A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_step_hyp_57490 := Nat.prime_iff_prime_int.mp hp
  have h_eq_hyp_3496 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases h_step_hyp_57490.dvd_or_dvd h_eq_hyp_3496 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact h_step_hyp_57490.dvd_of_dvd_pow h

private theorem core_arithmetic_dvd_of_prime_lem_32 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ wittSubspaceDef_222 A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have h_step_hyp_57490 := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases h_step_hyp_57490.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact h_step_hyp_57490.dvd_of_dvd_pow h

private theorem core_arithmetic_eq_of_prime_lem_86 {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem core_arithmetic_prop_lem_2850 {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (core_arithmetic_eq_lem_15176 : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (h_step_hyp_26672 : ¬ (4 ≤ α ∧ 6 ≤ β)) (core_arithmetic_eq_lem_1694 : p = 2 → 12 ≤ k) (prop_fld_1940 : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu core_arithmetic_eq_lem_15176 hG
    have := core_arithmetic_eq_lem_1694 rfl
    clear prop_fld_1940 hn1 hn2 hab hba hw
    omega
  · norm_num at hu core_arithmetic_eq_lem_15176 hG
    have := prop_fld_1940 rfl
    clear core_arithmetic_eq_lem_1694 hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at core_arithmetic_eq_lem_15176
    clear core_arithmetic_eq_lem_1694 prop_fld_1940
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem core_arithmetic_eq_lem_552 : IsCoreArithmeticEqPred718 := by
  intro h_step_hyp_1710 A B h_step_hyp_26672 hA hB hD
  obtain ⟨-, -, -, -, h_step_hyp_40160⟩ := h_step_hyp_1710 A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have val_fld_2980 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have val_fld_2436 : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : convexMeasureDef_674 A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at val_fld_2980 ⊢; exact val_fld_2980)
  have hgA : (convexMeasureDef_674 A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (convexMeasureDef_674 A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (convexMeasureDef_626 A B).natAbs * convexMeasureDef_674 A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (convexMeasureDef_720 A B).natAbs * convexMeasureDef_674 A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (convexMeasureDef_356 A B).natAbs * convexMeasureDef_674 A B = (wittSubspaceDef_222 A B).natAbs := by
    have h : convexMeasureDef_356 A B * convexMeasureDef_674 A B = wittSubspaceDef_222 A B := by
      rw [convexMeasureDef_356, add_mul, convexMeasureDef_626, convexMeasureDef_720, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, wittSubspaceDef_222]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2) =
      (convexMeasureDef_626 A B).natAbs * (convexMeasureDef_720 A B).natAbs * (convexMeasureDef_356 A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [h_step_hyp_40160, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (convexMeasureDef_626 A B).natAbs
  set V := (convexMeasureDef_720 A B).natAbs
  set W := (convexMeasureDef_356 A B).natAbs
  set g := convexMeasureDef_674 A B
  have h_le_hyp_6554 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ val_fld_2980)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ val_fld_2436)
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have h_ne_zero_hyp_1634 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero h_le_hyp_6554 hV0) h_prod_ne_zero_hyp_6
  have hr : naturalRadical (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : IsProdLePred18 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : IsProdLePred24 A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have polynomial_rings_eq_lem_1442 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_1442]
  have hK : abelianHeightsDef_430 ≠ 0 := by norm_num [abelianHeightsDef_430]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have h_eq_hyp_3044 : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero h_le_hyp_6554 hV0) h_prod_ne_zero_hyp_6, Nat.factorization_mul h_le_hyp_6554 hV0]
    rfl
  have h_iff_hyp_106 : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization h_ne_zero_hyp_1634, h_eq_hyp_3044]
  have h_dvd_hyp_214 : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have h_integral_hyp_2 : (naturalRadical (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (naturalRadical (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [naturalRadical, sum_prod_eq_of_prime_lem fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => h_iff_hyp_106.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have h_step_hyp_57022 : (IsProdLePred18 A B).factorization p ≤ 1 ∧ (1 ≤ (IsProdLePred18 A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [IsProdLePred18, sum_prod_eq_of_prime_lem fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, h_dvd_hyp_104⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, h_iff_hyp_106] at h_dvd_hyp_104
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← core_arithmetic_eq_of_prime_lem_86 Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul h_le_hyp_6554 hg, Finsupp.add_apply]
  have h_cont_hyp_40 : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← core_arithmetic_eq_of_prime_lem_86 Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have h_mem_hyp_3396 : W.factorization p + g.factorization p = (wittSubspaceDef_222 A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul h_prod_ne_zero_hyp_6 hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd val_fld_2980 val_fld_2436, Finsupp.inf_apply]
  rw [core_arithmetic_eq_of_prime_lem_86 Nat.prime_two 2 3 ha,
    core_arithmetic_eq_of_prime_lem_86 Nat.prime_three 3 2 hb] at hfg
  have h_deg_eq_hyp : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, core_arithmetic_eq_lem_23628⟩
    have h_eq_hyp_1048 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have h_ne_zero_hyp_922 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr core_arithmetic_eq_lem_23628)
    push_cast at h_eq_hyp_1048 h_ne_zero_hyp_922
    exact h_step_hyp_26672 p hp ⟨h_eq_hyp_1048, h_ne_zero_hyp_922⟩
  have hK2 : p = 2 → 12 ≤ abelianHeightsDef_430.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have h_mvpoly_poly_eq_hyp_2 : p = 3 → 14 ≤ abelianHeightsDef_430.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have h_dvd_hyp_42 : 5 ≤ p → 1 ≤ (wittSubspaceDef_222 A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ IsProdLePred24 A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (wittSubspaceDef_222 A B).natAbs.factorization p →
      1 ≤ (IsProdLePred24 A B).factorization p := fun h5 hδ => by
    have h := h_dvd_hyp_42 h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (wittSubspaceDef_222 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (IsProdLePred24 A B).factorization p :=
    fun h5 hδ hα => by
      have h := h_dvd_hyp_42 h5 hδ
      rw [ite_eq_left ((h_dvd_hyp_214 hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (wittSubspaceDef_222 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (h_dvd_hyp_214 hB).mp (core_arithmetic_dvd_of_prime_lem_20 hp h5 ((h_dvd_hyp_214 hD).mpr hδ) ((h_dvd_hyp_214 hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (wittSubspaceDef_222 A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (h_dvd_hyp_214 hA).mp (core_arithmetic_dvd_of_prime_lem_32 hp h5 ((h_dvd_hyp_214 hD).mpr hδ) ((h_dvd_hyp_214 hB).mpr hβ))
  have h_le_hyp_6776 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact core_arithmetic_prop_lem_2850 (by omega) h_integral_hyp_2 h_step_hyp_57022 hfU h_cont_hyp_40 h_mem_hyp_3396 hfg h_deg_eq_hyp hK2 h_mvpoly_poly_eq_hyp_2 hN1 hN2 hAB hBA

end Corollaries.ConvexMeasureNs782
