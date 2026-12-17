module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators

namespace aux_sym_5167.aux_sym_10678.AuxNs2143

def prodDef_7 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def finsetProdDef_5 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def auxDef_11740 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem log_eq_lem_10 {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (auxDef_11740 t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem log_le_lem_140 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    aux_sym_17 a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem log_card_le_lem_52 {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, auxDef_11740 t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (auxDef_11740 t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ auxDef_11740 t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (auxDef_11740 t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (log_eq_lem_10 t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem prod_le_lem_42 {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, auxDef_11740 t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem aux_eq_lem_7656 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (finsetProdDef_5 t l : ℚ) = (prodDef_7 t : ℤ) * t l := by
  rw [finsetProdDef_5, prodDef_7]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem lt_of_prime_lem_7 (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem aux_lem_11103 : primeCardDef_2 := by
  intro ι _ t B hB _
  classical
  refine ⟨(prodDef_7 t : ℤ), finsetProdDef_5 t, ?_, fun l => aux_eq_lem_7656 t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < prodDef_7 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (log_le_lem_140 _ _ (prod_le_lem_42 t) ?_).trans (log_card_le_lem_52 t B hB)
    rw [Int.natAbs_natCast, prodDef_7]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (log_le_lem_140 _ _ (prod_le_lem_42 t) ?_).trans (log_card_le_lem_52 t B hB)
    rw [finsetProdDef_5, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq aux_sym_6589 aux_sym_2075
    have h_step_37375 : q ∣ prodDef_7 t := by exact_mod_cast aux_sym_2075
    rw [prodDef_7] at h_step_37375
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h_step_37375
    exact absurd (aux_sym_6589 l) (not_le.mpr (lt_of_prime_lem_7 q hq (t l) hl))

end aux_sym_5167.aux_sym_10678.AuxNs2143
