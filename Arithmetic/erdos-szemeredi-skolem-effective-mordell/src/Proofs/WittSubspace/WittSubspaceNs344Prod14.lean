module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

def prodDef_14 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def prodDef_28 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def logHeightLogDef {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem log_height_log_eq_lem {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (logHeightLogDef t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem log_le_lem_274 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    artinGaloisDef a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem log_card_le_of_log_height_lem {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, logHeightLogDef t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (logHeightLogDef t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ logHeightLogDef t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (logHeightLogDef t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (log_height_log_eq_lem t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem prod_le_lem_170 {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, logHeightLogDef t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem witt_subspace_eq_lem_1646 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (prodDef_28 t l : ℚ) = (prodDef_14 t : ℤ) * t l := by
  rw [prodDef_28, prodDef_14]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem padic_val_lt_of_prime_lem_2 (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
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

theorem witt_subspace_lt_lem_72 : LogHeightPadicValPrimeStruct := by
  intro ι _ t B hB _
  classical
  refine ⟨(prodDef_14 t : ℤ), prodDef_28 t, ?_, fun l => witt_subspace_eq_lem_1646 t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < prodDef_14 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (log_le_lem_274 _ _ (prod_le_lem_170 t) ?_).trans (log_card_le_of_log_height_lem t B hB)
    rw [Int.natAbs_natCast, prodDef_14]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (log_le_lem_274 _ _ (prod_le_lem_170 t) ?_).trans (log_card_le_of_log_height_lem t B hB)
    rw [prodDef_28, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq core_arithmetic_eq_lem_15176 log_height_le_lem_26
    have h_step_hyp_42360 : q ∣ prodDef_14 t := by exact_mod_cast log_height_le_lem_26
    rw [prodDef_14] at h_step_hyp_42360
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h_step_hyp_42360
    exact absurd (core_arithmetic_eq_lem_15176 l) (not_le.mpr (padic_val_lt_of_prime_lem_2 q hq (t l) hl))

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
