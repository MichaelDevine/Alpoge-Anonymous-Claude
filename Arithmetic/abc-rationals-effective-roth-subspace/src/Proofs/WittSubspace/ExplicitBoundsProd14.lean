import Mathlib.NumberTheory.Height.Basic
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2

section

namespace ExplicitBounds


def prodDef_14 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ :=
  ∏ l, (t l).den

private def prodDef_28 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

private def logHeightLogDef {ι : Type} (t : ι → ℚ) (l : ι) : ℕ :=
  max (t l).num.natAbs (t l).den

private theorem log_le_lem_24 {ι : Type} (t : ι → ℚ) (l : ι) : (t l).den ≤ logHeightLogDef t l :=
  le_max_right _ _

private theorem log_le_lem_274 {a : ℤ} {P : ℕ} (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    Arithmetic2.artinGaloisDef a ≤ Real.log P := by
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hP) ha)

private theorem log_card_le_of_log_height_lem {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log (∏ l, logHeightLogDef t l : ℕ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (logHeightLogDef t l : ℝ) ≠ 0 := fun l ↦ by
    have := (t l).den_pos.trans_le (log_le_lem_24 t l)
    positivity
  push_cast
  rw [Real.log_prod fun l _ ↦ hpos l]
  calc ∑ l, Real.log (logHeightLogDef t l) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ ↦ (Rat.logHeight₁_eq_log_max (t l)).ge.trans (hB l)
    _ = Fintype.card ι * B := by simp

private theorem prod_le_lem_170 {ι : Type} [Fintype ι] (t : ι → ℚ) :
    1 ≤ ∏ l, logHeightLogDef t l :=
  Finset.one_le_prod fun l _ ↦ (t l).den_pos.trans_le (log_le_lem_24 t l)

private theorem witt_subspace_eq_lem_1646 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (prodDef_28 t l : ℚ) = (prodDef_14 t : ℤ) * t l := by
  rw [prodDef_28, prodDef_14]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Rat.mul_den_eq_num (t l)]
  ring

private theorem padic_val_lt_of_prime_lem_2 {q : ℕ} (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  have := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := fun hn ↦ hq.one_lt.ne' <| Nat.dvd_one.mp <|
    r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  have h1 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum]
  omega

theorem card_exists_of_log_height_lem {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) (hB₀ : 0 ≤ B) :
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ Arithmetic2.artinGaloisDef N ≤ Fintype.card ι * B ∧
      (∀ l, Arithmetic2.artinGaloisDef (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N := by
  classical
  have hsize {a : ℤ} (h : a.natAbs ≤ ∏ l, logHeightLogDef t l) : Arithmetic2.artinGaloisDef a ≤ Fintype.card ι * B :=
    (log_le_lem_274 (prod_le_lem_170 t) h).trans (log_card_le_of_log_height_lem t hB)
  refine ⟨prodDef_14 t, prodDef_28 t, ?_, witt_subspace_eq_lem_1646 t, hsize ?_, fun l ↦ hsize ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos fun l _ ↦ (t l).den_pos
  · rw [Int.natAbs_natCast, prodDef_14]
    exact Finset.prod_le_prod fun l _ ↦ log_le_lem_24 t l
  · rw [prodDef_28, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod fun l' _ ↦ log_le_lem_24 t l')
  · intro q hq core_arithmetic_eq_lem_15176 hdvd
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (Int.natCast_dvd_natCast.mp hdvd)
    exact (padic_val_lt_of_prime_lem_2 hq (t l) hl).not_ge (core_arithmetic_eq_lem_15176 l)

end ExplicitBounds
