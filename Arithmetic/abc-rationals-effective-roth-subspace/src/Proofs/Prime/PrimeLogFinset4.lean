import Mathlib.NumberTheory.Height.Basic
import Proofs.WittVector.WittNumberFieldMvpoly52

section

namespace aux_sym_4781


def prodDef_7 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ :=
  ∏ l, (t l).den

private def finsetProdDef_5 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

private def auxDef_11740 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ :=
  max (t l).num.natAbs (t l).den

private theorem aux_sym_438 {ι : Type} (t : ι → ℚ) (l : ι) : (t l).den ≤ auxDef_11740 t l :=
  le_max_right _ _

private theorem log_le_lem_140 {a : ℤ} {P : ℕ} (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    aux_sym_5167.aux_sym_17 a ≤ Real.log P := by
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hP) ha)

private theorem log_card_le_lem_52 {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log (∏ l, auxDef_11740 t l : ℕ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (auxDef_11740 t l : ℝ) ≠ 0 := fun l ↦ by
    have := (t l).den_pos.trans_le (aux_sym_438 t l)
    positivity
  push_cast
  rw [Real.log_prod fun l _ ↦ hpos l]
  calc ∑ l, Real.log (auxDef_11740 t l) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ ↦ (Rat.logHeight₁_eq_log_max (t l)).ge.trans (hB l)
    _ = Fintype.card ι * B := by simp

private theorem prod_le_lem_42 {ι : Type} [Fintype ι] (t : ι → ℚ) :
    1 ≤ ∏ l, auxDef_11740 t l :=
  Finset.one_le_prod fun l _ ↦ (t l).den_pos.trans_le (aux_sym_438 t l)

private theorem aux_eq_lem_7656 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (finsetProdDef_5 t l : ℚ) = (prodDef_7 t : ℤ) * t l := by
  rw [finsetProdDef_5, prodDef_7]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Rat.mul_den_eq_num (t l)]
  ring

private theorem lt_of_prime_lem_7 {q : ℕ} (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  have := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := fun hn ↦ hq.one_lt.ne' <| Nat.dvd_one.mp <|
    r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  have h1 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum]
  omega

theorem aux_lem_13370 {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) (hB₀ : 0 ≤ B) :
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ aux_sym_5167.aux_sym_17 N ≤ Fintype.card ι * B ∧
      (∀ l, aux_sym_5167.aux_sym_17 (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N := by
  classical
  have hsize {a : ℤ} (h : a.natAbs ≤ ∏ l, auxDef_11740 t l) : aux_sym_5167.aux_sym_17 a ≤ Fintype.card ι * B :=
    (log_le_lem_140 (prod_le_lem_42 t) h).trans (log_card_le_lem_52 t hB)
  refine ⟨prodDef_7 t, finsetProdDef_5 t, ?_, aux_eq_lem_7656 t, hsize ?_, fun l ↦ hsize ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos fun l _ ↦ (t l).den_pos
  · rw [Int.natAbs_natCast, prodDef_7]
    exact Finset.prod_le_prod fun l _ ↦ aux_sym_438 t l
  · rw [finsetProdDef_5, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod fun l' _ ↦ aux_sym_438 t l')
  · intro q hq aux_sym_6589 hdvd
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (Int.natCast_dvd_natCast.mp hdvd)
    exact (lt_of_prime_lem_7 hq (t l) hl).not_ge (aux_sym_6589 l)

end aux_sym_4781
