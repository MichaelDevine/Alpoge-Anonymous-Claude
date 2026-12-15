import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph214
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2436
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart12

namespace Arithmetic2.Roth.Subspace2
open Arithmetic2.E

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace ExplicitConstantsForm

theorem sum_le_lem_532 {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem polynomial_rings_le_lem_1810 {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem abs_le_lem_1286 (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem abs_le_lem_78 {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (abs_le_lem_1286 N)
  · exact polynomial_rings_le_lem_1810 h h (h'.trans_le h)

theorem core_arithmetic_le_lem_732 {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    IsCombinatoricsGraphLePred26 n e d ≤ IsCombinatoricsGraphLePred26 n' e' d' := by
  unfold IsCombinatoricsGraphLePred26
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (CoreArithmeticNs3956.core_arithmetic_le_lem_5722 4 (by omega)))

theorem core_arithmetic_le_lem_5992 {N' N : ℕ} (h : N' ≤ N) : skolemPeriod N' ≤ skolemPeriod N := by
  unfold skolemPeriod torsionBound
  exact Nat.factorial_le (polynomial_rings_le_lem_1810 (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem core_arithmetic_le_lem_1842 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    coreArithmeticDef_1886 N' M ≤ coreArithmeticDef_1886 N M := by
  unfold coreArithmeticDef_1886
  exact Nat.mul_le_mul (Nat.factorial_le h) (polynomial_rings_le_lem_1810
    (Nat.mul_le_mul (abs_le_lem_78 h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (abs_le_lem_1286 N) (pow_pos (Nat.succ_pos M) N)))

theorem core_arithmetic_le_lem_5714 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    coreArithmeticDef_156 N' M ≤ coreArithmeticDef_156 N M := by
  unfold coreArithmeticDef_156 coreArithmeticDef_390
  have hL := core_arithmetic_le_lem_5992 h
  have h_le_hyp_4022 : 0 < 2 * skolemPeriod N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (polynomial_rings_le_lem_1810 (Nat.mul_le_mul_left 2 hL) h h_le_hyp_4022)) (core_arithmetic_le_lem_1842 M h)

theorem core_arithmetic_le_lem_5944 {N' N : ℕ} (h : N' ≤ N) :
    sumDef_452 IsCombinatoricsGraphLePred26 N' ≤ (N + 1) * ((N.factorial + 1) * IsCombinatoricsGraphLePred26 N N N.factorial) := by
  unfold sumDef_452
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), IsCombinatoricsGraphLePred26 n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * IsCombinatoricsGraphLePred26 N N N.factorial) :=
        sum_le_lem_532 fun n hn => sum_le_lem_532 fun d hd =>
          core_arithmetic_le_lem_732 (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * IsCombinatoricsGraphLePred26 N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem core_arithmetic_le_lem_304 {N' N : ℕ} (h : N' ≤ N) :
    sumDef_618 abelianHeightsDef_574 N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold sumDef_618
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), abelianHeightsDef_574 n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        sum_le_lem_532 fun n _ => sum_le_lem_532 fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem core_arithmetic_le_lem_6544 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    coreArithmeticDef_2426 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 N' M ≤
      (N + 1) * ((N.factorial + 1) * IsCombinatoricsGraphLePred26 N N N.factorial) *
        (1 + skolemPeriod N * (M + 1) + N * coreArithmeticDef_156 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        coreArithmeticDef_156 N M + 1 := by
  unfold coreArithmeticDef_2426
  have h1 := core_arithmetic_le_lem_5944 h
  have h2 := core_arithmetic_le_lem_304 h
  have h3 := core_arithmetic_le_lem_5992 h
  have h4 := core_arithmetic_le_lem_5714 M h
  gcongr

theorem core_arithmetic_le_lem_3030 (N M : ℕ) :
    coreArithmeticDef_2100 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 N M ≤ skolemExplicit N M := by
  have hs : sumDef_236 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 N M ≤
      (N + 1) * (skolemPeriod N * ((N + 1) * ((N.factorial + 1) * IsCombinatoricsGraphLePred26 N N N.factorial) *
        (1 + skolemPeriod N * (M + 1) + N * coreArithmeticDef_156 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        coreArithmeticDef_156 N M + 1 + 1)) + N := by
    unfold sumDef_236
    exact Nat.add_le_add_right (sum_le_lem_532 fun N' hN' =>
      Nat.mul_le_mul (core_arithmetic_le_lem_5992 hN') (Nat.add_le_add_right (core_arithmetic_le_lem_6544 M hN') 1)) N
  unfold coreArithmeticDef_2100
  exact Nat.add_le_add_right hs _

end ExplicitConstantsForm

theorem core_arithmetic_eq_lem_11532 : SkolemBound skolemExplicit := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := core_arithmetic_eq_lem_3712 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 combinatorics_graph_eq_lem_2946 core_arithmetic_eq_lem_14702
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (ExplicitConstantsForm.core_arithmetic_le_lem_3030 N M), h⟩

end Arithmetic2.Roth.Subspace2
