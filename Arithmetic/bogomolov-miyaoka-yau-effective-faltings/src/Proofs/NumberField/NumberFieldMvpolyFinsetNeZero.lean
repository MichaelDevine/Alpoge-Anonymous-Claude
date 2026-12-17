import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.MvPolynomial.MvpolyFinsetCoeff17
import Proofs.NumberField.NumberFieldMvpolyFinsetEq6

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

namespace AuxNs2042

open AuxNs4918

lemma aux_decl_21 (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, aux_sym_5460 q' ≤ aux_sym_5460 q * N.factorial) ∧
      ∀ b : Fin n → aux_sym_7787, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ aux_sym_5438 b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq aux_sym_8921
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, aux_sym_5460 q' ≤ aux_sym_5460 q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → aux_sym_7787, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ aux_sym_5438 b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := mvpoly_lem_282 q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [MvpolyFinsetNs2.mvpoly_eq_lem_183, MvpolyFinsetNs2.mvpoly_eq_lem_183, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((MvpolyFinsetNs2.mvpoly_le_lem_120 i q).trans (Nat.mul_le_mul_left _ aux_sym_8921.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
    by_cases hg : aux_sym_5438 b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := coeff_eq_of_mvpoly_lem_5 q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end AuxNs2042

theorem aux_sym_9396 : AuxNs2042 :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    AuxNs2042.aux_decl_21 (aux_sym_5460 q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end aux_sym_5167.aux_sym_7037
