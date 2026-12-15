import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.PolynomialRings.PolynomialRingsNs432MvpolyPolySupp
import Proofs.PolynomialRings.WittSubspaceNs2MvpolyPolyCoeff

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2 Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace PolynomialRingsNs646

open PolynomialRingsNs1674

lemma ideal_exists_of_prime_lem (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, linear_recurrence_exists_of_abs_lem q' ≤ linear_recurrence_exists_of_abs_lem q * N.factorial) ∧
      ∀ b : Fin n → ArtinGaloisStruct462, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ deriv_sum_eq_lem_42 b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq IsPolyCoeffNatDegLePred6
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, linear_recurrence_exists_of_abs_lem q' ≤ linear_recurrence_exists_of_abs_lem q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → ArtinGaloisStruct462, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ deriv_sum_eq_lem_42 b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [PolynomialRingsNs432.mvpoly_poly_supp_mem_lem_90, PolynomialRingsNs432.mvpoly_poly_supp_mem_lem_90, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((PolynomialRingsNs432.mvpoly_poly_deriv_le_lem_8 i q).trans (Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
    by_cases hg : deriv_sum_eq_lem_42 b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := mvpoly_poly_coeff_eq_lem_12 q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end PolynomialRingsNs646

theorem polynomial_rings_eq_lem_6328 : PolynomialRingsNs646 :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    PolynomialRingsNs646.ideal_exists_of_prime_lem (linear_recurrence_exists_of_abs_lem q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end Arithmetic2.EffectiveForm
