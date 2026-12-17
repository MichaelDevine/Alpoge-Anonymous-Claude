module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom43

public section

noncomputable section

namespace AuxNs3019

open Finset Filter Topology

variable {n : ℕ}

private lemma aux_eq_lem_13808 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma le_of_mvpoly_lem_172 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvpolyEvalDef_3 F q ≤ q ^ n := by
  unfold mvpolyEvalDef_3
  rw [← aux_eq_lem_13808 q]
  exact card_filter_le _ _

private lemma le_of_mvpoly_lem_41 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    mvpolyDef_12 F k p ≤ 1 := by
  unfold mvpolyDef_12
  have : 0 ≤ (mvpolyEvalDef_3 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma le_of_mvpoly_prime_lem (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ mvpolyDef_12 F k p := by
  unfold mvpolyDef_12
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvpolyEvalDef_3 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := le_of_mvpoly_lem_172 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma aux_sym_2560 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ mvpolyPrimeProdDef F k z :=
  prod_nonneg fun _ hp => le_of_mvpoly_prime_lem F k (mem_filter.1 hp).2

private lemma le_of_mvpoly_lem_150 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    mvpolyPrimeProdDef F k (z + 1) ≤ mvpolyPrimeProdDef F k z := by
  unfold mvpolyPrimeProdDef
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (aux_sym_2560 F k z)
      (le_of_mvpoly_lem_41 F k _)
  · exact le_rfl

theorem aux_lem_4238 : mvpolyTendstoNhdsDef := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (le_of_mvpoly_lem_150 F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact aux_sym_2560 F k z⟩

end AuxNs3019
