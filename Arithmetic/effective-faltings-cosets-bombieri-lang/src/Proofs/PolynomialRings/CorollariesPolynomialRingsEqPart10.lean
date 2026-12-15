module
public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

public section

noncomputable section

namespace Corollaries

open Finset Filter Topology

variable {n : ℕ}

private lemma polynomial_rings_eq_lem_6190 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_200 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvpolyPolyAbsDef_4 F q ≤ q ^ n := by
  unfold mvpolyPolyAbsDef_4
  rw [← polynomial_rings_eq_lem_6190 q]
  exact card_filter_le _ _

private lemma polynomial_rings_le_of_mvpoly_poly_lem_40 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    mvpolyPolyMvpolyDef_12 F k p ≤ 1 := by
  unfold mvpolyPolyMvpolyDef_12
  have : 0 ≤ (mvpolyPolyAbsDef_4 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma polynomial_rings_le_of_mvpoly_poly_lem_134 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ mvpolyPolyMvpolyDef_12 F k p := by
  unfold mvpolyPolyMvpolyDef_12
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvpolyPolyAbsDef_4 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := polynomial_rings_le_of_mvpoly_poly_lem_200 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma polynomial_rings_le_of_mvpoly_poly_lem_30 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ mvpolyPolyPrimeDef_22 F k z :=
  prod_nonneg fun _ hp => polynomial_rings_le_of_mvpoly_poly_lem_134 F k (mem_filter.1 hp).2

private lemma polynomial_rings_le_of_mvpoly_poly_lem_166 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    mvpolyPolyPrimeDef_22 F k (z + 1) ≤ mvpolyPolyPrimeDef_22 F k z := by
  unfold mvpolyPolyPrimeDef_22
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (polynomial_rings_le_of_mvpoly_poly_lem_30 F k z)
      (polynomial_rings_le_of_mvpoly_poly_lem_40 F k _)
  · exact le_rfl

theorem polynomial_rings_eq_lem_888 : IsMvpolyPolyTendstoEqPred := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (polynomial_rings_le_of_mvpoly_poly_lem_166 F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact polynomial_rings_le_of_mvpoly_poly_lem_30 F k z⟩

end Corollaries
