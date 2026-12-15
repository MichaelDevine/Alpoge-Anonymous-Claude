module
public import Proofs.CoreArithmetic.Subspace2Poly136

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Polynomial

private theorem coeff_abs_le_of_nat_deg_lem_16 {k : ℕ} {P : ℤ[X]} (hk : P.natDegree ≤ k)
    (j : ℕ) : |(P.coeff j : ℝ)| ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure j (P.map (Int.castRingHom ℂ))
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at h1
  have h2 : (((P.map (Int.castRingHom ℂ)).natDegree.choose j : ℕ) : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (natDegree_map_le.trans hk))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (mahlerMeasure_nonneg _))

theorem combinatorics_graph_eq_lem_4142 : IsPolyNatDegNeZeroPred := by
  intro k P hP hk
  refine ⟨one_le_mahlerMeasure_of_ne_zero hP, ?_⟩
  unfold absDef_380 mvpolyPolyDef_92
  exact ciSup_le fun j => coeff_abs_le_of_nat_deg_lem_16 hk j

end Arithmetic2.Roth.Subspace2
