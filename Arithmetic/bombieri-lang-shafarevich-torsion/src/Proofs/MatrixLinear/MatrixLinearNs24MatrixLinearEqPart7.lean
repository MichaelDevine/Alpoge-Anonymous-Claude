module
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial MatrixLinearNs8

private lemma matrix_linear_eq_lem_7652 {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : IsSubmoduleLePred14 y {a} = y a := by
  simp [IsSubmoduleLePred14]

theorem matrix_linear_eq_lem_6246 : IsMvpolyPolyIdealEqZeroPred16 := by
  intro R K C _ _ _ _ _ 𝔞 x m hx core_arithmetic_eq_lem_15176 G hG h_ne_zero_hyp_1506
  obtain ⟨N', b, -, hb⟩ := core_arithmetic_eq_lem_15176 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J matrix_eq_zero_lem_168
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 matrix_eq_zero_lem_168
      obtain ⟨n, hn⟩ := hx.polynomial_rings_exists_lem_564 m G hG h_ne_zero_hyp_1506 a
      refine ⟨n, ?_⟩
      simp only [IsCardSumLtPred2, matrix_linear_eq_lem_7652, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [IsSubmoduleLePred14, IsCardSumLtPred2, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end Arithmetic2.AbelianHeights.MatrixLinearNs24
