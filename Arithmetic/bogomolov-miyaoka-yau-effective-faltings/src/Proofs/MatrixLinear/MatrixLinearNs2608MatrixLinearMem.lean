import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem matrix_linear_mem_lem_1968 : IsMatrixLinearEqPred378 := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : matrixDef_200 k E, P.suppSumProdDef 0 (q.1 * γ P) := fun P h q => by
    simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((cl.val_fld_2362 _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : matrixDef_200 k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.artin_galois_mem_lem_22 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.val_eq_of_prime_spectrum_ideal_lem cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : SchemesCurvesNs8.deg_ne_lem (E - ∑ x ∈ Z, Finsupp.single x 1) = E.deg_ne_lem - Z.card := by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.deg_ne_lem.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.val_fld_3990 k F E
  have := cl.val_fld_3990 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (matrixDef_200 k E).subtype ≤
      matrixDef_200 k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.val_fld_2362 _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, sum_mem_lem_34]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.matrix_linear_iff_lem_4 cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.matrix_linear_iff_lem_570 (mul_ne_zero q0 (hγ P h).1), cl.val_eq_lem_308 k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.nat_deg_exists_lem q.1
      omega
    · simpa using (cl.val_fld_2362 _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have matrix_linear_eq_lem_9940 := cl.val_fld_3828 k F E (by omega)
  have matrix_linear_eq_lem_662 := cl.val_fld_3828 k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have matrix_linear_eq_lem_8308 := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at matrix_linear_eq_lem_8308 ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
