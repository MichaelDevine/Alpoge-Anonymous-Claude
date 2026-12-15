import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem matrix_linear_eq_lem_3690 : IsMatrixLinearEqPred68 := by
  intro PolynomialRingsNs712 K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.val_fld_3990 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, AbelianHeightsStateNs.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (artin_galois_iff_lem_136 cl).2 fun P =>
      P.sum_mem_lem_1812 (le_of_eq (by simp; ring)) (P.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((artin_galois_iff_lem_136 cl).1 hq P) ((artin_galois_iff_lem_136 cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [AbelianHeightsStateNs.ν, AbelianHeightsStateNs.ν, AbelianHeightsStateNs.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [ComplexAnalyticNs64.val_le_lem_110, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.val_le_lem_110 C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.val_le_lem_110 C.X n' i q') hi)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
