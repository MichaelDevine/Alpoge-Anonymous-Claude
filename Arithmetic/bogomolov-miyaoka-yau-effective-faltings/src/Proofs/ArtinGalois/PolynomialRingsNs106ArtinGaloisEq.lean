import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

open IntermediateField in
theorem artin_galois_eq_lem_8298 : IsMatrixLinearEqPred360 := by
  intro cl hA k F _ _ _ hc X E _ _ i θ halg coeff_ne_zero_of_val_lem
  have := hc.val_fld_5046
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let _ : Algebra F E := i.toRingHom.toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : Algebra.IsAlgebraic F E := ⟨halg⟩
  obtain ⟨x, -, hfin⟩ := hc.prime_spectrum_abs_mem_lem
  let b := Module.finBasis k⟮x⟯ F
  let E₀ := adjoin F (insert (θ x) (Set.range fun l => θ (b l)))
  have : FiniteDimensional F E₀ := finiteDimensional_adjoin fun e _ => Algebra.IsIntegral.isIntegral e
  have := cl.val_fld_6360 k F E₀
  have mem : ∀ f, θ f ∈ E₀ := fun f => by
    rw [← b.sum_repr f, map_sum]
    refine sum_mem fun l _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact E₀.mul_mem ((adjoin_simple_le_iff (K := (E₀.restrictScalars k).comap θ)).2
      (subset_adjoin F _ (Set.mem_insert _ _)) (b.repr f l).2) (subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
  let val_fld_6330 : F →ₐ[k] E₀ := { θ.toRingHom.codRestrict E₀ mem with commutes' := fun c => Subtype.ext (θ.commutes c) }
  obtain ⟨y, hy⟩ := hA k F X E₀ (IsScalarTower.toAlgHom k F E₀) val_fld_6330 fun h =>
    coeff_ne_zero_of_val_lem (AlgHom.ext fun f => congrArg Subtype.val (DFunLike.congr_fun h f))
  refine ⟨y, fun d a a' hs hi hθ => ?_⟩
  obtain ⟨a₀, h₀, -⟩ := cl.val_fld_6060 F E₀ a
  obtain ⟨A, h₁, -⟩ := cl.val_fld_6060 E₀ E a₀
  obtain rfl : A = a' := (cl.val_fld_6060 F E a).unique (fun f => (h₁ (algebraMap F E₀ f)).trans (by rw [h₀]; rfl)) hi
  exact hy d a a₀ hs h₀ fun f => Subtype.ext ((h₁ (val_fld_6330 f)).symm.trans (hθ f))

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
