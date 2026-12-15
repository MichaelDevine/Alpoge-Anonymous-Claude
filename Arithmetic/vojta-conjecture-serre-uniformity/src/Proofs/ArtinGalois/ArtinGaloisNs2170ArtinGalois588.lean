module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart3
public import Proofs.ArtinGalois.VCoeffLe152
public import Proofs.MatrixLinear.VMatrixLinearEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
def artinGaloisDef_588 (x : F) : ArtinGaloisNs82 k k⟮x⟯ k F := ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

theorem artin_galois_prop_lem_1954 : CoreArithmeticNs2252 k k⟮x⟯ := by
  refine CoreArithmeticNs2252.core_arithmetic_prop_lem_12 _ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_mem_lem_46 : IsDerivCoeffExistsPred2 k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have mvpoly_poly_coeff_eq_lem_106 : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [mvpoly_poly_coeff_eq_lem_106]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end ArtinGaloisNs2170
