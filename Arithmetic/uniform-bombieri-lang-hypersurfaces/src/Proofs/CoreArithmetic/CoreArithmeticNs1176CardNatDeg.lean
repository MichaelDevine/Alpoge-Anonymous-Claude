module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176Prod144
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticIff
public import Proofs.MatrixLinear.CoreArithmeticNs1176MatrixLinearNe
public import Proofs.CoreArithmetic.ModularFormMatrixMem76

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem card_nat_deg_eq_lem_18 (m : ℕ) (τ : ℍ) : (prodDef_144 m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem card_nat_deg_eq_lem_8 (m : ℕ) (τ : ℍ) :
    (prodDef_144 m τ).natDegree = (coreArithmeticDef_1772 m).card := by
  rw [prodDef_144, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem core_arithmetic_eq_lem_5024 (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    prodDef_144 m (γ • τ) = prodDef_144 m τ := by
  obtain ⟨e, he⟩ := matrix_linear_eq_lem_14094 m γ
  rw [prodDef_144, prodDef_144, ← Finset.prod_coe_sort (coreArithmeticDef_1772 m),
    ← Finset.prod_coe_sort (coreArithmeticDef_1772 m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, matrix_mem_lem_76]

end CoreArithmeticNs1176
