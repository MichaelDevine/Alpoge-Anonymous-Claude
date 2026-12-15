module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toCoreArithmeticNs170.Sub ι}

theorem core_arithmetic_eq_lem_23622 (h : a ≤ A) (B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  have e1 : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [M.matrix_linear_le_lem_34 (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.matrix_linear_eq_lem_12718 A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  have e2 : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.core_arithmetic_eq_lem_5254]
    refine M.matrix_linear_le_lem_34 ?_
    rw [inf_eq_right.2 (inf_le_inf_right B h), inf_comm, ← inf_assoc, inf_eq_left.2 h]
  rw [M.rel_add le_sup_left hm, e1, e2]

theorem core_arithmetic_eq_lem_17832 (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.core_arithmetic_eq_lem_23622 h B, M.core_arithmetic_eq_lem_23622 h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end CoreArithmeticNs3730

end PlacedTensorLiouville
