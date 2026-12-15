module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1766
open ConvexMeasureNs826 CoreArithmeticNs170

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} (G : MatrixLinearNs1280 M ι)

theorem matrix_linear_eq_zero_lem_1066 : G.card_abs_prod_le_lem ∅ = 0 := by simp [MatrixLinearNs1280.card_abs_prod_le_lem]

theorem matrix_linear_eq_zero_lem_148 {s : Set ι} {i : ι} (h : i ∈ s) : G.card_abs_prod_le_lem s * G.π i = G.π i := by
  rw [← G.supp_eq_lem_60, G.matrix_linear_lt_lem_34, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem matrix_linear_eq_zero_lem_1230 {s : Set ι} {i : ι} (h : i ∉ s) : G.card_abs_prod_le_lem s * G.π i = 0 := by
  rw [← G.supp_eq_lem_60, G.matrix_linear_lt_lem_34, Set.inter_singleton_eq_empty.2 h, matrix_linear_eq_zero_lem_1066 G]

theorem matrix_linear_eq_lem_8632 {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.card_abs_prod_le_lem s = g * G.card_abs_prod_le_lem s := by
  simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem matrix_linear_eq_zero_lem_1618 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.disjoint_eq_lem_24, matrix_linear_eq_lem_8632 G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem matrix_linear_mem_lem_2028 (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem matrix_linear_eq_zero_lem_400 (hs : ∀ i ∈ s, φ i ∈ s') : G.card_abs_prod_le_lem s' * f * G.card_abs_prod_le_lem s = f * G.card_abs_prod_le_lem s :=
  matrix_linear_eq_lem_8632 G fun i hi => by rw [mul_assoc, h, ← mul_assoc, matrix_linear_eq_zero_lem_148 G (hs i hi)]

theorem matrix_linear_eq_zero_lem_10 (hs : ∀ i ∈ s, φ i ∉ s') : G.card_abs_prod_le_lem s' * f * G.card_abs_prod_le_lem s = 0 := by
  rw [matrix_linear_eq_lem_8632 G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, matrix_linear_eq_zero_lem_1230 G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem matrix_linear_le_of_prime_supp_lem (hs : ∀ i ∈ s, φ i ∈ s') : (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ G.core_arithmetic_prop_lem_12 s' :=
  (G.matrix_linear_le_lem_1646 (matrix_linear_mem_lem_2028 G h) s).trans (G.matrix_linear_eq_zero_lem_30 fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def submoduleDef_12 (A B : M.Sub Unit) : Submodule K M.toCoreArithmeticNs170.matrixLinearDef_1282 where
  carrier := {f | A.matrixLinearDef_58 f ≤ B}
  add_mem' {f g} hf hg := (Sub.submodule_matrix_le_lem_6 f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.matrix_linear_le_lem_1668 A).trans_le bot_le
  smul_mem' c f hf := (Sub.core_arithmetic_le_lem_1816 c f A).trans hf

def wittPrimeDef_2 (e' e : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Submodule K M.toCoreArithmeticNs170.matrixLinearDef_1282 where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem matrix_linear_iff_lem_534 {e' e f : M.toCoreArithmeticNs170.matrixLinearDef_1282} : f ∈ wittPrimeDef_2 e' e ↔ e' * f * e = 0 := .rfl

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1766
