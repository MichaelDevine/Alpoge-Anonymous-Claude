import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem submodule_iff_lem_80 {n : ℕ} (L : MatrixMatrixSumStruct n) {R : Type} [Field R] (U : Submodule R (IsPolynomialRingsEqPred490 n R)) :
    ∃ N : Submodule R (IsPolynomialRingsEqPred490 n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (matrix_linear_eq_lem_128 z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem finrank_submodule_eq_lem_36 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : F.ArtinGaloisNs2432 := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artinGaloisDef_50 hc co h.1 a.1
    obtain ⟨N, WittSubspaceWeightNs10, N2⟩ := submodule_iff_lem_80 D.L (matrixLinearDef_666 U)
    have s := matrix_linear_iff_lem_510 h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((polynomial_rings_eq_lem_4406 N WittSubspaceWeightNs10 (WittSubspaceWeightNs10 y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (matrix_linear_mem_of_submodule_lem_232 a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910 b, mulVec_neg, matrix_linear_eq_lem_10982 h.1 mvpoly_poly_eq_lem_1986, neg_neg] at k
    exact (polynomial_rings_eq_lem_4406 _ (matrix_linear_iff_lem_510 h.2.1) s).2 k
  obtain ⟨N, WittSubspaceWeightNs10, N2⟩ := submodule_iff_lem_80 D.L U
  have M := matrix_linear_eq_lem_13516 h.1
  have m : D.submoduleDef_14 y ≤ N := sInf_le ⟨WittSubspaceWeightNs10, matrix_linear_iff_lem_1258.2 fun φ => (N2 _).2 fun x a => submodule_mem_lem_92 φ y x ▸ matrix_linear_iff_lem_1258.1 (h.2.2 x a) φ⟩
  have A : D.ConvexMeasureNs1540 (U ⊔ D.submoduleDef_14 y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', core_arithmetic_le_lem_5742, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, matrix_linear_mem_lem_1776, z', matrix_linear_ne_zero_lem_38, rfl⟩ := Submodule.mem_sup.1 b
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, matrix_eq_lem_1910 x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z matrix_linear_mem_lem_1776) (neg_mem ((N2 _).1 (m matrix_linear_ne_zero_lem_38) x x1)))
      ((N2 _).1 (m core_arithmetic_le_lem_5742) z matrix_linear_mem_lem_1776)) (M.2.1 x' core_arithmetic_le_lem_5742 z' matrix_linear_ne_zero_lem_38), matrix_linear_iff_lem_238.2 le_sup_right M.2.2⟩
  have I := matrix_linear_mem_lem_2098 h (abelian_heights_eq_lem_404 M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (matrixLinearDef_666 U ⊓ D.pp y) (matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← submodule_eq_lem_226, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (matrix_linear_iff_lem_238.2 (le_sup_left (b := D.submoduleDef_14 y))))
    (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 le_sup_right))) fun w a => ?_, finrank_eq_lem_152 (abelian_heights_eq_lem_404 A), finrank_eq_lem_152 I,
    finrank_eq_lem_152 h, finrank_eq_lem_152 (abelian_heights_eq_lem_404 M), ← (core_arithmetic_le_lem_6338 D _ y I).2.2.2.2.2.2.1, PolynomialRingsNs280.slice, submodule_iff_lem_50, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold PolynomialRingsNs280.sd PolynomialRingsNs280.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_eq_lem_5590.le a.1)
  rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 u u1), _, rfl⟩
    ⟨matrix_linear_mem_of_submodule_lem_232 (abelian_heights_eq_lem_404 M).2.2 _ (matrix_linear_mem_of_submodule_lem_232 (abelian_heights_eq_lem_404 M).2.2 v v1), _, rfl⟩

end PureShimura.L
