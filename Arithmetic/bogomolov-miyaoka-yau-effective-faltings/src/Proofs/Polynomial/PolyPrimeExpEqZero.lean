module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyDefs5
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq17
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K]

namespace AuxNs759
variable {M : AuxNs5611 p k K A} {E : α → A} {c : AuxNs759 M E} {P : aux_sym_360 k K}

theorem aux_eq_zero_lem_240 (c : AuxNs759 M E) : ∃ φ : M.Lift, φ.aux_decl_293 c.x = 0 :=
  M.aux_eq_zero_lem_1342 (d := aux_sym_1376 k (M.red c.x)) (by rw [aux_eq_lem_14274 c.aux_sym_4098]; exact one_ne_zero)

theorem aux_sym_8606.aux_exists_lem_2 (h : c.aux_sym_8606 P) : ∃ φ : M.Lift, M.AuxNs19 E P φ := by
  obtain ⟨φ, hφ⟩ := c.aux_eq_zero_lem_240
  exact ⟨φ, h.aux_lem_561 (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem aux_sym_8606.aux_eq_zero_lem_1697 (h : c.aux_sym_8606 P) : aux_sym_10661 k (M.red c.x) P = 0 := by
  rw [aux_eq_lem_946 c.aux_sym_4098]
  exact AuxNs6688.eq_zero_of_poly_lem_6 h (c.monic.map _) c.aux_lem_5454 c.aux_sym_5582

omit [CharP K p] in
theorem aux_sym_8606.exp_eq_lem_86 (hx : auxDef_12956 k M.aux_sym_363) (h : c.aux_sym_8606 P) :
    P.1 (aux_sym_1376 k M.aux_sym_363 (M.red c.x)) = WithZero.exp (aux_sym_10661 k M.aux_sym_363 P) := by
  have hf : aux_sym_1376 k M.aux_sym_363 (M.red c.x) ≠ 0 := (aux_iff_lem_1412 hx).1 c.aux_sym_4098
  have h1 := DFunLike.congr_fun (aux_eq_lem_2051 hx c.aux_sym_4098) P
  rw [Finsupp.add_apply, aux_eq_lem_1001, h.aux_eq_zero_lem_1697] at h1
  rw [aux_sym_360.aux_eq_lem_12141 P hf]
  congr 1
  omega

theorem aux_sym_8606.aux_lem_23916 (hx : auxDef_12956 k M.aux_sym_363) (h : c.aux_sym_8606 P) : M.expDef_55 E P :=
  ⟨c.x, h.aux_sym_6316, h.exp_eq_lem_86 hx⟩

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem of_poly_lem_98 (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G) * U) = n) (hn : P.1 n = 1) :
    c.aux_sym_8606 P := by
  have hy := le_of_poly_lem_2 P (c.monic.map _) c.aux_lem_5454 hx
  have hD := le_of_poly_lem_13 P hx hy (derivative (aux_decl_642 c.G))
  have hU := le_of_poly_lem_13 P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold aux_sym_8606 AuxNs6688
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end AuxNs759
end aux_sym_5167.aux_sym_3096
