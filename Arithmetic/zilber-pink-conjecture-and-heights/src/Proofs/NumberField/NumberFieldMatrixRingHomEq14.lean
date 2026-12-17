module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249


namespace NumberFieldMatrixNs5

theorem eq_of_number_field_matrix_lem_2 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    matrixDef_116 ω ι κ' * aux_sym_9362 (aux_sym_7243 P) (aux_decl_305 ω t) = t.map ι * matrixDef_116 ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : aux_sym_7243 P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, matrixDef_116, aux_sym_9362, Matrix.map_apply, aux_decl_305, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end NumberFieldMatrixNs5

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem le_of_matrix_lem_184 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : aux_sym_6979.W.M.Sub κ) :
    (aux_sym_6979.ringHomDef_154 ω ι S).map (t.map ι) ≤ aux_sym_6979.ringHomDef_154 ω ι (S.map (toF t)) := by
  have h_step_23599 := (A.aux_sym_8319 P (aux_decl_305 ω t) (aux_sym_6979.e κ S)).1
  have hF : aux_decl_305 b (toF t) = aux_sym_9362 ℚ (aux_decl_305 ω t) := eq_of_matrix_lem_641 ω b hb t
  unfold AuxNs3692.ringHomDef_154
  rw [aux_sym_6979.e_map, hF, AuxStruct26.Sub.aux_eq_lem_195, ← NumberFieldMatrixNs5.eq_of_number_field_matrix_lem_2, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ h_step_23599

end AuxNs3692

end aux_sym_9833.Field
