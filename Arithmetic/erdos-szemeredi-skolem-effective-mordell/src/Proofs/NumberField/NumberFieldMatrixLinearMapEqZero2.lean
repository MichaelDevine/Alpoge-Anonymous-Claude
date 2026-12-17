import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe

open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

theorem aux_eq_zero_lem_1411 {N g : ℕ} (aux_sym_3759 : N ≠ 0) : {y : aux_sym_9092 (Fin g) ⧸ aux_sym_1701.AuxStruct291 (Fin g) | N • y = 0}.Finite ∧
    {y : aux_sym_9092 (Fin g) ⧸ aux_sym_1701.AuxStruct291 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : aux_sym_9092 (Fin g) ⧸ aux_sym_1701.AuxStruct291 (Fin g) | N • y = 0} ⊆
      Set.range fun b : aux_sym_6119 (Fin g) N => (aux_sym_9366 b : aux_sym_9092 (Fin g) ⧸ aux_sym_1701.AuxStruct291 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 aux_sym_3759 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end aux_sym_4240.aux_sym_7528

end
