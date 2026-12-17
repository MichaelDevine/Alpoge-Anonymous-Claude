import Proofs.MvPolynomial.MvpolyComplexEval9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_10278.U
open W (auxDef_194 aux_sym_8415)
open MvPolynomial (eval) in
def AuxNs2979 : Prop := ∀ g, aux_sym_4729.aux_sym_10314.AuxNs1460 (aux_sym_4729.aux_sym_10314.aux_sym_326 56) (aux_sym_4729.aux_sym_10314.aux_sym_10453 g) fun M => ∀ (D : AuxStruct54) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q →
  aux_sym_4578 D 1 τ p b 𝒥 → aux_sym_8984 g M b → AuxNs5727 D Γ Y → AuxNs163 D 1 τ (fun _ => Γ) D.X d → let z := fun y => aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y)
  mvpolyComplexNhdsDef D.X z (W.aux_decl_190 D) ∧ ∀ k f, aux_sym_4509 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem AuxNs2979.aux_sym_6542 : AuxNs2979  → mvpolyComplexEvalDef_40  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2979.coe : Coe (AuxNs2979 ) (mvpolyComplexEvalDef_40 ) := ⟨AuxNs2979.aux_sym_6542⟩
end aux_sym_6671.aux_sym_10278.U
