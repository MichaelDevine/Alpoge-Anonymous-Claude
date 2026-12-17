import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.NumberField.NumberFieldMatrixLinearMapEq6
import Proofs.Scheme.SchemeMvpolyPolyLe

open AuxNs1944 AuxNs372 AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}
variable {l : ℕ}

theorem prod_eq_of_matrix_linear_map_lem_2 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n'} {N : ℕ} (h : AuxNs199 Ω Ω' φ N)
    (h_step_54887 : aux_sym_4990 Ω) (h_step_27742 : aux_sym_4990 Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (aux_sym_152 a) = aux_sym_152 (φ i a)) ∧
      ∀ F, aux_sym_8435 Ω' 1 F → aux_sym_8435 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, aux_sym_79 1 (aux_sym_152 (φ i w)) F = F) →
        aux_sym_79 1 (aux_sym_152 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => eq_of_linear_map_lem_2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => aux_lem_32952.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, aux_eq_lem_2617]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨aux_sym_8435.aux_decl_100 h_step_54887 (l := fun _ => 1) (fun _ => h_step_27742)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => aux_lem_32952.induction_on
      (p := fun x => aux_sym_5201 Ω' (T i x) = A i *ᵥ aux_sym_5201 Ω x) x
      (isClosed_eq (by unfold AuxNs2092.K.aux_sym_5201 aux_sym_822; fun_prop) (by unfold AuxNs2092.K.aux_sym_5201 aux_sym_822; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [AuxNs2092.K.aux_sym_79, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end aux_sym_4240.aux_sym_7528

end
