import Proofs.Computability.ComputableFinsetSum
import Proofs.NumberField.NumberFieldMvpolyMatrix7

namespace AuxNs4304

open AuxNs2565 AuxNs2315

def aux_decl_718 (e : ℕ → ℕ) (g : ℕ) : ℕ := auxDef_8698 e g * auxDef_8533 g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem aux_lem_14773 (e : ℕ → ℕ) (g : ℕ) : auxDef_8533 g ∣ aux_decl_718 e g := dvd_mul_left _ _

theorem aux_lem_26885 (h : AuxNs2475 e C) :
    auxDef_7746 (aux_decl_718 e) fun g => finsetSumDef_161 e C g (aux_decl_718 e g) := fun g =>
  have z : aux_decl_718 e g ≠ 0 :=
    mul_ne_zero (aux_ne_zero_lem_834 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((aux_lem_4477 g).mul_right _).mul_right _, aux_lem_24266 h z (dvd_mul_right _ _)⟩

theorem computable_lem_569 (he : Computable e) : Computable (aux_decl_718 e) := by
  have h : Computable fun g => auxDef_10764 g 2 := computable_lem_690.comp .id (.const 2)
  have h' : Computable auxDef_8533 := by
    unfold auxDef_8533
    exact aux_sym_9224.aux_sym_7783.mul (.const 2) (aux_sym_9224.aux_sym_7783.aux_decl_18 (aux_sym_9224.aux_sym_7783.mul (by fun_prop) h))
  unfold aux_decl_718
  exact aux_sym_9224.aux_sym_7783.mul (computable_lem_342 he) h'

theorem computable_lem_395 (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => finsetSumDef_161 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => auxDef_8119 e x.1 := (computable_lem_377 he).comp .fst
  have h₂ : Computable fun g => auxDef_629 (auxDef_3319 g (M g) (4 * (g + 1).factorial)) :=
    computable_lem_870.comp (computable_lem_487 .id hM (by fun_prop))
  exact aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul h₁ (aux_sym_9224.aux_sym_7783.add (h₂.comp .fst) (.const 1))) .snd)
    (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem computable_exists_lem (h : computableDef_110) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ auxDef_7746 M C' ∧ ∀ g, auxDef_8533 g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, computable_lem_569 he, computable_lem_395 he hC (computable_lem_569 he), aux_lem_26885 h,
    aux_lem_14773 e⟩

end AuxNs4304
