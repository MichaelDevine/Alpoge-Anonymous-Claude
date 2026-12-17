import Proofs.NumberField.NumberFieldMvpolyMatrix27
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.Matrix.MatrixComplexDeriv5
import Proofs.MvPolynomial.MvpolyMatrixComplex55
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.NumberField.NumberFieldMatrixComplexEq

namespace AuxNs4304

open AuxNs2565 AuxNs2315

def auxDef_8698 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  aux_sym_5756 g * (aux_sym_327 e (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g)).factorial

def auxDef_8119 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  AuxNs6749.bound e (size (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g))

def finsetSumDef_161 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  auxDef_8119 e g * (auxDef_629 (auxDef_3319 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (auxDef_8119 e g), C n d

def auxDef_13883 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := finsetSumDef_161 e C g (auxDef_8698 e g) d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem aux_ne_zero_lem_817 (g : ℕ) : aux_sym_5756 g ≠ 0 := by
  unfold aux_sym_5756
  positivity

theorem aux_lem_4477 (g : ℕ) : 8 ∣ aux_sym_5756 g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem aux_ne_zero_lem_834 (e : ℕ → ℕ) (g : ℕ) : auxDef_8698 e g ≠ 0 :=
  mul_ne_zero (aux_ne_zero_lem_817 g) (Nat.factorial_ne_zero _)

theorem aux_lem_24266 (h : AuxNs2475 e C) {g M : ℕ} (hM : M ≠ 0) (hd : auxDef_8698 e g ∣ M) :
    AuxNs1855 g M (finsetSumDef_161 e C g M) :=
  finset_sum_mem_lem_29 h aux_lem_20555 aux_lem_23505 aux_lem_4284 (aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (aux_lem_4477 g)))
    ((matrix_complex_lem_24 g).aux_lem_25421 aux_lem_27458 aux_lem_17252 (aux_ne_zero_lem_817 g)) hM hd
    ((matrix_complex_lem_24 g).aux_lem_32612 aux_lem_27458 aux_lem_17252 aux_lem_12432 aux_lem_14184 aux_lem_2177 (by positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (aux_lem_4477 g)) ((dvd_mul_right _ _).trans hd))

theorem aux_lem_3245 (h : AuxNs2475 e C) : auxDef_7746 (auxDef_8698 e) (auxDef_13883 e C) := fun g =>
  ⟨aux_ne_zero_lem_834 e g, (aux_lem_4477 g).mul_right _, aux_lem_24266 h (aux_ne_zero_lem_834 e g) dvd_rfl⟩

theorem computable_lem_456 :
    Computable aux_sym_5756 ∧ Computable fun g => auxDef_10764 g (aux_sym_5756 g) :=
  have h : Computable aux_sym_5756 := by
    unfold aux_sym_5756
    fun_prop
  ⟨h, computable_lem_690.comp .id h⟩

theorem computable_lem_377 (he : Computable e) : Computable (auxDef_8119 e) := by
  have h := (AuxNs6749.computable_lem_816 he).comp
    ((computable_lem_437 computable_lem_690).2.comp (Computable.id.pair computable_lem_456.1))
  unfold auxDef_8119
  simpa only [id] using h

theorem computable_lem_342 (he : Computable e) : Computable (auxDef_8698 e) := by
  have ⟨h₁, h₂⟩ := computable_lem_456
  have h₃ := (computable_lem_437 computable_lem_690).1.comp (Computable.id.pair h₁)
  have h := aux_sym_9224.aux_sym_7783.mul h₁ (aux_sym_9224.aux_sym_7783.aux_decl_18 (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (computable_lem_377 he)
    (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul h₃ (aux_sym_9224.aux_sym_7783.pow h₁ (aux_sym_9224.aux_sym_7783.mul (.const 2) .id))) h₂)) h₂))
  unfold auxDef_8698 aux_sym_327
  simpa only [id, auxDef_8119] using h

theorem computable_lem_403 (he : Computable e) (hC : Computable₂ C) : Computable₂ (auxDef_13883 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => auxDef_8119 e x.1 := (computable_lem_377 he).comp .fst
  have h₂ : Computable fun g => auxDef_629 (auxDef_3319 g (auxDef_8698 e g) (4 * (g + 1).factorial)) :=
    computable_lem_870.comp (computable_lem_487 .id (computable_lem_342 he) (by fun_prop))
  exact aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul h₁ (aux_sym_9224.aux_sym_7783.add (h₂.comp .fst) (.const 1))) .snd)
    (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end AuxNs4304
