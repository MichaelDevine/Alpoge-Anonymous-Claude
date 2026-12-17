import Proofs.MvPolynomial.MvpolySubmoduleAlgHom8
import Proofs.WittVector.WittMvpolyRingHom50

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

theorem ne_zero_of_prime_lem_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxStruct24 r) :
    auxDef_8307 p K r m y ≠ 0 := by
  have aux_sym_6589 : (aux_sym_3790 p (auxDef_994 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) :=
    AuxNs5079.coeff_lem_88 (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m))
  have hx : auxDef_8307 p K r m y = (aux_sym_3790 p (auxDef_994 r m) K y).coeff 0 ^ p ^ (auxDef_994 r m y - 1) := by
    simp only [auxDef_8307, aux_sym_2528, aeval_X]
  rw [hx, aux_sym_6589]
  exact pow_ne_zero _ (X_ne_zero _)

theorem aux_lem_22824 : primeDef_74 := by
  intro p _ r m g aux_sym_3628 h_step_37751 h
  have h0 : (auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_decl_274 * auxDef_8307 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m AuxStruct24.aux_sym_246) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (ne_zero_of_prime_lem_7 p _ r m _) (ne_zero_of_prime_lem_7 p _ r m _))
  exact mul_left_cancel₀ h0 h

end aux_sym_5167.A
