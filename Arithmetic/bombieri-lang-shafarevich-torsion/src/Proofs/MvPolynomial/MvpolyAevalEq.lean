module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem aeval_eq_of_mvpoly_lem_174 (w : ι → B) (P : MvPolynomial ι ℤ) :
    aux_sym_9076 c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_9076]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [aux_sym_9076]

private theorem aux_eq_lem_5193 (w : ι → B) (a : c) :
    aux_sym_9076 c w (X (Sum.inl a)) = X a := by
  simp [aux_sym_9076]

theorem aux_lem_18215 : auxDef_2661 := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [aeval_eq_of_mvpoly_lem_174, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, aux_eq_lem_5193, ← hP, mul_assoc]

end aux_sym_5167.aux_sym_6953.AuxNs3439
