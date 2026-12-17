module
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

private def aux_sym_8395 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma sum_of_matrix_complex_lem_7 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : aux_sym_10374 g N) :
    aux_sym_3667 N τ z c = ∑' n, aux_sym_8395 N τ z c n :=
  rfl

private lemma eq_of_complex_lem_152 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma complex_exp_of_matrix_lem_2 {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : aux_sym_10374 g N)
    (n : Fin g → ℤ) :
    aux_sym_8395 N τ (z + aux_sym_8733 τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        aux_sym_8395 N τ z c (n + p) := by
  set aux_sym_10198 : Fin g → ℂ := fun j => (p j : ℂ)
  set aux_sym_5202 : Fin g → ℂ := fun j => (q j : ℂ)
  set aux_sym_10119 : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = aux_sym_10119 + α := rfl
  have aux_sym_6589 : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = aux_sym_10119 + α + aux_sym_10198 := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, aux_sym_10119, α, aux_sym_10198]
    ring
  have hz : (fun j => (z + aux_sym_8733 τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ aux_sym_10198 + aux_sym_5202 := by
    funext j
    simp only [aux_sym_8733, Pi.add_apply, w, aux_sym_10198, aux_sym_5202]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = aux_sym_10119 ⬝ᵥ aux_sym_5202 := by
    simp [dotProduct, aux_sym_10119, aux_sym_5202]
  simp only [aux_sym_8395]
  rw [hu, aux_sym_6589, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [eq_of_complex_lem_152 hτ aux_sym_10198 aux_sym_10119, eq_of_complex_lem_152 hτ aux_sym_10198 α]
  ring

end aux_sym_5167.aux_sym_6953

public section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

theorem aux_lem_31008 : matrixComplexExpDef_31 := by
  intro g N τ z p q c hτ
  simp only [sum_of_matrix_complex_lem_7, complex_exp_of_matrix_lem_2 hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (aux_sym_8395 N τ z c)

end aux_sym_5167.aux_sym_6953

end
