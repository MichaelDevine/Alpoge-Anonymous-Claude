module
public import Proofs.NumberField.NumberFieldValuationDerivation2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs6660
open aux_sym_5167.AuxNs416

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem sum_eq_of_derivation_lem_6 (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem sum_eq_of_derivation_lem_34 {τ : Fin n → K} {aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • aux_sym_1508 j := by
  have key : ∀ a, aux_sym_1508.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← aux_sym_1508.sum_repr D]
    rw [sum_eq_of_derivation_lem_6]
    simp [aux_sym_2511]
  conv_lhs => rw [← aux_sym_1508.sum_repr D]
  simp_rw [key]

theorem matrix_det_eq_of_derivation_lem_18 {τ : Fin n → K} {aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    aux_sym_211 d u = aux_sym_211 (fun j => aux_sym_1508 j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold aux_sym_211
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, sum_eq_of_derivation_lem_34 aux_sym_2511 (d l), sum_eq_of_derivation_lem_6]
  simp only [Matrix.of_apply, mul_comm]

theorem matrix_det_eq_of_derivation_lem_13 {τ : Fin n → K} {aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    aux_sym_211 (fun j => aux_sym_1508 j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← matrix_det_eq_of_derivation_lem_18 aux_sym_2511 d y]
  unfold aux_sym_211
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem matrix_det_eq_of_derivation_lem_15 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = aux_sym_211 δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end aux_sym_5167.AuxNs416.AuxNs6660
