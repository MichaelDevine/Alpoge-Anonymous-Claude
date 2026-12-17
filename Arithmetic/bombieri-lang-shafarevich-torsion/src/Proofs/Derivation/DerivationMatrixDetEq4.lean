import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.AuxNs3226

open aux_sym_5167.V.aux_sym_956

theorem matrix_det_eq_of_derivation_lem_9 {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    aux_sym_343 D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [aux_sym_343, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem sum_prod_eq_of_derivation_lem_8 {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : PluriFormInternal k K p m →ₗ[K] K)
    (aux_sym_398 : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : aux_decl_196 k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 k p (z a e) : PluriFormInternal k K p m)) :
    f = ∑ a, c a * ∏ e, aux_sym_343 D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [aux_decl_196, map_smul, map_sum, aux_sym_398, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [matrix_det_eq_of_derivation_lem_9, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end aux_sym_5167.AuxNs5216.AuxNs3226
