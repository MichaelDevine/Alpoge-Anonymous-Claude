import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2651
open aux_sym_6463.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exp_iff_lem {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {x : F} (hx : x ∈ aux_sym_2217 D) :
    x ∉ aux_sym_2217 (D - aux_sym_283 P) ↔ P.1 x = WithZero.exp (D P) := ⟨exp_eq_lem_103 hx, of_exp_lem_9⟩

theorem aux_lem_3158 {P : aux_sym_360 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.aux_sym_61 x = -n := eq_of_exp_lem_5 h

theorem ne_zero_of_exp_lem_2 {P : aux_sym_360 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem aux_eq_lem_10546 {P : aux_sym_360 k F} {x y : F} (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) : P.aux_sym_61 (y / x) = P.aux_sym_61 y - P.aux_sym_61 x := by
  rw [div_eq_mul_inv, P.aux_lem_136 aux_sym_3129 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.aux_eq_lem_11419]; ring

variable [IsAlgClosed k] [aux_sym_6047 k F]

theorem eq_of_exp_lem_3 {D : aux_sym_4569 k F} {x y : F} (hx : x ∈ aux_sym_2217 D) (hy : y ∈ aux_sym_2217 D) (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (aux_sym_3308 k (y / x))⁻ = aux_sym_3308 k x + D := by
  ext P
  have ex := (aux_iff_lem_1910 x0).1 hx P
  have aux_sym_5223 := (aux_iff_lem_1910 aux_sym_3129).1 hy P
  have e : P.aux_sym_61 (y / x) = P.aux_sym_61 y - P.aux_sym_61 x := by
    rw [div_eq_mul_inv, P.aux_lem_136 aux_sym_3129 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.aux_eq_lem_11419]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, aux_eq_lem_1001, aux_eq_lem_1001, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [aux_lem_3158 h]; omega
  · rw [aux_lem_3158 h]; omega

end aux_sym_5167.AuxNs99.AuxNs2651
