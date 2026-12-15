import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.MatrixLinear.ValIff160
set_option autoImplicit false

namespace MatrixLinearNs2160.Val
open IntermediateField ArtinGaloisNs3042 Submodule Function Finset
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
theorem prod_eq_lem_308 (D : Fin n → Derivation k L L) (u : Fin n → L) : IsInfPlaceFinPlaceExistsPred4 D u = matrix_det_prod_eq_lem_42 D u :=
  (Matrix.det_transpose _).symm
theorem prod_eq_lem_22 [CharZero k] {y z : Fin n → L} (c : SchemesCurvesNs954 k D y) (h : ∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) :
    matrix_det_prod_eq_lem_42 D z = (∏ j, z j)⁻¹ := by
  have e : ∀ a j, j ≤ a → D a (z j) = if a = j then 1 else 0 := fun a j l => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (artin_galois_mem_lem_154 (D a) _ ⊤ (Set.subset_univ _) ⊥ (Set.forall_mem_image.2 fun m u => (c.dual a m).trans (if_neg (u.trans_le l).ne'))
      trivial (h j).2))).symm.trans (c.dual a j)
  rw [← prod_eq_lem_308, IsInfPlaceFinPlaceExistsPred4, Matrix.det_of_upperTriangular fun a j l => by rw [Matrix.of_apply, e a j l.le, if_neg (show a ≠ j from l.ne'), zero_div], ← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by rw [Matrix.of_apply, e j j le_rfl, if_pos rfl, one_div]

theorem core_arithmetic_eq_lem_236 (polynomial_rings_prop_of_mvpoly_poly_lem_814 : IsValProdExistsPred2) : IsCompactNormExistsPred := fun k L _ _ _ _ _ n D y cr E A r l l' l'' g s s' b hy hg hs hs' hb PolynomialRingsNs498 s0 reg w => by
  simp only [prod_eq_lem_308]
  refine matrix_linear_prop_lem_120 cr.tb cr.dual hy hg hs hs' hb PolynomialRingsNs498 s0 (fun a x m => ?_) (fun j O o ne => ?_) w
  · obtain ⟨x, e⟩ := mem_one.1 (artin_galois_mem_lem_154 (D a) _ E (Set.range_subset_iff.2 hy) 1 (Set.forall_mem_range.2 fun i =>
      mem_one.2 ⟨if a = i then 1 else 0, by rw [cr.dual]; split_ifs <;> rfl⟩) m (cr.tb.isAlgebraic_field.1 x))
    exact e ▸ x.2
  obtain ⟨z, hz, lt⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_814 k L n D y cr _ A l s PolynomialRingsNs498 (reg j) O o ne
  refine ⟨z, (prod_eq_lem_22 cr hz).trans_ne (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => (hz j).1)), ?_⟩
  rw [prod_eq_lem_22 cr hz, div_inv_eq_mul]
  exact lt

end
end MatrixLinearNs2160.Val
