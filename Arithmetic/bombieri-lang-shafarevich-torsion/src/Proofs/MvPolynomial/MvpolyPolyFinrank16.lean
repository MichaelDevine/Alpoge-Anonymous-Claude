import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq7
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq
set_option autoImplicit false

namespace aux_sym_7646.B
open MvPolynomial Module

theorem aux_lem_17673 : AlgHomStruct → auxDef_10629 → AuxNs1254 → ringHomSubringAevalDef → numberFieldMvpolyFinrankDef_116 := by
  intro o aux_sym_8265 hy aux_sym_6682 N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw aux_sym_5889 tr aux_sym_3724
  obtain ⟨t, χ, t1, t2, aux_sym_9222⟩ := hy n p _ R' _ tr aux_sym_3724
  obtain ⟨T, aux_sym_3610, hT⟩ := aux_sym_6682 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) aux_sym_5889 t1 aux_sym_9222
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := aux_sym_3610.to_subtype
  obtain ⟨v, aux_sym_6589⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.aux_sym_10485 K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.aux_sym_7981 p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, aux_sym_4469, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, aux_sym_7858, aux_sym_755⟩ := AuxNs760.aux_lem_28350 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => aux_sym_4469 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, aux_sym_6083⟩, up⟩ := (aux_sym_8265 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have aux_sym_8244 := (up R₂ j g2 aux_sym_6083).1
  have aux_sym_6595 : aux_sym_10091 ψ (aux_sym_10091 μ G) = aux_sym_10091 (algebraMap F L) (aux_sym_347 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have aux_sym_8197 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) aux_sym_7858)
  obtain ⟨t', aux_sym_8407, aux_sym_6691⟩ := hT A (aux_sym_10091 μ G) (map ν χ) L R₂ ψ _ (fun z m => aux_sym_4469 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) aux_sym_8197 (aux_sym_6595.symm ▸ aux_sym_8244)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), aux_sym_8244, aux_sym_8407,
    ne_zero_iff.2 ⟨β, ?_⟩, aux_sym_6691, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← aux_sym_8197, coeff_map] at aux_sym_6589
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, aux_sym_4469 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext aux_sym_6589)).trans (map_one ψ)))
  rw [map_map, aux_sym_755, coeff_map]
  by_cases a : α ∈ χ.support
  · exact aux_sym_4033.AuxNs5525.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.fld_2969 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (aux_sym_4033.AuxNs5525.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact aux_sym_4033.AuxNs5525.up aux_sym_4033.AuxNs5525.aux_sym_256 (aux_sym_4033.AuxNs5525.aux_sym_62 H1 (by omega))

end aux_sym_7646.B
