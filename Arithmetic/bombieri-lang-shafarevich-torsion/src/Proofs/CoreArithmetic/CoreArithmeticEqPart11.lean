import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.MatrixLinearNs920MatrixLinearNs2108
set_option autoImplicit false

open Matrix CanonicalHeights.P.MatrixLinearNs920 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_16508 (mvpoly_poly_deriv_eq_lem_24 : CanonicalHeights.FinrankSubmoduleStruct2) : CanonicalHeights.MatrixLinearStruct84 := by
  intro ι κ T _ _ _ x y L L' e e' p S artinGaloisDef_132 ideal_norm_ideal_iff_lem h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine mvpoly_poly_deriv_eq_lem_24 T U {a | p ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 e (x a)) (prod_eq_lem_2 e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, schemes_curves_eq_lem_2 L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, schemes_curves_eq_lem_2 L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact sum_eq_lem_32 U p (fun l a => schemes_curves_eq_lem_2 L (x a) (x b) (l, q.1)) (fun l a => schemes_curves_eq_lem_2 L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (finrank_submodule_card_exists_lem e _ fun s => convexMeasureDef_116 x (L (w.1 s, q.1)) (prod_eq_lem_2 2 (x b))) _
        (finrank_submodule_card_exists_lem e' _ fun s => convexMeasureDef_116 y (L' (w.2 s, q.2)) (prod_eq_lem_2 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := artinGaloisDef_132.add a b
    obtain ⟨c', h_ne_zero_hyp_170, hc'⟩ := ideal_norm_ideal_iff_lem.add a b
    have e1 : ∀ l i, schemes_curves_eq_lem_2 L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, schemes_curves_eq_lem_2 L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, schemes_curves_eq_lem_2 L (x a) (x b) (w.1 s, q.1)) * ∏ s, schemes_curves_eq_lem_2 L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 e (x (a + b))) (prod_eq_lem_2 e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (artinGaloisDef_132.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (ideal_norm_ideal_iff_lem.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero h_ne_zero_hyp_170 hj)))
