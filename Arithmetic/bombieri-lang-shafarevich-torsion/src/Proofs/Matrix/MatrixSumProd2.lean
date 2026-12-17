import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.Submodule.FinrankSubmoduleFinset
set_option autoImplicit false

open Matrix aux_sym_3085.P.AuxNs2351 in
theorem aux_sym_3085.P.aux_sym_7120 (aux_sym_1457 : aux_sym_3085.auxDef_1838) : aux_sym_3085.cardDef_32 := by
  intro ι κ T _ _ _ x y L L' e e' p S aux_sym_822 aux_sym_1371 h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine aux_sym_1457 T U {a | p ⬝ᵥ aux_sym_4751 (aux_sym_176 e (x a)) (aux_sym_176 e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, aux_decl_3 L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, aux_decl_3 L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact aux_sym_198 U p (fun l a => aux_decl_3 L (x a) (x b) (l, q.1)) (fun l a => aux_decl_3 L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (prod_mem_lem_25 e _ fun s => aux_sym_1413 x (L (w.1 s, q.1)) (aux_sym_176 2 (x b))) _
        (prod_mem_lem_25 e' _ fun s => aux_sym_1413 y (L' (w.2 s, q.2)) (aux_sym_176 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := aux_sym_822.add a b
    obtain ⟨c', h_step_5013, hc'⟩ := aux_sym_1371.add a b
    have e1 : ∀ l i, aux_decl_3 L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, aux_decl_3 L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, aux_decl_3 L (x a) (x b) (w.1 s, q.1)) * ∏ s, aux_decl_3 L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ aux_sym_4751 (aux_sym_176 e (x (a + b))) (aux_sym_176 e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_822.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_1371.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero h_step_5013 hj)))
