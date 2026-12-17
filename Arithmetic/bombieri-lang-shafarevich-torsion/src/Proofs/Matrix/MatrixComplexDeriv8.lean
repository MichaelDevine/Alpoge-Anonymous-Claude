import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixRingHomComplex4
import Proofs.NumberField.NumberFieldMatrixDetNeZero
import Proofs.MvPolynomial.MvpolyLinearMapRingHomEq2
set_option autoImplicit false

open AuxNs2092.K

theorem aux_sym_3085.AuxNs4415.aux_decl_22 {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 W) : Continuous (aux_sym_317 4 W) := by
  have d : Differentiable ℂ (aux_sym_7047 4 W) := differentiableOn_univ.1
    (complex_of_matrix_deriv_lem_6 (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => aux_sym_8435.continuous_lem_6 (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => aux_sym_7047 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.aux_eq_lem_3278 4 a) b

theorem aux_sym_3085.P.aux_sym_8060 : aux_sym_3085.auxDef_2992 := by
  intro h e W c ε θ aux_sym_5355
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := aux_sym_3085.AuxNs4415.aux_sym_216 e (AddMonoidHom.mk' aux_sym_1701.aux_sym_152 aux_sym_9917.aux_eq_lem_12072) aux_sym_9917.aux_lem_32952 (aux_sym_3085.AuxNs4415.aux_decl_22 aux_sym_5355.sg) (aux_sym_2950.T.aux_lem_33308 aux_sym_5355.sg).ne (aux_sym_4240.aux_sym_2264.aux_eq_lem_931 aux_sym_5355)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (aux_sym_2950.T.aux_lem_33308 aux_sym_5355.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := aux_sym_3085.AuxNs4415.aux_decl_423 p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (aux_sym_2950.T.aux_sym_5109 h) fun v l m => by
      obtain ⟨l, rfl⟩ := aux_sym_2950.T.aux_sym_4814.aux_sym_9014.1 m
      exact ⟨_, aux_sym_5355.sg.aux_eq_lem_8871 (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
