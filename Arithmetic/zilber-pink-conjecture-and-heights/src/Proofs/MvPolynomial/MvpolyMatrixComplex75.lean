import Proofs.MvPolynomial.MvpolyMatrixSubmodule72
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxStruct26
open aux_sym_7836 (AuxNs781 aux_sym_225 AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
section
variable {s : AuxStruct242} {E E' : aux_sym_2504 s D} {q : aux_sym_5046 s.s.N ℂ} {Z : aux_sym_3583 s.s.N ℂ} {y : aux_sym_3583 D.n ℝ}
end
theorem aux_lem_16418 (pd : AuxNs217) (aux_sym_8744 : auxDef_9101) (lp : aux_sym_7822) (aux_sym_4565 : auxDef_5371) (aux_sym_5655 : F.AuxNs5713) : auxDef_9932 := fun ln aux_sym_10648 aux_sym_4186 pos li D C g aux_sym_10991 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨c₂, -, li⟩ := li D C g aux_sym_10991
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have aux_sym_4537 := ((p2 _ _ (((p2 U h l).2 _ (aux_lem_13917 (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_step_22784 := ((p2 _ _ (((p2 U' h' l').2 _ (aux_lem_13917 (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := complex_eq_lem_348 (j := 1) s
  obtain ⟨Z', s', z⟩ := complex_eq_lem_348 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) z
  subst e1
  have aux_sym_6886 := (p2 U h l).1 M k y E a
  have aux_sym_7858 : h⁻¹ * E' * aux_decl_38 α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have aux_sym_755 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := aux_lem_11706 (q := h'⁻¹ * h) (aux_lem_31210 aux_sym_6886 b aux_sym_7858) (by rw [aux_sym_755]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_of_complex_lem_11 ln aux_sym_6886 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : aux_sym_5109 e.toAuxStruct242 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => aux_sym_79 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (AuxNs30 e.toAuxStruct242 · · (aux_sym_79 α (w z))) aux_sym_755 (mulVec_smul _ z Z)).mp (aux_lem_16643 (aux_lem_28338 u b aux_sym_7858) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, aux_sym_1305, f1⟩ := (aux_sym_10648 D C p e.v k₀ M wt m.1 m.2.1).2.1 x aux_sym_4537
  obtain ⟨κ', f', h_step_9921, h_step_34432⟩ := (aux_sym_10648 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_step_22784
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_step_34432 a)
  obtain ⟨v, aux_sym_6589⟩ := power_series_alg_hom_eq_lem_3 aux_sym_4186 e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [aux_sym_6589]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [aux_sym_6589]) r'
  refine eq_of_mvpoly_complex_lem_2 (C := C) pd aux_sym_8744 lp aux_sym_4565 aux_sym_5655 b m.1 m.2.1 aux_sym_4537 h_step_22784 fun j P aux_sym_7167 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← aux_eq_lem_15152 aux_sym_7167]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (aux_sym_79 α (w z)) * C.θ M (aux_sym_79 α (w z)) a.2 /
    C.θ 3 (aux_sym_79 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact aux_lem_9163 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x aux_sym_4537)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero aux_sym_1305 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_step_9921 (pow_ne_zero _ (s2' a).1.2.1))))
end aux_sym_6671.aux_sym_5162.Q
