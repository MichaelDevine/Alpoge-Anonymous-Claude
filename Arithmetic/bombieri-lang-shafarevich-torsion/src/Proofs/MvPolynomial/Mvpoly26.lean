import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolyPolyMatrixEq24
set_option autoImplicit false

open aux_sym_3085.P.MvpolyPolyNs5 MvPolynomial in
theorem aux_sym_3085.P.aux_sym_729 : aux_sym_3085.ringHomDef_59 := by
  intro G I I' _ _ _ y z s ρ ne inj reg aux_sym_8248
  have p1 : ∀ {J : Type} (c : aux_sym_3085.Q) (x : J → aux_sym_3085.Q), c ≠ 0 → aux_sym_3085.aux_sym_5591 (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : AuxStruct114 y z := fun b c η c0 aux_sym_5940 m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η aux_sym_5940).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, h_step_42966, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero h_step_42966 (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ h_step_42966⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, aux_sym_3085.aux_decl_224 y S ⊆ aux_sym_3085.aux_decl_224 (fun a => aux_sym_3085.aux_sym_4751 (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (aux_sym_110 (b := b) (g.aux_sym_192 ρ aux_sym_8248) (g.aux_sym_8248 s) (fun a => (ne _).2) s0 (aux_sym_1100.aux_sym_8248 (aux_decl_194 m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (aux_sym_110 g g (fun a => (ne a).2) (fun a => (ne a).2) (aux_decl_194 m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ aux_sym_3085.aux_decl_224 y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := aux_sym_5331 (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((prod_eq_lem_45 p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact aux_sym_187 (ne _).2 (s0 b) (aux_sym_378 (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
