import Proofs.MvPolynomial.MvpolyMatrixFinrankEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top.AuxNs2773
open MvPolynomial Module Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6501
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4014)

variable {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : aux_sym_3583 D'.n ℝ}
theorem aux_sym_38 (fib : auxDef_11671) (aux_sym_1033 : F.auxDef_6035) (pd : AuxNs217) (lp : aux_sym_7822) (aux_sym_2096 : auxDef_9101) (sp : auxDef_11408) (aux_sym_4565 : auxDef_5371) (C : D.AuxNs171) (C' : D'.AuxNs171)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (aux_sym_5619 : ad D'.L ℝ z * aux_sym_4062 α = 0 ∧ D'.aux_sym_1508 (D'.aux_decl_364 z) = ⊥) (mem : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : aux_sym_6424) η, FiniteDimensional ℚ k → 0 ≤ η → aux_sym_4240 k η (C.θ 3 y) → ∃ k' : aux_sym_6424, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ aux_sym_4240 k' (c * (η + 1)) (C'.θ 3 (aux_sym_4062 α *ᵥ y + z)) := by
  obtain ⟨E, e, aux_sym_9551⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, aux_sym_8744⟩ := (aux_sym_2096 D D' E e aux_sym_9551).1 U α
  have h_step_20628 := ((aux_sym_2096 D D' E e aux_sym_9551).2.2 U α G aux_sym_8744).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩
  obtain ⟨aux_sym_8320, aux_sym_1168⟩ := aux_lem_28711 lie aux_sym_5619 cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, aux_sym_3724⟩ := aux_sym_4565 D D' E e aux_sym_9551 C C' 3 U α G y₁ _ three_pos dvd_rfl aux_sym_1168 aux_sym_8744
  replace aux_sym_3724 := aux_sym_3724 cm aux_sym_8320
  have f1 := aux_sym_124 (z := z) e lp aux_sym_9551 h_step_20628 y₁
  have f2 : ∀ y ∈ D.X, aux_sym_297 e y (aux_sym_4062 α *ᵥ y + z) ∈ aux_sym_1032 (E.aux_sym_5807 3) (E.aux_sym_179 G (aux_sym_297 e y₁ (aux_sym_4062 α *ᵥ y₁ + z))) := fun y hy => by
    refine aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨(aux_sym_9551.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [aux_lem_4899, h_step_20628, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize aux_sym_1032 (E.aux_sym_5807 3) (E.aux_sym_179 G (aux_sym_297 e y₁ (aux_sym_4062 α *ᵥ y₁ + z))) = W at t2 aux_sym_3724 f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, aux_sym_838⟩ : ∃ (π : aux_sym_3583 E.n ℝ → aux_sym_3583 D.n ℝ) (π' : aux_sym_3583 E.n ℝ → aux_sym_3583 D'.n ℝ), (∀ x x', π (aux_sym_297 e x x') = x ∧
      π' (aux_sym_297 e x x') = x') ∧ (∀ w, aux_sym_297 e (π w) (π' w) = w) ∧
        aux_sym_2838 e (C.θ 3) (C'.θ 3) = fun w => aux_sym_178 (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨aux_eq_lem_9479 e x x', aux_eq_lem_11551 e x x'⟩, aux_eq_lem_15752 e, eq_of_complex_lem_307 e _ _⟩
  rw [aux_sym_838] at aux_sym_3724 t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (aux_sym_9551.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := aux_sym_216 fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW aux_sym_3724 fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (aux_sym_297 e x x')).2 ⟨(aux_sym_9551.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem aux_sym_1464 (fib : auxDef_11671) (aux_sym_1033 : F.auxDef_6035) (pd : AuxNs217) (lp : aux_sym_7822) (aux_sym_2096 : auxDef_9101) (sp : auxDef_11408) (aux_sym_4565 : auxDef_5371) (C : D.AuxNs171) (C' : D'.AuxNs171)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (aux_sym_5619 : ad D'.L ℝ z * aux_sym_4062 α = 0 ∧ D'.aux_sym_1508 (D'.aux_decl_364 z) = ⊥) (mem : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.AuxStruct101 k y → C.AuxNs211 k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.AuxStruct101 k' (aux_sym_4062 α *ᵥ y + z) ∧ C'.AuxNs211 k' (aux_sym_4062 α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := aux_sym_38 fib aux_sym_1033 pd lp aux_sym_2096 sp aux_sym_4565 C C' lie aux_sym_5619 mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, aux_sym_3939, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404, s', s1, aux_sym_9087⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans aux_sym_8407, aux_sym_5404.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, aux_sym_6691, aux_sym_8407 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(aux_sym_9087 i).1, (aux_sym_9087 i).2.1, fun σ => ((aux_sym_9087 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (aux_sym_9087 i).1 (aux_sym_9087 j).1

theorem aux_sym_92 (fib : auxDef_11671) (aux_sym_1033 : F.auxDef_6035) (pd : AuxNs217) (lp : aux_sym_7822) (aux_sym_2096 : auxDef_9101) (sp : auxDef_11408) (aux_sym_4565 : auxDef_5371) : finrankDef_59 :=
  fun _ _ C C' _ _ h => aux_sym_1464 fib aux_sym_1033 pd lp aux_sym_2096 sp aux_sym_4565 C C' h.lie h.aux_sym_5619 h.mem

end aux_sym_6671.Top.AuxNs2773
