import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open CoreArithmeticNs52

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma core_arithmetic_eq_lem_14586 (hW : Order.CoreArithmeticStruct516 W δ) (a b : Γ) : Order.coreArithmeticDef_2784 W b a = -Order.coreArithmeticDef_2784 W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.coreArithmeticDef_2784
  linarith

private lemma core_arithmetic_eq_lem_12690 (hW : Order.CoreArithmeticStruct516 W δ) {a b c : Γ} (hab : Order.coreArithmeticDef_2784 W a b = 1)
    (hbc : Order.coreArithmeticDef_2784 W b c = 1) : Order.coreArithmeticDef_2784 W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.coreArithmeticDef_2784, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.coreArithmeticDef_2784, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.coreArithmeticDef_2784, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.coreArithmeticDef_2784, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.coreArithmeticDef_2784, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := core_arithmetic_eq_lem_14586 hW a b
    omega
  have key : Order.coreArithmeticDef_2784 W a c = Order.coreArithmeticDef_2784 W a b + Order.coreArithmeticDef_2784 W b c - Order.coreArithmeticDef_2784 W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.coreArithmeticDef_2784
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma core_arithmetic_eq_lem_6384 (hW : Order.CoreArithmeticStruct516 W δ) {a b c : Γ} (h1 : a = b ∨ Order.coreArithmeticDef_2784 W a b = 1)
    (h2 : b = c ∨ Order.coreArithmeticDef_2784 W b c = 1) : a = c ∨ Order.coreArithmeticDef_2784 W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (core_arithmetic_eq_lem_12690 hW h1 h2)

private lemma core_arithmetic_eq_lem_5650 {G : Type} [Group G] (hW : Order.CoreArithmeticStruct516 W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.coreArithmeticDef_2784 W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.coreArithmeticDef_2784 W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact core_arithmetic_eq_lem_6384 hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem core_arithmetic_eq_lem_21004 : IsCoreArithmeticEqPred2986 := by
  intro IsCombinatoricsGraphIffPred16 hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := IsCombinatoricsGraphIffPred16.val_fld_6504
  have hW := IsCombinatoricsGraphIffPred16.val_fld_4346
  have hN := IsCombinatoricsGraphIffPred16.val_fld_3446
  have hF := IsCombinatoricsGraphIffPred16.val_fld_1602
  by_contra polynomial_rings_eq_lem_148
  obtain ⟨h, h_eq_hyp_6446, hoff⟩ := hO d V ε (core_arithmetic_prop_of_matrix_lem col i) v polynomial_rings_eq_lem_148
  have step : ∀ ψ : MulAut (Order.CoreArithmeticNs212 (d + 2)), (∃ col', Monotone col' ∧ IsCombinatoricsGraphEqPred20 col' m ψ) → ∀ g,
      derivDef_8 ε v g = derivDef_8 ε v (ψ g) ∨ Order.coreArithmeticDef_2784 Order.coreArithmeticDef_330 (derivDef_8 ε v g) (derivDef_8 ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', h_finrank_submodule_eq_hyp_2, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd h_finrank_submodule_eq_hyp_2 hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have h_step_hyp_36412 : derivDef_8 ε v (φ h) = derivDef_8 ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases core_arithmetic_eq_lem_5650 (hC d) (derivDef_8 ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := core_arithmetic_eq_lem_14586 (hC d) (derivDef_8 ε v h) (derivDef_8 ε v (φ h))
        omega
  have hconj : ∀ g ∈ core_arithmetic_prop_lem_12 (core_arithmetic_prop_of_matrix_lem col i),
      φ g = (Order.coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m)⁻¹ * g * Order.coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m := by
    intro g hg
    unfold core_arithmetic_prop_lem_12 at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : core_arithmetic_prop_of_matrix_lem col j = core_arithmetic_prop_of_matrix_lem col i := by
        simp only [core_arithmetic_prop_of_matrix_lem, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [core_arithmetic_prop_of_matrix_lem, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (y : Order.CoreArithmeticNs212 (d + 2)) (n : ℕ), combinatoricsGraphDef_16 ε v y = v → combinatoricsGraphDef_16 ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : combinatoricsGraphDef_16 ε v (Order.coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6 _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have h_step_hyp_48378 : ∀ g, derivDef_8 ε v (Order.coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m * g) =
      derivDef_8 ε v (Order.coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m) * derivDef_8 ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (core_arithmetic_prop_of_matrix_lem col i) v h h_eq_hyp_6446 hoff m m hm hx ?_
  rw [h_step_hyp_48378, ← h_step_hyp_36412, hconj h h_eq_hyp_6446, ← h_step_hyp_48378]
  congr 1
  group

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
