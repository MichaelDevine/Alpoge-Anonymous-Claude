import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open AuxNs102

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma aux_eq_lem_9388 (hW : Order.SubgroupStruct W δ) (a b : Γ) : Order.aux_decl_989 W b a = -Order.aux_decl_989 W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.aux_decl_989
  linarith

private lemma aux_eq_lem_8201 (hW : Order.SubgroupStruct W δ) {a b c : Γ} (hab : Order.aux_decl_989 W a b = 1)
    (hbc : Order.aux_decl_989 W b c = 1) : Order.aux_decl_989 W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.aux_decl_989, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.aux_decl_989, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.aux_decl_989, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.aux_decl_989, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.aux_decl_989, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := aux_eq_lem_9388 hW a b
    omega
  have key : Order.aux_decl_989 W a c = Order.aux_decl_989 W a b + Order.aux_decl_989 W b c - Order.aux_decl_989 W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.aux_decl_989
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma aux_eq_lem_4196 (hW : Order.SubgroupStruct W δ) {a b c : Γ} (h1 : a = b ∨ Order.aux_decl_989 W a b = 1)
    (h2 : b = c ∨ Order.aux_decl_989 W b c = 1) : a = c ∨ Order.aux_decl_989 W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (aux_eq_lem_8201 hW h1 h2)

private lemma aux_sym_2588 {G : Type} [Group G] (hW : Order.SubgroupStruct W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.aux_decl_989 W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.aux_decl_989 W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact aux_eq_lem_4196 hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem aux_lem_27130 : auxDef_13847 := by
  intro aux_sym_4681 hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := aux_sym_4681.aux_sym_10608
  have hW := aux_sym_4681.aux_sym_7177
  have hN := aux_sym_4681.aux_sym_5806
  have hF := aux_sym_4681.aux_sym_2881
  by_contra aux_sym_446
  obtain ⟨h, h_step_37174, hoff⟩ := hO d V ε (aux_sym_55 col i) v aux_sym_446
  have step : ∀ ψ : MulAut (Order.aux_sym_348 (d + 2)), (∃ col', Monotone col' ∧ auxDef_9720 col' m ψ) → ∀ g,
      aux_sym_310 ε v g = aux_sym_310 ε v (ψ g) ∨ Order.aux_decl_989 Order.aux_decl_501 (aux_sym_310 ε v g) (aux_sym_310 ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', h_step_26193, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd h_step_26193 hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have h_step_32130 : aux_sym_310 ε v (φ h) = aux_sym_310 ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases aux_sym_2588 (hC d) (aux_sym_310 ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := aux_eq_lem_9388 (hC d) (aux_sym_310 ε v h) (aux_sym_310 ε v (φ h))
        omega
  have hconj : ∀ g ∈ aux_sym_60 (aux_sym_55 col i),
      φ g = (Order.aux_sym_160 (aux_sym_55 col i) ^ m)⁻¹ * g * Order.aux_sym_160 (aux_sym_55 col i) ^ m := by
    intro g hg
    unfold aux_sym_60 at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : aux_sym_55 col j = aux_sym_55 col i := by
        simp only [aux_sym_55, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [aux_sym_55, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have aux_sym_5406 : ∀ (y : Order.aux_sym_348 (d + 2)) (n : ℕ), auxDef_106 ε v y = v → auxDef_106 ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : auxDef_106 ε v (Order.aux_sym_160 (aux_sym_55 col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact aux_sym_5406 _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have h_step_42802 : ∀ g, aux_sym_310 ε v (Order.aux_sym_160 (aux_sym_55 col i) ^ m * g) =
      aux_sym_310 ε v (Order.aux_sym_160 (aux_sym_55 col i) ^ m) * aux_sym_310 ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (aux_sym_55 col i) v h h_step_37174 hoff m m hm hx ?_
  rw [h_step_42802, ← h_step_32130, hconj h h_step_37174, ← h_step_42802]
  congr 1
  group

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
