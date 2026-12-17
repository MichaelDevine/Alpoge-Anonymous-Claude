module

public import Proofs.General.Nnreal31

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735.ZmodLogNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_1084 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {aux_sym_444 : AuxStruct302 w Γ'} {y' : AuxStruct302 w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : aux_sym_1797 → Γ', AuxNs2909 A → aux_sym_444.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : aux_sym_1797 → Δ', AuxNs2909 X → y'.Y X = y.Y fun o => f (X o)) : Le act' aux_sym_444 y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X h_step_34477 => ?_⟩
  have aux_sym_3777 : AuxNs2909 fun o => (e (A o), f (X o)) :=
    aux_sym_10207.AuxNs207.aux_lem_24513 (aux_sym_10207.AuxNs207.aux_lem_18682 (e.prodCongr f)) _ h_step_34477
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : AuxNs2909 A := AuxNs2909.aux_decl_90 (E := A) (E' := X) h_step_34477
  have hX : AuxNs2909 X := AuxNs2909.snd (E := A) (E' := X) h_step_34477
  have hg' : AuxNs2909 fun o => (act' (A o) (X o), X o) :=
    aux_sym_10207.AuxNs207.aux_lem_24513 (aux_sym_10207.AuxNs207.aux_lem_18682 (Equiv.ofBijective g hg)) _ h_step_34477
  have hA' : AuxNs2909 fun o => act' (A o) (X o) := AuxNs2909.aux_decl_90 (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have h_step_55675 : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [h_step_55675]
  exact h.2 _ _ aux_sym_3777

theorem aux_le_lem_9252 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := aux_lem_31689 (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem aux_eq_lem_13909 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, AuxStruct302 w (Γ k)) (X : aux_sym_1797 → ∀ k, Γ k) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 fun l : Fin N => AuxStruct302.aux_decl_151 fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (AuxStruct302.aux_decl_151 F).Y X := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, AuxNs3846 ((F k).Y fun ω => X ω k) ∧ aux_sym_34 (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨aux_lem_25551 w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI hx
  have hp := hK.finset_eq_lem_2 hmem
  have hc := hK.eq_of_finset_lem_68 (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrt_sum_lem (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735.ZmodLogNs3

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs1625.ZmodDistNs

variable {w : aux_sym_9833.AuxNs1686}

theorem zmod_log_le_of_nnreal_lem {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → aux_sym_2427}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (aux_sym_4919 : LogSqrtNnrealStruct w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.AuxNs3805 sc (Q k) (aux_sym_9581 h η P k.1),
          Le AuxNs319.zmodDef_147 (AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302)
            (zmodDef_175 N (auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ZmodDistLogStruct2 w sc (2 ^ e₃) (aux_sym_9581 h η P k.1), (∀ k, aux_sym_7357.ZmodNnrealStruct (ζ k)) →
        Le (auxDef_8762 (AuxNs319.auxDef_4307 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (zmodDef_175 N (auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y)) (AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => auxDef_14168 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (auxDef_14168 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' aux_sym_5513
    rw [ZmodLogNs3.sqrt_sum_lem]
    rcases aux_sym_5513 with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have h_step_49023 : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have aux_sym_8036 : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ aux_sym_8036
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ h_step_8187 h_step_21208 J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le zmodDef_181 (AuxStruct302.aux_decl_151 fun i => (J (i, l)).toAuxStruct96.toAuxStruct302) aux_sym_4919.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      aux_sym_4919.aux_sym_4773 (fun i => Q (i, l)) (fun i => h_step_8187 (i, l)) (fun i => h_step_21208 (i, l)) (fun i => J (i, l))
    have hP := AuxNs207.sqrt_sum_lem_2 hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ZmodLogNs3.aux_lem_1084 hP c f
      (act' := AuxNs319.zmodDef_147) (aux_sym_444 := AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302)
      (y' := zmodDef_175 N (auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y))
      (fun a d => rfl)
      (fun A hA => (ZmodLogNs3.aux_eq_lem_13909 N (fun k => (J k).toAuxStruct96.toAuxStruct302) A hA).symm)
      (fun X _ => rfl)
    exact AuxNs207.aux_lem_29511 hT (hbound δ (h_step_49023 δ fun l _ => ZmodLogNs3.aux_le_lem_9252 (hl l)))
  · have hl : ∀ l : Fin N, Le zmodDef_193 aux_sym_4919.st.y (AuxStruct302.aux_decl_151 fun i => (ζ (i, l)).toAuxStruct302)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      aux_sym_4919.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := AuxNs207.sqrt_sum_lem_2 hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := ZmodLogNs3.aux_lem_1084 hP f c
      (act' := auxDef_8762 (AuxNs319.auxDef_4307 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (aux_sym_444 := zmodDef_175 N (auxDef_6608 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) aux_sym_4919.st.y))
      (y' := AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (ZmodLogNs3.aux_eq_lem_13909 N (fun k => (ζ k).toAuxStruct302) X hX).symm)
    exact AuxNs207.aux_lem_29511 hT (hbound δ₁ (h_step_49023 δ₁ fun l _ => ZmodLogNs3.aux_le_lem_9252 (hl l)))

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735
