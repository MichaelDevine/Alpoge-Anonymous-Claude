module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Finset.NnrealFinsetProdEq
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureFilterDist33

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.ZmodFilterNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.Filter aux_sym_10207.aux_sym_86 aux_sym_10207.AuxNs259

variable {w : aux_sym_9833.AuxNs1686}

def auxDef_8102 (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodDef_119 {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem aux_eq_lem_11023 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : aux_sym_1797 → Γ') :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold aux_sym_9505
  rw [hk]

theorem aux_lem_5657 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (aux_sym_254 f (AuxNs207.aux_lem_18682 f) ξ) (aux_sym_254 g (AuxNs207.aux_lem_18682 g) y) δ := by
  refine ⟨fun d => ?_, fun A X h_step_34477 => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : AuxNs2909 (fun o => (f (A o), g (X o))) := by
      have := aux_lem_24513 (AuxNs207.aux_lem_18682 (f.prodCongr g)) _ h_step_34477
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem aux_lem_15319 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ}
    {y : AuxStruct302 w Δ} {δ : ℝ} (hξ : ∀ A : aux_sym_1797 → Γ, AuxNs2909 A → ξ.Y A = aux_sym_444.Y A) (h : Le act ξ y δ) :
    Le act aux_sym_444 y δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hA : AuxNs2909 A := aux_lem_24513 aux_lem_22755 _ h_step_34477
  have hA' : AuxNs2909 (fun o => act (A o) (X o)) := aux_lem_24513 (aux_sym_86.AuxNs6057.aux_lem_26843 h.1) _ h_step_34477
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X h_step_34477

theorem aux_lem_3014 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y y' : AuxStruct302 w Δ} {δ : ℝ} (hy : ∀ X : aux_sym_1797 → Δ, AuxNs2909 X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hX : AuxNs2909 X := aux_lem_24513 aux_lem_22134 _ h_step_34477
  rw [← hy X hX]
  exact h.2 A X h_step_34477

theorem aux_eq_lem_842 {σ : Type} {sc : AuxStruct286} {h η : ℝ} {a : σ → aux_sym_2427} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.AuxNs3805 sc Q ((a t').aux_sym_3831 h η)) :
    (cast (congrArg (fun u => w.AuxNs3805 sc Q ((a u).aux_sym_3831 h η)) ht) J).toAuxStruct96.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 := by
  subst ht
  rfl

theorem aux_eq_lem_14215 {σ : Type} {sc : AuxStruct286} {h η : ℝ} {a : σ → aux_sym_2427} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ZmodDistLogStruct2 w sc Q ((a t').aux_sym_3831 h η)) :
    (cast (congrArg (fun u => ZmodDistLogStruct2 w sc Q ((a u).aux_sym_3831 h η)) ht) ζ).toAuxStruct302 = ζ.toAuxStruct302 := by
  subst ht
  rfl

theorem aux_lem_30301 {σ : Type} {sc : AuxStruct286} {h η : ℝ} {a : σ → aux_sym_2427} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : ZmodDistLogStruct2 w sc Q ((a t').aux_sym_3831 h η)) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) :
    aux_sym_7357.ZmodNnrealStruct (cast (congrArg (fun u => ZmodDistLogStruct2 w sc Q ((a u).aux_sym_3831 h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem nonempty_of_nnreal_lem_2 {sc : AuxStruct286} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → aux_sym_2427} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ} (d : σ' ≃ σ)
    (s : SqrtNnrealCardStruct w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em) :
    Nonempty (SqrtNnrealCardStruct w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : AuxNs234 (zmodDef_119 d q) := AuxNs207.aux_lem_18682 _
  refine ⟨⟨aux_sym_254 (zmodDef_119 d q) hb s.y, aux_lem_9576 hb s.rat, ?_, ?_, ?_, ?_, aux_lem_29905 hb s.mod⟩⟩
  · have h0 : 0 ≤ aux_sym_1607 s.y := by
      unfold aux_sym_1607
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold aux_sym_1607
    split_ifs with hx
    · exact (aux_eq_lem_14495 s.y _ (aux_lem_24513 hb _ hx.choose_spec)).symm.le.trans s.aux_sym_9458
    · exact h0.trans s.aux_sym_9458
  · obtain ⟨ζ, hG, hN⟩ := s.aux_sym_3679
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have h_step_55675 : (fun k : σ => (ζ (d (d.symm k))).toAuxStruct302) = fun k => (ζ k).toAuxStruct302 := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (AuxStruct302.aux_decl_151 fun k : σ => (ζ (d (d.symm k))).toAuxStruct302).Y (fun o => zmodDef_119 d q (X o)) =
        (AuxStruct302.aux_decl_151 fun i : σ' => (ζ (d i)).toAuxStruct302).Y X :=
      NnrealFinsetNs2.aux_eq_lem_1052 d (fun i => (ζ (d i)).toAuxStruct302) X hX
    rw [h_step_55675] at h2
    have h1 := hN (fun o => zmodDef_119 d q (X o)) (aux_lem_24513 hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => zmodDef_119 d q (X o))
          ((AuxStruct302.aux_decl_151 fun k : σ => (ζ k).toAuxStruct302).Y fun o => zmodDef_119 d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ aux_sym_5417 J'
    let J : ∀ k : σ, w.AuxNs3805 sc (Q' (d.symm k)) ((a k).aux_sym_3831 h η) := fun k =>
      cast (congrArg (fun u => w.AuxNs3805 sc (Q' (d.symm k)) ((a u).aux_sym_3831 h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => aux_sym_5417 (d.symm k)) J
    have hL2 := aux_lem_5657 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (zmodDef_119 d q)
      (act' := zmodDef_292) (fun _ _ => rfl) hL
    rw [hcard]
    refine aux_lem_15319 (fun A hA => ?_) hL2
    have h_step_55675 : (fun k : σ => (J k).toAuxStruct96.toAuxStruct302) = fun k => (J' (d.symm k)).toAuxStruct96.toAuxStruct302 := by
      funext k
      exact aux_eq_lem_842 (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (AuxStruct302.aux_decl_151 fun k : σ => (J k).toAuxStruct96.toAuxStruct302).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [h_step_55675]
    exact NnrealFinsetNs2.aux_eq_lem_1052 d (fun i => (J' i).toAuxStruct96.toAuxStruct302) A hA
  · intro h_step_44507 hG'
    let ζ₁ : ∀ k : σ, ZmodDistLogStruct2 w sc q₁ ((b k).aux_sym_3831 h η) := fun k =>
      cast (congrArg (fun u => ZmodDistLogStruct2 w sc q₁ ((b u).aux_sym_3831 h η)) (d.apply_symm_apply k)) (h_step_44507 (d.symm k))
    have hG : ∀ k, aux_sym_7357.ZmodNnrealStruct (ζ₁ k) := fun k =>
      aux_lem_30301 (a := b) (d.apply_symm_apply k) (h_step_44507 (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have aux_sym_3777 := aux_lem_5657 (zmodDef_119 d q) (zmodDef_119 d q₁) (act' := zmodDef_292) (fun _ _ => rfl) hU
    rw [hcard]
    refine aux_lem_3014 (fun X hX => ?_) aux_sym_3777
    have h_step_55675 : (fun k : σ => (ζ₁ k).toAuxStruct302) = fun k => (h_step_44507 (d.symm k)).toAuxStruct302 := by
      funext k
      exact aux_eq_lem_14215 (a := b) (d.apply_symm_apply k) (h_step_44507 (d.symm k))
    have h2 : (AuxStruct302.aux_decl_151 fun k : σ => (h_step_44507 (d.symm k)).toAuxStruct302).Y (fun o => zmodDef_119 d q₁ (X o)) =
        (AuxStruct302.aux_decl_151 fun i : σ' => (h_step_44507 i).toAuxStruct302).Y X :=
      NnrealFinsetNs2.aux_eq_lem_1052 d (fun i => (h_step_44507 i).toAuxStruct302) X hX
    show θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => zmodDef_119 d q₁ (X o)) ⊞₂
        c • (AuxStruct302.aux_decl_151 fun k : σ => (ζ₁ k).toAuxStruct302).Y (fun o => zmodDef_119 d q₁ (X o)) =
      θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ c • (AuxStruct302.aux_decl_151 fun α : σ' => (h_step_44507 α).toAuxStruct302).Y X
    rw [h_step_55675, h2, aux_eq_lem_11023]

end aux_sym_10207.AuxNs259.ZmodFilterNs4
