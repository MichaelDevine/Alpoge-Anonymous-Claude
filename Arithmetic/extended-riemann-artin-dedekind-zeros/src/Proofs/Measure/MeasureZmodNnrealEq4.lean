module

public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodLog9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs84

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_9321 {Γ : Type} [Fintype Γ] {ξ aux_sym_444 : AuxStruct302 w Γ} (h : ∀ X, ξ.Y X = aux_sym_444.Y X) : ξ = aux_sym_444 := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := aux_sym_444
  obtain rfl : Y = Y' := funext h
  rfl

theorem eq_of_nnreal_lem_13 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : AuxStruct302 w Γ) :
    nnreal_aux ρ φ ξ = add ξ (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)) :=
  aux_eq_lem_9321 fun X => by
    show ξ.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (X o)))
    rw [aux_sym_10020.aux_sym_3680]

theorem of_nnreal_lem_278 {Γ Δ Θ aux_sym_2771 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype aux_sym_2771] {act : Γ → Δ → Γ}
    {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771)
    (b : aux_sym_2771 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (nnreal_aux ρ φ ξ) (nnreal_aux ρ ψ y) δ := by
  rw [eq_of_nnreal_lem_13 ρ φ ξ, eq_of_nnreal_lem_13 ρ ψ y]
  have h' := aux_lem_398 h (of_nnreal_lem_229 h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem zmod_bijective_lem_12 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem aux_bijective_lem_33 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem aux_bijective_lem_25 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem zmod_eq_lem_95 {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have aux_sym_6589 : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [aux_sym_6589]; exact h), aux_sym_6589]

theorem aux_lem_18635 {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : AuxNs234 f) : AuxNs234 fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem of_zmod_finset_lem_15 {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : AuxNs234 f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : AuxNs234 g) {act' h_step_32223 : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => h_step_32223 a d)
    (hcomm : ∀ a d, f (act' a d) = zmodDef_292 (f a) (g d)) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => h_step_32223 p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le h_step_32223 (AuxNs207.aux_sym_254 f hf y) (AuxNs207.aux_sym_254 g hg η) (δ + e + Λ * aux_sym_406 τ S) := by
  have h1 := aux_lem_28672 h hg
  have h2 := MeasureDistNs.aux_lem_13668 h1 hf h' hcomm
  exact of_finset_card_lem_15 h2 h'' h_step_13602 hτ₁ (by convert hτ) (aux_lem_29905 hf aux_sym_3024)

section AuxNs1836

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def zmodDef_137 (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zmodDef_292 d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zmodDef_292 x d.1 α).val : ZMod (q α))

def zmodDef_89 (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (zmodDef_292 a.1 d.1, a.2 + zmodDef_137 d a.1)

def zmodDef_79 (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((zmodDef_292 d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((zmodDef_292 x d.2 α).val : ZMod (q α))

def zmodDef_170 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + zmodDef_79 d a.2, zmodDef_292 a.2 d.2)

theorem zmod_lem_76 :
    AuxNs234 fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_292 v.2 v.1 :=
  aux_lem_18635 (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    aux_lem_22134

theorem zmod_lem_137 :
    AuxNs234 fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 v.1 v.2 :=
  aux_lem_18635 ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) aux_lem_22134

set_option maxHeartbeats 800000 in
theorem zmod_of_finset_card_lem {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2))
      (zmodNnrealDef_24 1 q' y) (zmodNnrealDef_24 1 q₁' η) (δ + e + Λ * aux_sym_406 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_89 a d :=
    fun d => aux_bijective_lem_33 (zmod_bijective_lem_12 d.1) (zmodDef_137 d)
  have h_step_30975 : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2) :=
    fun d => (zmod_bijective_lem_12 d.1).prodMap (zmod_bijective_lem_12 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), zmodDef_292 (zmodDef_89 a d).2 (zmodDef_89 a d).1 = zmodDef_292 (zmodDef_292 a.2 a.1) (zmodDef_292 d.2 d.1) := by
    intro a d
    funext α
    simp only [zmodDef_89, zmodDef_137, zmodDef_292, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (zmodDef_292 p.1.1 p.2.1, zmodDef_292 p.1.2 p.2.2) ≠ zmodDef_89 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [zmodDef_89, zmodDef_137, zmodDef_292, Pi.add_apply]
      rw [zmod_eq_lem_95 _ _ (hno α).2, zmod_eq_lem_95 _ _ (hno α).1]
      push_cast
      ring)
  have hc := of_zmod_finset_lem_15 h aux_sym_3024 (zmod_lem_76 (q := q) (q' := q')) (zmod_lem_76 (q := q₁) (q' := q₁')) hb' h_step_30975 hcomm
    h_step_13602 hτ₁ hsub
  rw [show zmodNnrealDef_24 1 q' y = nnreal_aux 1 Prod.snd (AuxNs207.aux_sym_254 _ (zmod_lem_76 (q := q) (q' := q')) y) from
      aux_eq_lem_9321 fun _ => rfl,
    show zmodNnrealDef_24 1 q₁' η = nnreal_aux 1 Prod.snd (AuxNs207.aux_sym_254 _ (zmod_lem_76 (q := q₁) (q' := q₁')) η) from
      aux_eq_lem_9321 fun _ => rfl]
  exact of_nnreal_lem_278 hc 1 Prod.snd Prod.snd (fun e a => zmodDef_292 a e) (fun e => (zmod_bijective_lem_12 e).1) fun _ _ => rfl

theorem of_zmod_finset_lem_12 {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le zmodDef_292 (aux_decl_105 1 q' y) (aux_decl_105 1 q₁' η) (δ + e + Λ * aux_sym_406 τ S) :=
  aux_lem_15562 (fun d => zmod_bijective_lem_12 d) (fun _ _ => rfl) (zmod_of_finset_card_lem h aux_sym_3024 h_step_13602 hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem zmod_of_nnreal_finset_lem_2 (θ : ℝ≥0) {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2))
      (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)) (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q₁' η))
      (δ + e + Λ * aux_sym_406 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_170 a d :=
    fun d => aux_bijective_lem_25 (zmod_bijective_lem_12 d.2) (zmodDef_79 d)
  have h_step_30975 : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2) :=
    fun d => (zmod_bijective_lem_12 d.1).prodMap (zmod_bijective_lem_12 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), zmodDef_292 (zmodDef_170 a d).1 (zmodDef_170 a d).2 = zmodDef_292 (zmodDef_292 a.1 a.2) (zmodDef_292 d.1 d.2) := by
    intro a d
    funext α
    simp only [zmodDef_170, zmodDef_79, zmodDef_292, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (zmodDef_292 p.1.1 p.2.1, zmodDef_292 p.1.2 p.2.2) ≠ zmodDef_170 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [zmodDef_170, zmodDef_79, zmodDef_292, Pi.add_apply]
      rw [zmod_eq_lem_95 _ _ (hno α).2, zmod_eq_lem_95 _ _ (hno α).1]
      push_cast
      ring)
  have hc := of_zmod_finset_lem_15 h aux_sym_3024 (zmod_lem_137 (q := q) (q' := q')) (zmod_lem_137 (q := q₁) (q' := q₁')) hb' h_step_30975 hcomm
    h_step_13602 hτ₁ hsub
  rw [show zmodNnrealDef_21 θ q' y = nnreal_aux θ Prod.snd (AuxNs207.aux_sym_254 _ (zmod_lem_137 (q := q) (q' := q')) y) from
      aux_eq_lem_9321 fun _ => rfl,
    show zmodNnrealDef_21 θ q₁' η = nnreal_aux θ Prod.snd (AuxNs207.aux_sym_254 _ (zmod_lem_137 (q := q₁) (q' := q₁')) η) from
      aux_eq_lem_9321 fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a e :=
    fun e => (zmod_bijective_lem_12 e).1
  have h1 := of_nnreal_lem_278 hc θ Prod.snd Prod.snd (fun e a => zmodDef_292 a e) hb fun _ _ => rfl
  have h2 := of_nnreal_lem_278 h1 2 Prod.fst Prod.fst (fun e a => zmodDef_292 a e) hb fun _ _ => rfl
  have h3 := of_nnreal_lem_278 h2 2 Prod.snd Prod.snd (fun e a => zmodDef_292 a e) hb fun _ _ => rfl
  exact of_nnreal_lem_453 h3 2

theorem of_zmod_nnreal_lem_2 (θ : ℝ≥0) {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le zmodDef_292 (zmod_nnreal_aux_2 θ q' y) (zmod_nnreal_aux_2 θ q₁' η) (δ + e + Λ * aux_sym_406 τ S) :=
  aux_lem_15562 (fun d => zmod_bijective_lem_12 d) (fun _ _ => rfl) (zmod_of_nnreal_finset_lem_2 θ h aux_sym_3024 h_step_13602 hτ₁ hτ)

theorem zmod_of_nnreal_finset_lem_3 (θ : ℝ≥0) {y : AuxStruct302 w (∀ α, ZMod (q α))} {η : AuxStruct302 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2))
      (aux_sym_7357.zmod_nnreal_aux θ q' y) (aux_sym_7357.zmod_nnreal_aux θ q₁' η) (δ + e + Λ * aux_sym_406 τ S) :=
  of_nnreal_lem_453 (of_nnreal_lem_278 (zmod_of_nnreal_finset_lem_2 θ h aux_sym_3024 h_step_13602 hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => zmodDef_292 a e)
    (fun e => (zmod_bijective_lem_12 e).1) fun _ _ => rfl) θ

end AuxNs1836

end aux_sym_10207.aux_sym_7357.MeasureZmodNs84
