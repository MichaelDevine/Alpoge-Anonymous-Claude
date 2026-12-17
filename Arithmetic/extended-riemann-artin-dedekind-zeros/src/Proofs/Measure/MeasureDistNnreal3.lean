module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

namespace MeasureDistNs19

theorem aux_lem_3947 {h_step_39495 h_step_52831 : Type} {Z : aux_sym_1797 → h_step_39495} {Z' : aux_sym_1797 → h_step_52831}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : aux_sym_1256.aux_sym_34 Z u) : aux_sym_1256.aux_sym_34 Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem aux_lem_23373 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact AuxNs2909.comp h (aux_lem_18682 (Equiv.ofBijective _ hg))

theorem le_of_finset_card_lem_19 {Θ : Type} [Fintype Θ] {T : aux_sym_1797 → Θ} (hT : AuxNs2909 T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (h_step_13602 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : aux_sym_297 (fun o => P (T o)) ≤ τ := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hT P, aux_sym_10343.aux_sym_297]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact h_step_13602
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem aux_sym_2044 {h_step_39495 h_step_52831 : Type} {Z₁ : aux_sym_1797 → h_step_39495} {Z₂ : aux_sym_1797 → h_step_52831} (hi : aux_sym_1256.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : aux_sym_1256.aux_sym_34 Z₁ a) (hp : aux_sym_1256.aux_sym_34 Z₁ p) (aux_sym_6589 : aux_sym_1256.aux_sym_34 Z₂ v) (ha0 : a.aux_sym_181 = 0) (hp0 : p.aux_sym_181 = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, ha0, hp0, add_zero]
  have h := (dist_eq_lem_155 hi (aux_lem_25551 w.A.prod ha0) (aux_lem_25551 w.A.prod hp0)
    (aux_lem_25551 w.A.prod hap) ha hp aux_sym_6589 (fun g _ => aux_sym_9332 g)).2.2
  rwa [aux_sym_4274, aux_sym_4274] at h

end MeasureDistNs19

variable {aux_sym_7418 Γ Γ' Δ : Type} [Fintype aux_sym_7418] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty aux_sym_7418]

open Classical in
theorem aux_lem_32676 {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (h_step_36100 : ∀ d, Function.Bijective fun b => act' b d)
    {j : aux_sym_7418 × Γ' → Γ} (hj : AuxNs234 j) (ρ : ℝ≥0) {ξ : AuxStruct302 w Γ} {aux_sym_444 : AuxStruct302 w Γ'} {y : AuxStruct302 w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : aux_sym_7087 (nnreal_aux ρ Prod.fst (aux_sym_254 j hj ξ)) (nnreal_aux ρ Prod.fst (aux_sym_254 Prod.snd aux_lem_22134 aux_sym_444)) e)
    (hM : AuxNs462 ξ S Λ e') (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : aux_sym_7418 × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card aux_sym_7418 * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' aux_sym_444 y (δ + 2 * e + e' + Λ * aux_sym_406 τ S) := by
  refine ⟨h_step_36100, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.aux_exists_lem_9 (Θ := aux_sym_7418) (fun o => (B o, X o)) hBX
  have hT₂ : AuxNs2909 fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × aux_sym_7418 ≃ (aux_sym_7418 × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact AuxNs2909.comp hT (aux_lem_18682 eq)
  have hT₃ : AuxNs2909 fun o => (U o, B o, X o) := AuxNs2909.comp hT₂ (aux_lem_18682 (Equiv.prodAssoc _ _ _))
  have hT₄ : AuxNs2909 fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (aux_sym_7418 × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(h_step_36100 d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (h_step_36100 d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact AuxNs2909.comp hT₂ (aux_lem_18682 (Equiv.ofBijective _ hg))
  obtain ⟨h_step_6070, hX, h_step_9094⟩ := aux_sym_3104.1 hT₂
  obtain ⟨h_step_41105, -, h_step_314⟩ := aux_sym_3104.1 hT₄
  obtain ⟨-, hU, hiV⟩ := aux_sym_3104.1 hT
  obtain ⟨hB, -, -⟩ := aux_sym_3104.1 hBX
  obtain ⟨-, hB₂, -⟩ := aux_sym_3104.1 h_step_41105
  have hV₂ : AuxNs2909 fun o => (act' (B o) (X o), X o) := MeasureDistNs19.aux_lem_23373 h_step_36100 hBX
  have hA : AuxNs2909 fun o => j (U o, B o) := AuxNs2909.comp h_step_6070 hj
  have hA₂ : AuxNs2909 fun o => j (U o, act' (B o) (X o)) := AuxNs2909.comp h_step_41105 hj
  have h_step_34477 : AuxNs2909 fun o => (j (U o, B o), X o) :=
    aux_sym_3104.2 ⟨hA, hX, h_step_9094.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : AuxNs2909 fun o => act (j (U o, B o)) (X o) := (aux_sym_3104.1 (MeasureDistNs19.aux_lem_23373 h.1 h_step_34477)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X h_step_34477
  have hpr : aux_sym_297 (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    MeasureDistNs19.le_of_finset_card_lem_19 hT₃
      (fun p : aux_sym_7418 × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) h_step_13602
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have aux_sym_3024 : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * aux_sym_406 τ S := hM _ _ hA₁ hA₂ τ h_step_13602 hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
      (aux_sym_444.Y B ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) ≤ e := hn _ h_step_6070
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
      (aux_sym_444.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) ≤ e := hn _ h_step_41105
  have hF₁ : aux_sym_1256.aux_sym_34 (fun o => (U o, B o)) (ρ • aux_sym_9505 w.A.toAuxStruct53 U) ∧
      (ρ • aux_sym_9505 w.A.toAuxStruct53 U).aux_sym_181 = 0 := by
    have hf := of_nnreal_lem_225 ρ Prod.fst (aux_sym_256 : AuxStruct302 w (aux_sym_7418 × Γ')) _ h_step_6070
    have hm := eq_zero_of_nnreal_lem_34 ρ Prod.fst (aux_sym_256 : AuxStruct302 w (aux_sym_7418 × Γ')) _ h_step_6070
    simp only [aux_sym_256, aux_sym_3680] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : aux_sym_1256.aux_sym_34 (fun o => (U o, act' (B o) (X o))) (ρ • aux_sym_9505 w.A.toAuxStruct53 U) := by
    have hf := of_nnreal_lem_225 ρ Prod.fst (aux_sym_256 : AuxStruct302 w (aux_sym_7418 × Γ')) _ h_step_41105
    simp only [aux_sym_256, aux_sym_3680] at hf
    exact hf
  have h_step_54226 : aux_sym_1256.aux_sym_34 U (ρ • aux_sym_9505 w.A.toAuxStruct53 U) := fun g hg => by
    rw [smul_comm, aux_sym_9660 (W := w.A.toAuxStruct53) (aux_sym_3104.1 h_step_6070).1.1 g hg]
  have aux_sym_6589 := y.fix X hX
  have r₀ := MeasureDistNs19.aux_sym_2044 h_step_9094 (MeasureDistNs19.aux_lem_3947 (fun _ _ h => congrArg Prod.snd h) (aux_sym_444.fix B hB))
    hF₁.1 aux_sym_6589 (aux_sym_444.mean B hB) hF₁.2
  have r₁ := MeasureDistNs19.aux_sym_2044 h_step_9094 (MeasureDistNs19.aux_lem_3947 (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 aux_sym_6589 (ξ.mean _ hA) hF₁.2
  have r₂ := MeasureDistNs19.aux_sym_2044 h_step_314 (MeasureDistNs19.aux_lem_3947 (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ aux_sym_6589 (ξ.mean _ hA₂) hF₁.2
  have r₃ := MeasureDistNs19.aux_sym_2044 h_step_314
    (MeasureDistNs19.aux_lem_3947 (fun _ _ h => congrArg Prod.snd h) (aux_sym_444.fix _ hB₂)) hF₂ aux_sym_6589 (aux_sym_444.mean _ hB₂) hF₁.2
  have h_step_51130 := (AuxStruct302.box aux_sym_444 y).fix _ hBX
  have h_step_1568 := MeasureDistNs19.aux_lem_3947 (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((AuxStruct302.box aux_sym_444 y).fix _ hV₂)
  have iso := dist_eq_lem_88 hBX.1 hU.1 hiV h_step_51130 h_step_1568 h_step_54226 ((AuxStruct302.box aux_sym_444 y).mean _ hBX)
    ((AuxStruct302.box aux_sym_444 y).mean _ hV₂) hF₁.2
  simp only [AuxStruct302.box, AuxStruct302.auxDef_1428] at iso
  rw [← iso]
  have t₁ := dist_lem_19 (aux_sym_444.Y B ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) (y.Y X)
  have t₂ := dist_lem_19 (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • aux_sym_9505 w.A.toAuxStruct53 U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • aux_sym_9505 w.A.toAuxStruct53 U)
  have t₃ := dist_lem_19 (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • aux_sym_9505 w.A.toAuxStruct53 U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • aux_sym_9505 w.A.toAuxStruct53 U)
  have h_step_45003 := dist_lem_19 (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := dist_lem_19 (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) (y.Y X)
    (aux_sym_444.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ h_step_45003 t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((aux_sym_444.Y B ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U)
          ((aux_sym_444.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * aux_sym_406 τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * aux_sym_406 τ S := by ring

end AuxNs207

end aux_sym_10207
