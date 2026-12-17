module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

namespace MeasureDistNs29

open Classical in
theorem le_of_finset_card_lem_16 {Ω : Type} [Fintype Ω] {E : aux_sym_1797 → Ω} (hE : AuxNs2909 E) (P : Ω → Prop) {τ : ℝ} (h_step_13602 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : aux_sym_297 (fun o => P (E o)) ≤ τ := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hE P, aux_sym_10343.aux_sym_297]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact h_step_13602
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem aux_lem_15813 {Ω T : Type} [Fintype Ω] [Fintype T] {E : aux_sym_1797 → Ω} (hE : AuxNs2909 E) {f : Ω → T}
    (hf : Function.Bijective f) : AuxNs2909 fun o => f (E o) :=
  AuxNs2909.comp hE (aux_lem_18682 (Equiv.ofBijective f hf))

theorem aux_sym_459 {Ω : Type} {Z : aux_sym_1797 → Ω} {x y : w.A.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) := by
  intro g hg
  rw [aux_sym_5795, hx g hg, hy g hg]

theorem aux_eq_lem_3409 {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : aux_sym_1797 → Ω} {Z' : aux_sym_1797 → Ω'} (h_step_29256 : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.aux_sym_181 = 0) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := aux_lem_25551 w.A.prod hx0
  have h0 : AuxNs3846 (0 : w.A.M.F) := aux_lem_25551 w.A.prod aux_sym_6440.aux_sym_8397
  have hN' : AuxNs3846 (x ⊞₂ 0) := by rw [aux_sym_4274]; exact hN
  have h := (dist_eq_lem_155 h_step_29256 hN h0 hN' hx (aux_lem_18798 Z) hy hy').2.2
  rw [aux_sym_3680, aux_sym_4274] at h
  exact h.symm

theorem bijective_of_card_lem {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem aux_sym_9113 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 A :=
  (aux_sym_3104.1 h).1

theorem aux_lem_23373 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 fun o => act (A o) (X o) := by
  have hu := aux_lem_15813 (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (bijective_of_card_lem (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact aux_sym_9113 hu

end MeasureDistNs29

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem of_finset_card_lem_15 {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (h_step_36100 : ∀ d, Function.Bijective fun a => act' a d) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : AuxNs462 ξ S Λ e) : Le act' ξ y (δ + e + Λ * aux_sym_406 τ S) := by
  refine ⟨h_step_36100, fun A X h_step_34477 => ?_⟩
  have hU := MeasureDistNs29.aux_lem_23373 h.1 h_step_34477
  have hU' := MeasureDistNs29.aux_lem_23373 h_step_36100 h_step_34477
  have hpr : aux_sym_297 (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : aux_sym_297 (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      MeasureDistNs29.le_of_finset_card_lem_16 h_step_34477 (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) h_step_13602 (by convert hc)
    exact le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ h_step_13602 hτ₁ hpr
  have h1 := h.2 A X h_step_34477
  have h2 := dist_lem_19 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * aux_sym_406 τ S := by linarith

open Classical in
theorem aux_lem_18612 [Nonempty Δ] {act : Γ → Δ → Γ} {aux_sym_9388 : Δ → Θ → Δ} {h_step_36454 : Γ → Θ → Γ} {ξ : AuxStruct302 w Γ}
    {η : AuxStruct302 w Δ} {y : AuxStruct302 w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le aux_sym_9388 η y β)
    (h_step_16526 : ∀ c, Function.Bijective fun a => h_step_36454 a c) (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_step_36454 p.1 p.2.2) p.2.1 ≠ act p.1 (aux_sym_9388 p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : AuxNs462 ξ S Λ e) : Le h_step_36454 ξ y (2 * α + 2 * β + e + Λ * aux_sym_406 τ S) := by
  refine ⟨h_step_16526, fun A X h_step_34477 => ?_⟩
  obtain ⟨D, hD, h_step_44711⟩ := aux_lem_9289 Δ h_step_34477.1
  have hB0 : AuxNs2909 fun o => (D o, (A o, X o)) := aux_sym_3104.2 ⟨hD, h_step_34477, h_step_44711⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have h_step_24792 : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (h_step_16526 c).1
  have u₀ : AuxNs2909 fun o => (A o, (D o, X o)) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : AuxNs2909 fun o => ((A o, aux_sym_9388 (D o) (X o)), X o) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => ((p.2.1, aux_sym_9388 p.1 p.2.2), p.2.2)) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) h_step_24792)
  have aux_sym_2424 : AuxNs2909 fun o => (act (A o) (aux_sym_9388 (D o) (X o)), (aux_sym_9388 (D o) (X o), X o)) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => (act p.2.1 (aux_sym_9388 p.1 p.2.2), (aux_sym_9388 p.1 p.2.2, p.2.2))) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : AuxNs2909 fun o => (act (h_step_36454 (A o) (X o)) (D o), (D o, X o)) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => (act (h_step_36454 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : AuxNs2909 fun o => (h_step_36454 (A o) (X o), (D o, X o)) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => (h_step_36454 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : AuxNs2909 fun o => ((h_step_36454 (A o) (X o), D o), X o) :=
    MeasureDistNs29.aux_lem_15813 (f := fun p : Δ × Γ × Θ => ((h_step_36454 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (MeasureDistNs29.bijective_of_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) h_step_24792)
  obtain ⟨hA, hX, -⟩ := aux_sym_3104.1 h_step_34477
  obtain ⟨-, hDX, iA⟩ := aux_sym_3104.1 u₀
  have h_step_53841 := (aux_sym_3104.1 u₁).1
  obtain ⟨h_step_53770, h_step_16253, aux_sym_6562⟩ := aux_sym_3104.1 aux_sym_2424
  have h_step_51518 := (aux_sym_3104.1 h_step_16253).1
  obtain ⟨h_step_44638, -, iC⟩ := aux_sym_3104.1 u₃
  obtain ⟨h_step_6807, -, h_step_48170⟩ := aux_sym_3104.1 u₄
  have h_step_35721 := (aux_sym_3104.1 u₅).1
  have aux_sym_5055 := ξ.fix A hA
  have aux_sym_10569 := ξ.fix _ h_step_53770
  have aux_sym_5426 := ξ.fix _ h_step_44638
  have h_step_51104 := ξ.fix _ h_step_6807
  have h_step_53022 : aux_sym_34 (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have h_step_45689 : aux_sym_34 (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have h_step_54146 : aux_sym_34 (fun o => (D o, X o)) (η.Y fun o => aux_sym_9388 (D o) (X o)) :=
    (η.fix _ h_step_51518).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have h_step_12874 : aux_sym_34 (fun o => (aux_sym_9388 (D o) (X o), X o)) (η.Y fun o => aux_sym_9388 (D o) (X o)) :=
    (η.fix _ h_step_51518).mono fun ω ω' h => congrArg Prod.fst h
  have h_step_26080 : aux_sym_34 (fun o => (aux_sym_9388 (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← MeasureDistNs29.aux_eq_lem_3409 iA (ξ.mean A hA) aux_sym_5055 h_step_45689 h_step_53022, aux_sym_7494 (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X :=
    MeasureDistNs29.aux_eq_lem_3409 iA (ξ.mean A hA) aux_sym_5055 h_step_54146 h_step_45689
  have e2 := MeasureDistNs29.aux_eq_lem_3409 aux_sym_6562 (ξ.mean _ h_step_53770) aux_sym_10569 h_step_12874 h_step_26080
  have aux_sym_755 := MeasureDistNs29.aux_eq_lem_3409 iC (ξ.mean _ h_step_44638) aux_sym_5426 h_step_53022 h_step_45689
  have aux_sym_6595 : (ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← MeasureDistNs29.aux_eq_lem_3409 h_step_48170 (ξ.mean _ h_step_6807) h_step_51104 h_step_53022 h_step_45689, aux_sym_7494 (η.Y D),
      MeasureDistNs29.aux_eq_lem_3409 h_step_48170 (ξ.mean _ h_step_6807) h_step_51104 h_step_45689 h_step_53022]
  have h_step_27517 := h₂.2 D X hDX
  have dα := h₁.2 A _ h_step_53841
  have dα' := h₁.2 _ D h_step_35721
  have hpr : aux_sym_297 (fun o => act (A o) (aux_sym_9388 (D o) (X o)) ≠ act (h_step_36454 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_step_36454 p.1 p.2.2) p.2.1 ≠ act p.1 (aux_sym_9388 p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : aux_sym_297 (fun o => act (h_step_36454 (A o) (X o)) (D o) ≠ act (A o) (aux_sym_9388 (D o) (X o))) ≤ τ :=
      MeasureDistNs29.le_of_finset_card_lem_16 u₀ (fun p : Γ × Δ × Θ => act (h_step_36454 p.1 p.2.2) p.2.1 ≠ act p.1 (aux_sym_9388 p.2.1 p.2.2))
        h_step_13602 (by convert hc)
    exact le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => ne_comm)) hp
  have aux_sym_1133 := hM _ _ h_step_53770 h_step_44638 τ h_step_13602 hτ₁ hpr
  have m1 := dist_lem_19 (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)
  have aux_sym_1112 := dist_lem_19 (ξ.Y A ⊞₂ η.Y fun o => aux_sym_9388 (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (aux_sym_9388 (D o) (X o))) ⊞₂ η.Y fun o => aux_sym_9388 (D o) (X o)) (y.Y X)
  have aux_sym_9946 := dist_lem_19 (ξ.Y fun o => act (A o) (aux_sym_9388 (D o) (X o))) ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_step_36454 (A o) (X o)) (D o)) ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)
  have aux_sym_3185 := dist_lem_19 (ξ.Y fun o => act (h_step_36454 (A o) (X o)) (D o)) ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_step_36454 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have aux_sym_8362 := dist_lem_19 (ξ.Y (fun o => act (h_step_36454 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 aux_sym_3185
  rw [dist_self, add_zero] at aux_sym_1112 aux_sym_9946 aux_sym_8362
  rw [dist_comm] at dα'
  have h_step_14953 : dist ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact h_step_27517
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (dist_eq_lem_88 h_step_34477.1 hD.1 h_step_44711.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact MeasureDistNs29.aux_sym_459 (aux_sym_5055.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine MeasureDistNs29.aux_sym_459 (h_step_51104.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean _ h_step_6807, y.mean X hX, add_zero]
  rw [hcan, e0, ← aux_sym_6595]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (aux_sym_9388 (D o) (X o))) ⊞₂ η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (aux_sym_9388 (D o) (X o))) ⊞₂ ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_step_36454 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * aux_sym_406 τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (h_step_36454 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => aux_sym_9388 (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (h_step_36454 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [aux_sym_755]
        linarith
    _ = 2 * α + 2 * β + e + Λ * aux_sym_406 τ S := by ring

end AuxNs207

end aux_sym_10207
