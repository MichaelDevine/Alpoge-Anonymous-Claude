module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureNumberFieldNs2
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_290 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem zmod_lt_lem_5 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    zmodDef_290 h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem zmod_lt_lem {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (zmodDef_290 h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem eq_of_zmod_lem_17 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (zmodDef_290 h (a, u)).1.val = a.val := by
  rw [zmod_lt_lem_5, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem eq_of_zmod_lem_104 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((zmodDef_290 h).symm (x, u)).1.val = x.val := by
  rw [zmod_lt_lem, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def auxDef_10805 {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def aux_sym_2044 {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((auxDef_10805 σ z.1).1, z.2), (auxDef_10805 σ z.1).2)
  invFun y := ((auxDef_10805 σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem aux_lem_13953 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : aux_sym_1797 → D → α) (W : aux_sym_1797 → D → β) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ) (h : AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V)) :
    AuxNs2909 (aux_sym_352 (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := aux_sym_1069.aux_lem_17925 h (aux_sym_2044 (D := D) (Γ := Γ) σ)
  exact aux_sym_1069.aux_sym_9113 (E := fun o => (aux_sym_2044 (D := D) (Γ := Γ) σ (aux_sym_352 (aux_sym_352 X W) V o)).1)
    (E' := fun o => (aux_sym_2044 (D := D) (Γ := Γ) σ (aux_sym_352 (aux_sym_352 X W) V o)).2) h1

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem sum_le_lem_240 (A : D → aux_sym_1797 → Prop) : aux_sym_297 (fun o => ∃ j, A j o) ≤ ∑ j, aux_sym_297 (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold aux_sym_297
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem le_of_zmod_lem_23 {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : aux_sym_1797 → ZMod q₂} (hE : AuxNs2909 E) :
    aux_sym_297 (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [aux_sym_1069.aux_eq_lem_2616 hE (fun u => ¬ u.val < q₁)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem aux_lem_29263 {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem card_le_lem_315 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : aux_sym_8728 D q₁ → Θ → aux_sym_8728 D q₂),
      ∀ (X : aux_sym_1797 → aux_sym_8728 D q₁) (W : aux_sym_1797 → Θ) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) →
        AuxNs2909 (aux_sym_352 (fun o => f (X o) (W o)) V) ∧
          aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (zmodDef_290 h (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_step_50509
  refine ⟨aux_lem_13953 (zmodDef_290 h) X W V h_step_50509, ?_⟩
  have hW : AuxNs2909 W := aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_9113 h_step_50509)
  have h_step_14214 : ∀ j, AuxNs2909 fun o => W o j := fun j => ((aux_iff_lem_1763 (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ aux_sym_297 (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        aux_le_lem_857 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (eq_of_zmod_lem_17 h _ _ hlt)⟩
    _ ≤ ∑ j, aux_sym_297 (fun o => ¬ (W o j).val < q₁) := sum_le_lem_240 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => le_of_zmod_lem_23 h (h_step_14214 j)
    _ = _ := aux_lem_29263

theorem card_le_lem_371 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : aux_sym_8728 D q₂ → Θ → aux_sym_8728 D q₁),
      ∀ (X : aux_sym_1797 → aux_sym_8728 D q₂) (W : aux_sym_1797 → Θ) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) →
        AuxNs2909 (aux_sym_352 (fun o => f (X o) (W o)) V) ∧
          aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((zmodDef_290 h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_step_50509
  refine ⟨aux_lem_13953 (zmodDef_290 h).symm X W V h_step_50509, ?_⟩
  have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 h_step_50509)
  have h_step_22776 : ∀ j, AuxNs2909 fun o => X o j := fun j => ((aux_iff_lem_1763 (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ aux_sym_297 (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        aux_le_lem_857 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (eq_of_zmod_lem_104 h _ _ hlt)⟩
    _ ≤ ∑ j, aux_sym_297 (fun o => ¬ (X o j).val < q₁) := sum_le_lem_240 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => le_of_zmod_lem_23 h (h_step_22776 j)
    _ = _ := aux_lem_29263

end aux_sym_10207.AuxNs205.MeasureNumberFieldNs2

end
