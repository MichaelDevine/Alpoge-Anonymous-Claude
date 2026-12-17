module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureNumberFieldZmodLt2
public import Proofs.Measure.MeasureGaloisNumberFieldEq143
public import Proofs.Measure.MeasureNumberFieldNnreal4
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_lem_34 (w : AuxNs1686 L) {κ ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ aux_sym_4014 (pos α)) (h_step_46620 : s ∣ ω) (o : aux_sym_1797) (j : w.D) :
    (auxDef_14196 w X pos W α o j).val % s =
      (ZMod.castHom h_step_46620 (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : auxDef_14196 w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (aux_sym_4014 (pos α))) := by
    simp [auxDef_14196, auxDef_3892, zmodDef_268, aux_eq_lem_9834, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem finset_card_le_lem_59 (w : AuxNs1686 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos aux_sym_8806 : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective aux_sym_8806) (hdisj : ∀ α β, pos α ≠ aux_sym_8806 β) (s : ℕ)
    (hs : ∀ α, s ∣ aux_sym_4014 (pos α) ∧ s ∣ aux_sym_4014 (aux_sym_8806 α)) [∀ α, NeZero (aux_sym_4014 (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω) (h_step_16836 : AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o)))) (h_step_46620 : s ∣ ω) :
    ∃ (X₀ : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))) (Z : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 (pos α) / s)),
      AuxNs2909 (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        AuxNs2909 (fun o => ((fun α => finsetDef_300 w S X₀ (auxDef_14196 w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, AuxNs2909 (fun o α => finsetDef_300 w S X₀ (auxDef_14196 w X pos W) α o)) ∧
      ∀ α, aux_sym_297 (fun o => w.algHomDef_175 1 (auxDef_14196 w X pos W α) o ≠ w.algHomDef_175 1 (X₀ α) o + (s : 𝓞 L) * w.algHomDef_175 1 (Z α) o) ≤
        Fintype.card w.D * (aux_sym_4014 (aux_sym_8806 α) : ℝ) / aux_sym_4014 (pos α) := by
  classical
  have h_step_12408 : ∀ α, NeZero (aux_sym_4014 (aux_sym_8806 α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < aux_sym_4014 (aux_sym_8806 α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (aux_sym_4014 (aux_sym_8806 α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have h_step_51784 := (aux_sym_3104 (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp h_step_16836
  obtain ⟨h_step_45997, h_step_29740, h_step_43255⟩ := h_step_51784
  obtain ⟨aux_sym_9152, h_step_16104, h_step_21673⟩ := aux_lem_9289 (∀ α, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α) / s))
    (Z := aux_sym_352 (fun o γ => X γ o) (fun o α => W α o)) h_step_16836.1
  have h_step_20630 : Indep aux_sym_9152 (fun o γ => X γ o) := h_step_21673.mono (aux_lem_22342 _) (aux_sym_10186 _ _)
  have h_step_28865 : Indep aux_sym_9152 (fun o α => W α o) := h_step_21673.mono (aux_lem_22342 _) (aux_sym_2975 _ _)
  have h_step_35537 : AuxNs2909 (fun o α => X (pos α) o) := AuxNs6740.aux_lem_2270 aux_sym_4014 pos hpos X h_step_45997
  have h_step_55675 : auxDef_10189 (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have h_step_33538 : AuxNs2909 (aux_sym_352 (fun o α => X (pos α) o) aux_sym_9152) :=
    aux_sym_3104.mpr ⟨h_step_35537, h_step_16104, (h_step_20630.mono (aux_lem_22342 _) h_step_55675).symm⟩
  have h_step_36165 : Indep (aux_sym_352 aux_sym_9152 (fun o γ => X γ o)) (fun o α => W α o) := (Indep.aux_lem_58 h_step_21673 h_step_43255).1
  have h_step_33858 : Indep (aux_sym_352 (fun o α => X (pos α) o) aux_sym_9152) (fun o α => W α o) :=
    h_step_36165.mono (fun o o' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (aux_lem_22342 _)
  have hTR : AuxNs2909 (aux_sym_352 (fun o α => auxDef_14196 w X pos W α o) aux_sym_9152) := by
    have := (Indep.aux_sym_4519 h_step_33538 h_step_33858 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 (pos α)) (-(aux_sym_1850 (w.aux_decl_33 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨h_step_73, -, h_step_50629⟩ := aux_sym_3104.mp hTR
  have hXZ : AuxNs2909 (aux_sym_352 (fun o α => (zmodDef_264 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α) : aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α))))
      (fun o α => (zmodDef_254 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α) : aux_sym_8728 w.D (aux_sym_4014 (pos α) / s)))) :=
    AuxNs6740.aux_lem_30689 s (fun α => aux_sym_4014 (pos α)) (fun α => aux_sym_4014 (aux_sym_8806 α)) hs
      (T := auxDef_14196 w X pos W) (R := fun α o => aux_sym_9152 o α) hTR
  have h_step_1523 : ∀ S : Finset κ, AuxNs2909 (aux_sym_352 (fun o (a : {α // α ∈ S}) => auxDef_14196 w X pos W a o)
      (aux_sym_352 (fun o (a : {α // α ∉ S}) => (zmodDef_264 s (auxDef_14196 w X pos W a o) (aux_sym_9152 o a) : aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a))))
        (fun o (a : {α // α ∉ S}) =>
          (zmodDef_254 s (auxDef_14196 w X pos W a o) (aux_sym_9152 o a) : aux_sym_8728 w.D (aux_sym_4014 (pos a) / s))))) := by
    intro S
    have hP : AuxNs2909 (aux_sym_352 (fun o (a : {α // α ∈ S}) => auxDef_14196 w X pos W a o)
        (aux_sym_352 (fun o (a : {α // α ∉ S}) => auxDef_14196 w X pos W a o) (fun o (a : {α // α ∉ S}) => aux_sym_9152 o a))) := by
      let p : ((∀ α, aux_sym_8728 w.D (aux_sym_4014 (pos α))) × (∀ α, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α) / s))) →+
          ((∀ a : {α // α ∈ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) × ((∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) ×
            (∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (aux_lem_30302 p hp)
      exact this
    exact AuxNs6740.aux_lem_18235 s (fun a : {α // α ∉ S} => aux_sym_4014 (pos a)) (fun a => aux_sym_4014 (aux_sym_8806 a))
      (fun a => hs a) (T := fun a o => auxDef_14196 w X pos W a o) (R := fun a o => aux_sym_9152 o a) _ hP
  refine ⟨fun α o => zmodDef_264 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α),
    fun α o => zmodDef_254 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α), ?_, ?_, ?_, ?_⟩
  ·
    have aux_sym_7253 : AuxNs2909 (aux_sym_352 (fun o α => W α o) aux_sym_9152) := aux_sym_3104.mpr ⟨h_step_29740, h_step_16104, h_step_28865.symm⟩
    have h_step_46602 : Indep (aux_sym_352 (fun o α => W α o) aux_sym_9152) (fun o γ => X γ o) := by
      have h1 : Indep aux_sym_9152 (aux_sym_352 (fun o α => W α o) (fun o γ => X γ o)) :=
        h_step_21673.mono (aux_lem_22342 _) (fun o o' h => by
          simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.aux_lem_58 h1 h_step_43255.symm).1.mono (fun o o' h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (aux_lem_22342 _)
    have h_step_45126 := (Indep.aux_sym_4519 aux_sym_7253 h_step_46602 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (zmodDef_264 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α) : aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 α)))) := by
      refine (h_step_45126.mono ?_ (aux_lem_22342 _)).symm
      intro o o' h
      simp only [aux_sym_352, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [zmodDef_264]
      rw [zmod_lem_34 w X pos W α (hs α).1 h_step_46620 o j, zmod_lem_34 w X pos W α (hs α).1 h_step_46620 o' j, h1, h.2]
    exact aux_sym_3104.mpr ⟨h_step_45997, aux_sym_9113 hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := h_step_1523 S
    let q : ((∀ a : {α // α ∈ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) × ((∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a))) ×
        (∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) × (∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a)))) ×
          aux_sym_8728 w.D (aux_sym_4014 (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (aux_lem_30302 q hq)
    exact AuxNs6740.of_finset_lem_333 w S (fun α o => zmodDef_264 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α))
      (auxDef_14196 w X pos W) (fun o => zmodDef_254 s (auxDef_14196 w X pos W α₀ o) (aux_sym_9152 o α₀)) h2
  · intro S
    have hV := h_step_1523 S
    let q : ((∀ a : {α // α ∈ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) × ((∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a))) ×
        (∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, aux_sym_8728 w.D (aux_sym_4014 (pos a))) × (∀ a : {α // α ∉ S}, aux_sym_8728 w.D (aux_sym_4014 (aux_sym_8806 a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (aux_lem_30302 q hq)
    exact AuxNs6740.of_finset_lem_43 w S (fun α o => zmodDef_264 s (auxDef_14196 w X pos W α o) (aux_sym_9152 o α))
      (auxDef_14196 w X pos W) h2
  · intro α
    have h_step_43449 : AuxNs2909 (auxDef_14196 w X pos W α) := (aux_iff_lem_1763.mp h_step_73).1 α
    have h_step_15362 : AuxNs2909 (fun o => aux_sym_9152 o α) := (aux_iff_lem_1763 (E := fun α o => aux_sym_9152 o α)).mp h_step_16104 |>.1 α
    have h_step_209 : Indep (auxDef_14196 w X pos W α) (fun o => aux_sym_9152 o α) :=
      h_step_50629.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact card_le_lem_234 (w.aux_decl_33 1) (hs α).1 (hs α).2 h_step_43449 h_step_15362 h_step_209

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
