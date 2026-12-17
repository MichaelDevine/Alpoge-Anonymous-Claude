module
public import Proofs.Measure.MeasureGaloisNumberFieldEq76
public import Proofs.Measure.MeasureGaloisNumberField224

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1393
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionDef_42 {ι : Type} (aux_sym_4 aux_sym_6050 aux_sym_10119 : ℕ) : Option (Option ι) → ℕ
  | none => aux_sym_4
  | some none => aux_sym_6050
  | some (some _) => aux_sym_10119

instance h_step_39405 {ι : Type} {aux_sym_4 aux_sym_6050 aux_sym_10119 : ℕ} [NeZero aux_sym_4] [NeZero aux_sym_6050] [NeZero aux_sym_10119] :
    ∀ i : Option (Option ι), NeZero (optionDef_42 aux_sym_4 aux_sym_6050 aux_sym_10119 i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def optionDef_43 {D ι : Type} {aux_sym_4 aux_sym_6050 aux_sym_10119 : ℕ} (U : aux_sym_1797 → aux_sym_8728 D aux_sym_4) (Y : aux_sym_1797 → aux_sym_8728 D aux_sym_6050) (T : ι → aux_sym_1797 → aux_sym_8728 D aux_sym_10119) :
    ∀ i : Option (Option ι), aux_sym_1797 → aux_sym_8728 D (optionDef_42 aux_sym_4 aux_sym_6050 aux_sym_10119 i)
  | none => U
  | some none => Y
  | some (some z) => T z

def auxDef_6637 (D ι : Type) (aux_sym_4 aux_sym_6050 aux_sym_10119 : ℕ) :
    (aux_sym_8728 D aux_sym_4 × aux_sym_8728 D aux_sym_6050 × (ι → aux_sym_8728 D aux_sym_10119)) ≃ ∀ i : Option (Option ι), aux_sym_8728 D (optionDef_42 aux_sym_4 aux_sym_6050 aux_sym_10119 i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem aux_lem_23623 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {aux_sym_4 aux_sym_6050 aux_sym_10119 : ℕ}
    [NeZero aux_sym_4] [NeZero aux_sym_6050] [NeZero aux_sym_10119] (U : aux_sym_1797 → aux_sym_8728 D aux_sym_4) (Y : aux_sym_1797 → aux_sym_8728 D aux_sym_6050) (T : ι → aux_sym_1797 → aux_sym_8728 D aux_sym_10119)
    (h : AuxNs2909 fun ω => (U ω, Y ω, fun z => T z ω)) : AuxNs2909 fun ω i => optionDef_43 U Y T i ω := by
  have h' := aux_lem_17925 h (auxDef_6637 D ι aux_sym_4 aux_sym_6050 aux_sym_10119)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem zmod_eq_lem_12 {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem aux_lem_24083 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {aux_sym_10766 aux_sym_4386 aux_sym_1700 : ℕ}
    [NeZero aux_sym_10766] [NeZero aux_sym_4386] [NeZero aux_sym_1700] (X : aux_sym_1797 → aux_sym_8728 E.w.D aux_sym_10766) (Y : aux_sym_1797 → aux_sym_8728 E.w.D aux_sym_4386)
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D aux_sym_1700) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D aux_sym_4386)
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    AuxNs2909 fun ω => (E.aux_sym_10502 X Y ω, Y ω, fun z => T z ω) := by
  let e : ((aux_sym_8728 E.w.D aux_sym_10766 × aux_sym_8728 E.w.D aux_sym_4386 × aux_sym_8728 E.w.D aux_sym_1700 × (ι → aux_sym_8728 E.w.D aux_sym_4386)) × aux_sym_8728 E.w.D aux_sym_1700) ≃
      ((aux_sym_8728 E.w.D aux_sym_10766 × aux_sym_8728 E.w.D aux_sym_4386 × (ι → aux_sym_8728 E.w.D aux_sym_4386)) × (aux_sym_8728 E.w.D aux_sym_1700 × aux_sym_8728 E.w.D aux_sym_1700)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod aux_sym_10766), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod aux_sym_10766), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := aux_lem_17925 hU e
  exact aux_sym_9113 (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem aux_lem_12189 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    AuxNs2909 fun ω => (E.aux_sym_10502 X Y ω,
      E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, zmod_eq_lem_12 d]
    abel
  let e₂ : ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, zmod_eq_lem_12 d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := aux_lem_17925 hU e₂
  have h₂ : AuxNs2909 fun ω => (E.aux_sym_10502 X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    aux_sym_9113 (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := MeasureGaloisNs151.aux_lem_24174 E r e (E.aux_sym_10502 X Y) Y₀ H' T aux_sym_8919 h₂
  have hr : E.zmodDef_105 r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have aux_sym_8177 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ aux_sym_8919
    have hres : E.aux_sym_81 r Y₀ = E.aux_sym_81 r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [zmod_eq_lem_137 E r aux_sym_8177, zmod_eq_lem_137 E r (aux_sym_8177.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.aux_sym_81 r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.aux_sym_81 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end aux_sym_10207.AuxNs3964.AuxNs1393

end
