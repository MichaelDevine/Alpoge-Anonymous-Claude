module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberField285
public import Proofs.Measure.MeasureGaloisNumberFieldLe388
public import Proofs.Measure.MeasureIntegralGaloisLe8
public import Proofs.Measure.MeasureNumberFieldNnreal4
public import Proofs.General.AuxLemmas1408

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs50

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

theorem log_le_lem_782 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos aux_sym_4786
  push_cast at h2
  nlinarith

theorem aux_lem_25797 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : aux_sym_1797 → (A × B) × C} (h : AuxNs2909 Z) :
    AuxNs2909 (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact aux_sym_1069.aux_lem_17925 h e

theorem aux_lem_19588 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : aux_sym_1797 → (A × B) × C}
    (h : AuxNs2909 Z) (f : B → A) : AuxNs2909 (aux_sym_352 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact aux_sym_1069.aux_sym_9113 h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def aux_sym_9156 (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem aux_injective_lem_219 {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (aux_sym_9156 pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [aux_sym_9156, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem aux_lem_2022 (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 D (aux_sym_4014 γ)) (h : AuxNs2909 (fun o γ => X γ o)) :
    AuxNs2909 (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740.aux_lem_2270 aux_sym_4014 (aux_sym_9156 pos α₀ y) (aux_injective_lem_219 hpos hy) X h
  let e : (∀ β, aux_sym_8728 D (aux_sym_4014 (aux_sym_9156 pos α₀ y β))) ≃
      ((aux_sym_8728 D (aux_sym_4014 (pos α₀)) × aux_sym_8728 D (aux_sym_4014 y)) × ∀ α : {α // α ≠ α₀}, aux_sym_8728 D (aux_sym_4014 (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact aux_sym_1069.aux_lem_17925 h1 e

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs50

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs634.aux_sym_667 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (h_step_44466 : L ≃ₐ[ℚ] L) (aux_sym_5701 : AuxNs634 I h_step_44466) (q : ℕ), 2 * auxDef_5197 sc g ≤ q →
      (w.res p).aux_sym_83 aux_sym_5701.E.cur.D.aux_sym_228 OnePoint.infty q ≤ aux_sym_5701.E.aux_sym_7097 (6 * aux_sym_5701.E.aux_sym_2174 * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := number_field_alg_hom_ne_zero_lem hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g aux_sym_5427 σ p κ h_step_36221 h_step_21545 K ν h_step_8475 h_step_13010 aux_sym_4014 aux_sym_6111 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_44466 aux_sym_5701 q hq
  have hx0 : pos α₀ = x := I.fld_1122
  subst hx0
  have h_step_49552 : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.fld_1559
    calc (100 : ℝ) ≤ aux_sym_5427 := h
      _ ≤ aux_sym_5427 ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card aux_sym_5701.C := by
    have aux_sym_8036 : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr aux_sym_8036
    have hpos : 0 < Fintype.card aux_sym_5701.C := Fintype.card_pos_iff.mpr ⟨aux_sym_5701.D.c₀⟩
    have h1 := aux_sym_5701.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC aux_sym_5701.D.c₀
  have hu : p.1.ι (aux_sym_5701.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : aux_sym_5701.E.aux_sym_7877.τ = σ := aux_sym_5701.hE.1
    have key : p.1.ι (aux_sym_5701.E.aux_sym_7877.τ • aux_sym_5701.E.ul w₀) = p.1.ι (aux_sym_5701.E.aux_sym_7877.τ • aux_sym_5701.E.ul aux_sym_5701.E.c₀) := by
      rw [hτ, K.frob, K.frob, aux_sym_5701.E.fld_1501, aux_sym_5701.aux_sym_7830, h0, map_zero]
    have := aux_sym_5701.E.inj key
    rw [aux_sym_5701.fld_2551] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((aux_sym_5701.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    MeasureGaloisNs50.log_le_lem_782 h_step_49552 (NumberField.house_nonneg _) (aux_sym_5701.D.aux_sym_7599 w₀)
  have hDX : aux_sym_5701.D.aux_sym_7877.X = X (pos α₀) := aux_sym_5701.hD.2.2.1
  have h_step_3358 : aux_sym_5701.D.aux_sym_7877.U (.inr ()) = X y := aux_sym_5701.hD.2.2.2.2.2.1
  have h_step_37732 : aux_sym_5701.E.aux_sym_7877.X = X (pos α₀) := aux_sym_5701.hE.2.2.1
  have hT := MeasureGaloisNs50.aux_lem_2022 aux_sym_4014 I.aux_sym_6711 (α₀ := α₀) I.fld_915 X I.aux_sym_4795
  have h_step_832 : AuxNs2909 (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α.1) o),
      aux_sym_5701.D.aux_sym_7877.X o, aux_sym_5701.D.Y o)) := by
    have h := MeasureGaloisNs50.aux_lem_25797 hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.aux_sym_6711.ne α.2) _ _
    simp only [e1, aux_sym_2505.Y, hDX, h_step_3358]
    exact h
  have h_step_50952 : AuxNs2909 (fun t α => Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α) t) := by
    have hb := MeasureGaloisNs50.aux_lem_19588 hT
      (fun b => zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 (pos α₀)) (aux_sym_5701.D.ul w₀ * aux_sym_1850 (w.aux_decl_33 1) b))
    have h_step_12402 : aux_sym_5701.D.aux_sym_3073 w₀ = fun o => X (pos α₀) o + zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 (pos α₀)) (aux_sym_5701.D.ul w₀ * aux_sym_1850 (w.aux_decl_33 1) (X y o)) := by
      funext o
      simp only [aux_sym_2505.aux_sym_3073, aux_sym_2505.Y, hDX, h_step_3358]
      rfl
    have hb' : AuxNs2909 (aux_sym_352 (aux_sym_5701.D.aux_sym_3073 w₀) (AuxNs6814.auxDef_259 (fun α => X (pos α)) α₀)) := by
      rw [h_step_12402]; exact hb
    have h2 := AuxNs6814.aux_lem_19530 (fun α => X (pos α)) α₀ hb'
    have h_step_55675 := Function.update_comp_eq_of_injective' X I.aux_sym_6711 α₀ (aux_sym_5701.D.aux_sym_3073 w₀)
    have he : (fun t α => Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (aux_sym_5701.D.aux_sym_3073 w₀) α t := by
      funext t α; exact congrFun (congrFun h_step_55675 α) t
    rw [he]; exact h2
  have hus : aux_sym_5701.aux_decl_79 w₀ = K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α)) := aux_sym_5701.fld_109 _ h_step_50952
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g aux_sym_5427 σ p κ K α₀ (fun α => aux_sym_4014 (pos α))
    (K.aux_lem_28808 fun α => I.ok.2 (pos α)) I.fld_2778 (fun α => Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α))
    (aux_sym_4014 y) aux_sym_5701.D.aux_sym_7877.X aux_sym_5701.D.Y I.fld_1929 (by exact_mod_cast I.ratio) h_step_832 (aux_sym_5701.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (aux_sym_5701.D.aux_sym_3073 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : aux_sym_6129 (w.auxDef_6224 p (aux_sym_5701.aux_decl_79 w₀)) (aux_sym_5701.E.aux_sym_7528 aux_sym_5701.E.aux_sym_7877.X) ≤ 6 * aux_sym_5701.E.aux_sym_2174 * √sc.T := by
    rw [hus, h_step_37732, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * aux_sym_5701.E.aux_sym_2174 * √sc.T := by
    have h_step_256 := zpow_nonneg aux_sym_4786.le (-9 : ℤ)
    unfold aux_sym_2505.aux_sym_2174
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h_step_256)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, h_step_47763, hpr, hxn⟩ := aux_sym_5701.aux_lem_15606 w₀
  have h_step_40243 : aux_sym_297 (fun o => V₀ o ≠ aux_sym_5701.E.aux_sym_7877.V none o + aux_sym_5701.E.ul w₀ * aux_sym_5701.E.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [aux_sym_5701.aux_sym_7830]; exact hpr
  exact aux_sym_5701.E.aux_le_lem_4526 w₀ V₀ h_step_47763 h_step_40243 (aux_sym_5701.aux_decl_79 w₀) hxn _ hθ₀ hθ q hq

end aux_sym_9833.Field.AuxNs305.AuxNs6869
