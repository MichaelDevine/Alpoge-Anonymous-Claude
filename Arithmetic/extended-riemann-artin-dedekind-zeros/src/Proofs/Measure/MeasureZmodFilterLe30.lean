module

public import Proofs.Measure.MeasureZmodPrime136

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {Γ Δ Θ : Type}

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg
theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := measureReal_mono h
theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B :=
  congrArg aux_sym_297 (funext fun ω => propext (h ω))
theorem aux_eq_zero_lem_490 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬A ω) : aux_sym_297 A = 0 := by simp [aux_sym_297, h]
theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} {b c : ℝ} (hb : aux_sym_297 B ≤ b) (hc : aux_sym_297 C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : aux_sym_297 A ≤ b + c :=
  calc aux_sym_297 A ≤ aux_sym_297 fun ω => B ω ∨ C ω :=
        aux_le_lem_3747 fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ aux_sym_297 B + aux_sym_297 C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem aux_le_lem_3054 {B C : aux_sym_1797 → Prop} {b c : ℝ} (hb : aux_sym_297 B ≤ b) (hc : aux_sym_297 C ≤ c) :
    aux_sym_297 (fun ω => B ω ∨ C ω) ≤ b + c :=
  aux_le_lem_2945 hb hc fun _ hB hC h => h.elim hB hC
theorem aux_ne_lem_248 (Z Z' : aux_sym_1797 → Γ) : aux_sym_297 (fun ω => Z ω ≠ Z' ω) = aux_sym_297 fun ω => Z' ω ≠ Z ω :=
  aux_eq_lem_4678 fun _ => ne_comm

macro "w539688" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [aux_sym_352, aux_sym_76, aux_sym_1850, aux_sym_4713, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ e => e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem aux_lem_5839 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Z'' : aux_sym_1797 → Θ} (h : auxDef_10189 Z Z')
    (h' : auxDef_10189 Z' Z'') : auxDef_10189 Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem aux_lem_27302 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Z'' : aux_sym_1797 → Θ} (h : auxDef_10189 Z Z'')
    (h' : auxDef_10189 Z' Z'') : auxDef_10189 (aux_sym_352 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem aux_lem_16945 [Nonempty Γ] {f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem of_zmod_lem_250 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) : auxDef_10189 X (aux_sym_1850 X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem aux_lem_28188 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z) :
    Indep Y Z' := h.mono hY (aux_lem_22342 Z')
theorem aux_lem_22720 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z') :
    Indep Z Y := (aux_lem_28188 h.symm hY).symm
theorem aux_lem_9066 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} (h : Indep Z₁ (aux_sym_352 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (aux_sym_352 Z₁ Z₂) := (h.aux_lem_58 h').1.symm
theorem aux_lem_10183 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 E) (h' : AuxNs2909 E')
    (hi : Indep E E') : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E)
    (h : Indep E Z) (hf : auxDef_10189 f Z) :
    AuxNs2909 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := aux_lem_16945 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.aux_sym_4519 hE fun z => Equiv.addRight (κ z)
theorem aux_lem_11754 [Fintype Γ] [AddCommGroup Γ] {E f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E)
    (h : Indep E Z) (hf : auxDef_10189 f Z) :
    AuxNs2909 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem of_zmod_lem_109 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X)
    (h : Indep X Z) (hV : auxDef_10189 V Z) : AuxNs2909 (aux_sym_76 X V) ∧ Indep (aux_sym_76 X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem aux_lem_22646 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    AuxNs2429 E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem aux_lem_20895 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : Indep B A)
    (hE : auxDef_10189 E A) : AuxNs6388 A (aux_sym_352 B E) E := by
  have h_step_4305 : Loc E := h.2.1.aux_decl_1006 hE
  refine ⟨h.2.1, h.1.aux_sym_352 h_step_4305, h_step_4305, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : aux_sym_297 (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        aux_sym_297 (fun ω => B ω = b) * aux_sym_297 fun ω => A ω = c ∧ E ω = e :=
      aux_sym_1069.aux_eq_lem_14729 (h.mono (aux_lem_22342 B) (aux_lem_27302 (aux_lem_22342 A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (aux_lem_22342 B) hE).2.2 b e
    have l : aux_sym_297 (fun ω => A ω = c ∧ aux_sym_352 B E ω = (b, e) ∧ E ω = e) =
        aux_sym_297 fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      aux_eq_lem_4678 fun ω => by simp only [aux_sym_352, Prod.mk.injEq]; tauto
    have r : aux_sym_297 (fun ω => aux_sym_352 B E ω = (b, e) ∧ E ω = e) = aux_sym_297 fun ω => B ω = b ∧ E ω = e :=
      aux_eq_lem_4678 fun ω => by simp only [aux_sym_352, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : aux_sym_297 (fun ω => A ω = c ∧ aux_sym_352 B E ω = (b, e') ∧ E ω = e) = 0 :=
      aux_eq_zero_lem_490 fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : aux_sym_297 (fun ω => aux_sym_352 B E ω = (b, e') ∧ E ω = e) = 0 :=
      aux_eq_zero_lem_490 fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem aux_lem_16378 [Fintype Γ] {A : aux_sym_1797 → Δ} {B : aux_sym_1797 → Θ} {V E₀ : aux_sym_1797 → Γ} (h : Indep A B)
    (hV : auxDef_10189 V A) (h₀ : AuxNs2909 E₀) : ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep (aux_sym_352 E A) B ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.aux_sym_352 h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : aux_sym_1797 => () :=
    of_finset_lem_76 hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := finset_le_lem_22 (h.1.aux_decl_1006 hV) h₀ hc I
  have hAB : Indep (aux_sym_9859 U) (aux_sym_352 A B) :=
    of_finset_lem_76 (aux_sym_1069.of_finset_lem_354 U) hI hU.symm
  refine ⟨E, hE, (hAB.aux_lem_58 h).1.mono (fun ω ω' e => ?_) (aux_lem_22342 B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem zmod_eq_lem_6 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) :
    ((aux_sym_1850 X ω : ℤ) : ZMod q) = X ω := by simp [aux_sym_1850]
theorem le_of_zmod_lem_53 {q : ℕ} (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : (0 : ℝ) ≤ (aux_sym_1850 X ω : ℝ) := by
  unfold aux_sym_1850; positivity
theorem le_of_zmod_lem_32 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : (aux_sym_1850 X ω : ℝ) ≤ q := by
  unfold aux_sym_1850; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem le_of_zmod_lem_42 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : |(aux_sym_1850 X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (le_of_zmod_lem_53 X ω)).trans_le (le_of_zmod_lem_32 X ω)

end aux_sym_4249.aux_sym_1256.AuxNs1721
