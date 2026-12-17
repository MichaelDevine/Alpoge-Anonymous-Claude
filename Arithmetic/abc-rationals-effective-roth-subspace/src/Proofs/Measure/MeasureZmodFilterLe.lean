module

public import Proofs.Measure.MeasureZmodPrime48

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {Γ Δ Θ : Type}

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg
theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := measureReal_mono h
theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B := congrArg aux_sym_297 (funext fun ω => propext (h ω))
theorem aux_eq_zero_lem_490 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬A ω) : aux_sym_297 A = 0 := by
  rw [aux_sym_297, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} {b c : ℝ} (hb : aux_sym_297 B ≤ b) (hc : aux_sym_297 C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    aux_sym_297 A ≤ b + c :=
  calc aux_sym_297 A ≤ aux_sym_297 fun ω => B ω ∨ C ω := aux_le_lem_3747 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ aux_sym_297 B + aux_sym_297 C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem aux_le_lem_3054 {B C : aux_sym_1797 → Prop} {b c : ℝ} (hb : aux_sym_297 B ≤ b) (hc : aux_sym_297 C ≤ c) : aux_sym_297 (fun ω => B ω ∨ C ω) ≤ b + c :=
  aux_le_lem_2945 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem aux_ne_lem_248 (Z Z' : aux_sym_1797 → Γ) : aux_sym_297 (fun ω => Z ω ≠ Z' ω) = aux_sym_297 fun ω => Z' ω ≠ Z ω := aux_eq_lem_4678 fun _ => ne_comm

macro "w539688" : tactic =>
  `(tactic| (intro ω ω' h; simp only [aux_sym_352, aux_sym_76, aux_sym_1850, aux_sym_4713, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem aux_lem_22342 (Z : aux_sym_1797 → Γ) : auxDef_10189 Z Z := fun _ _ h => h
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ h => congrArg Prod.fst h
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := fun _ _ h => congrArg Prod.snd h
theorem aux_lem_5839 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Z'' : aux_sym_1797 → Θ} (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z'') : auxDef_10189 Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem aux_lem_27302 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Z'' : aux_sym_1797 → Θ} (h : auxDef_10189 Z Z'') (h' : auxDef_10189 Z' Z'') :
    auxDef_10189 (aux_sym_352 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem aux_lem_16945 [Nonempty Γ] {f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem of_zmod_lem_250 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) : auxDef_10189 X (aux_sym_1850 X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem aux_lem_28188 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z) : Indep Y Z' :=
  h.mono hY (aux_lem_22342 _)
theorem aux_lem_22720 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z') : Indep Z Y :=
  h.mono (aux_lem_22342 _) hY
theorem aux_lem_9066 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} (h : Indep Z₁ (aux_sym_352 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (aux_sym_352 Z₁ Z₂) := (h.aux_lem_58 h').1.symm
theorem aux_lem_10183 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 E) (h' : AuxNs2909 E') (hi : Indep E E') :
    AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (hf : auxDef_10189 f Z) : AuxNs2909 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := aux_lem_16945 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.aux_sym_4519 hE fun z => Equiv.addRight (κ z)
theorem aux_lem_11754 [Fintype Γ] [AddCommGroup Γ] {E f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (hf : auxDef_10189 f Z) : AuxNs2909 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem of_zmod_lem_109 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (h : Indep X Z)
    (hV : auxDef_10189 V Z) : AuxNs2909 (aux_sym_76 X V) ∧ Indep (aux_sym_76 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem aux_lem_22646 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : AuxNs2429 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem aux_lem_20895 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : Indep B A) (hE : auxDef_10189 E A) :
    AuxNs6388 A (aux_sym_352 B E) E := by
  have lE := h.2.1.aux_decl_1006 hE
  refine ⟨h.2.1, h.1.aux_sym_352 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | aux_sym_8036
  · have h₁ := (aux_lem_22720 h (aux_lem_27302 (aux_lem_22342 A) hE)).2.2 b (c, e')
    have h₂ := (aux_lem_22720 h hE).2.2 b e'
    simp only [aux_sym_352, Prod.mk.injEq] at h₁ ⊢
    rw [aux_eq_lem_4678 (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      aux_eq_lem_4678 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [aux_sym_352, Prod.mk.injEq]
    rw [aux_eq_zero_lem_490 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => aux_sym_8036 (h.2.1.2.symm.trans h.2.2),
      aux_eq_zero_lem_490 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => aux_sym_8036 (h.1.2.symm.trans h.2)]
    ring

theorem aux_lem_16378 [Fintype Γ] {A : aux_sym_1797 → Δ} {B : aux_sym_1797 → Θ} {V E₀ : aux_sym_1797 → Γ} (h : Indep A B) (hV : auxDef_10189 V A)
    (h₀ : AuxNs2909 E₀) : ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep (aux_sym_352 E A) B ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.aux_sym_352 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [aux_sym_297]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := finset_le_lem_22 (h.1.aux_decl_1006 hV) h₀ triv I
  have hT : Indep (aux_sym_9859 U) (aux_sym_352 A B) :=
    of_finset_lem_76 (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, aux_lem_28188 (hT.aux_lem_58 h).1 (aux_lem_27302 (aux_lem_5839 hf ?_) (aux_sym_2975 _ _)), hpr⟩
  exact aux_lem_27302 (aux_lem_27302 (fun _ _ _ => rfl) (aux_lem_5839 hV (aux_sym_2975 _ _))) (aux_sym_10186 _ _)

theorem zmod_eq_lem_6 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : ((aux_sym_1850 X ω : ℤ) : ZMod q) = X ω := by simp [aux_sym_1850]
theorem le_of_zmod_lem_53 {q : ℕ} (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : (0 : ℝ) ≤ (aux_sym_1850 X ω : ℝ) := by simp [aux_sym_1850]
theorem le_of_zmod_lem_32 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : (aux_sym_1850 X ω : ℝ) ≤ q := by
  rw [aux_sym_1850, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem le_of_zmod_lem_42 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : |(aux_sym_1850 X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (le_of_zmod_lem_53 X ω)]
  exact le_of_zmod_lem_32 X ω

end aux_sym_4249.aux_sym_1256.AuxNs1721
