module

public import Proofs.Finset.FinsetIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811

variable {Γ Δ Θ : Type}

theorem finset_exists_lem_5 (I₁ A : Finset aux_sym_247) : ∃ (σ : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247),
    (∀ i, AuxNs4454 (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J aux_sym_2695 aux_sym_8974 using finset_exists_lem_3 I₁
  let used : ℕ → Finset aux_sym_247 := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((aux_sym_2695 (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => aux_sym_8974 _, fun i => ?_, fun i i' h => ?_⟩
  · exact (aux_sym_2695 (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B :=
  congrArg aux_sym_297 (funext fun ω => propext (h ω))

private theorem aux_eq_zero_lem_490 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬A ω) : aux_sym_297 A = 0 := by
  rw [aux_eq_lem_4678 (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [aux_sym_297]

theorem aux_lem_23699 {V : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ} {W : aux_sym_1797 → Δ} (h : Indep W V) (aux_sym_5944 : auxDef_10189 Z V) :
    AuxNs6388 V (aux_sym_352 Z W) Z := by
  have h_step_22077 : Loc Z := h.2.1.aux_decl_1006 aux_sym_5944
  refine ⟨h.2.1, h_step_22077.aux_sym_352 h.1, h_step_22077, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := aux_sym_352 V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (aux_sym_5944 _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) aux_sym_5944).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [aux_eq_lem_4678 (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      aux_eq_lem_4678 (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(aux_sym_352 Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [aux_eq_zero_lem_490 none, aux_eq_zero_lem_490 fun ω h => none ω h.2, zero_mul, mul_zero]

theorem aux_lem_947 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : AuxNs6388 Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [aux_sym_297] using h.2.2 c z⟩

def auxDef_259 (Z : aux_sym_1797 → Γ) (W : ℕ → aux_sym_1797 → Δ) (i N : ℕ) : aux_sym_1797 → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  aux_sym_352 Z fun ω l => W l ω

theorem aux_lem_11246 {Z : aux_sym_1797 → Γ} {W : ℕ → aux_sym_1797 → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    auxDef_10189 (aux_sym_352 Z (W j)) (auxDef_259 Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem aux_lem_3622 {Z : aux_sym_1797 → Γ} {W : ℕ → aux_sym_1797 → Δ} (h : ∀ i, Indep (W i) (aux_sym_352 Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (auxDef_259 Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (aux_sym_352 (W i) (auxDef_259 Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.aux_lem_58 ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end aux_sym_4249.aux_sym_1256.AuxNs811
