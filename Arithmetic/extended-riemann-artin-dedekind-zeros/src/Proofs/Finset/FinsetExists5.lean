module
public import Proofs.Finset.SubgroupFinsetIff
@[expose] public section
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811
open aux_sym_1069
variable {Γ Δ Θ : Type}
theorem finset_exists_lem_5 (I₁ A : Finset aux_sym_247) : ∃ (σ : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247),
    (∀ i, AuxNs4454 (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J aux_sym_5952 using finset_exists_lem_3 I₁
  let R : ℕ → Finset aux_sym_247 := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (aux_sym_5952 (R n)).2, fun n => (aux_sym_5952 _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((aux_sym_5952 _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem aux_lem_23699 {V : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ} {W : aux_sym_1797 → Δ} (h : Indep W V) (aux_sym_5944 : auxDef_10189 Z V) :
    AuxNs6388 V (aux_sym_352 Z W) Z := by
  have hA := aux_eq_lem_14729 (Indep.mono h.symm (fun ω ω' e => Prod.ext e (aux_sym_5944 ω ω' e))
    (aux_lem_22342 W) : Indep (aux_sym_352 V Z) W)
  refine ⟨h.2.1, Loc.aux_sym_352 (Loc.aux_decl_1006 h.2.1 aux_sym_5944) h.1, Loc.aux_decl_1006 h.2.1 aux_sym_5944, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | h_step_35465
  · have e1 : (aux_sym_297 fun ω => V ω = c ∧ aux_sym_352 Z W ω = (z, w) ∧ Z ω = z) = _ := (aux_eq_lem_4678 fun ω => by
      simp only [aux_sym_352, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (aux_sym_297 fun ω => aux_sym_352 Z W ω = (z, w) ∧ Z ω = z) = _ := (aux_eq_lem_4678 fun ω => by
      simp only [aux_sym_352, Prod.mk.injEq]; tauto).trans
      (aux_eq_lem_14729 (Indep.mono h.symm aux_sym_5944 (aux_lem_22342 W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : aux_sym_1797 → Prop}, (∀ ω, p ω → aux_sym_352 Z W ω = (z, w) ∧ Z ω = e) → aux_sym_297 p = 0 := fun hp =>
      aux_eq_zero_lem_86 fun ω h => h_step_35465 ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem aux_lem_947 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') :
    AuxNs6388 Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [aux_eq_lem_2827 fun _ => trivial, mul_one]; exact h.2.2 c z
def auxDef_259 (Z : aux_sym_1797 → Γ) (W : ℕ → aux_sym_1797 → Δ) (i N : ℕ) : aux_sym_1797 → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  aux_sym_352 Z fun ω l => W l ω
theorem aux_lem_11246 {Z : aux_sym_1797 → Γ} {W : ℕ → aux_sym_1797 → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    auxDef_10189 (aux_sym_352 Z (W j)) (auxDef_259 Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem aux_lem_3622 {Z : aux_sym_1797 → Γ} {W : ℕ → aux_sym_1797 → Δ}
    (h : ∀ i, Indep (W i) (aux_sym_352 Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (auxDef_259 Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (auxDef_259 Z W i N) := fun _ =>
    Indep.mono (h i) (aux_lem_22342 _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (aux_sym_352 (W i) (auxDef_259 Z W i N)) := Indep.mono (h N) (aux_lem_22342 _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.aux_lem_58 hf ih).2 (aux_lem_22342 _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end aux_sym_4249.aux_sym_1256.AuxNs811
