module
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
open CombinatoricsGraphNs104
variable {Γ Δ Θ : Type}
theorem disjoint_exists_lem_10 (I₁ A : Finset CombinatoricsGraphNs16) : ∃ (σ : ℕ → convexMeasureDef_312) (J : ℕ → Finset CombinatoricsGraphNs16),
    (∀ i, CombinatoricsGraphNs702 (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J matrix_eq_zero_lem_168 using disjoint_exists_lem_6 I₁
  let R : ℕ → Finset CombinatoricsGraphNs16 := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (matrix_eq_zero_lem_168 (R n)).2, fun n => (matrix_eq_zero_lem_168 _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((matrix_eq_zero_lem_168 _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem core_arithmetic_prop_lem_2780 {V : towerBound → Θ} {Z : towerBound → Γ} {W : towerBound → Δ} (h : Indep W V) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z V) :
    ConvexMeasureNs2060 V (mvpoly_poly_eq_lem_28 Z W) Z := by
  have hA := convex_measure_eq_lem_6808 (Indep.mono h.symm (fun ω ω' e => Prod.ext e (IsConvexMeasureExistsPred82 ω ω' e))
    (core_arithmetic_eq_lem_17244 W) : Indep (mvpoly_poly_eq_lem_28 V Z) W)
  refine ⟨h.2.1, Loc.mvpoly_poly_eq_lem_28 (Loc.convex_measure_eq_lem_7476 h.2.1 IsConvexMeasureExistsPred82) h.1, Loc.convex_measure_eq_lem_7476 h.2.1 IsConvexMeasureExistsPred82, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | h_step_hyp_40174
  · have e1 : (card_abs_prod_le_lem fun ω => V ω = c ∧ mvpoly_poly_eq_lem_28 Z W ω = (z, w) ∧ Z ω = z) = _ := (convex_measure_eq_zero_lem_322 fun ω => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (card_abs_prod_le_lem fun ω => mvpoly_poly_eq_lem_28 Z W ω = (z, w) ∧ Z ω = z) = _ := (convex_measure_eq_zero_lem_322 fun ω => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; tauto).trans
      (convex_measure_eq_lem_6808 (Indep.mono h.symm IsConvexMeasureExistsPred82 (core_arithmetic_eq_lem_17244 W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : towerBound → Prop}, (∀ ω, p ω → mvpoly_poly_eq_lem_28 Z W ω = (z, w) ∧ Z ω = e) → card_abs_prod_le_lem p = 0 := fun hp =>
      convex_measure_eq_zero_lem_50 fun ω h => h_step_hyp_40174 ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem core_arithmetic_ne_lem_8 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') :
    ConvexMeasureNs2060 Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [convex_measure_eq_lem_1278 fun _ => trivial, mul_one]; exact h.2.2 c z
def IsAbsNePred (Z : towerBound → Γ) (W : ℕ → towerBound → Δ) (i N : ℕ) : towerBound → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  mvpoly_poly_eq_lem_28 Z fun ω l => W l ω
theorem core_arithmetic_prop_lem_1326 {Z : towerBound → Γ} {W : ℕ → towerBound → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z (W j)) (IsAbsNePred Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem core_arithmetic_prop_lem_454 {Z : towerBound → Γ} {W : ℕ → towerBound → Δ}
    (h : ∀ i, Indep (W i) (mvpoly_poly_eq_lem_28 Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (IsAbsNePred Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (IsAbsNePred Z W i N) := fun _ =>
    Indep.mono (h i) (core_arithmetic_eq_lem_17244 _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (mvpoly_poly_eq_lem_28 (W i) (IsAbsNePred Z W i N)) := Indep.mono (h N) (core_arithmetic_eq_lem_17244 _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.convex_measure_eq_lem_18 hf ih).2 (core_arithmetic_eq_lem_17244 _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
