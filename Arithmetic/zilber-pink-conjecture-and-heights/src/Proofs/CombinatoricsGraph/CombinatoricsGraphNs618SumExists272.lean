module
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CombinatoricsGraphNs996
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem sum_exists_lem_272 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, card_abs_prod_le_lem (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (ConvexMeasureNs72.abs_eq_zero_lem_78 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem sum_eq_lem_1870 (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) (y : convexMeasureDef_696 D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    core_arithmetic_iff_lem_206 b x = core_arithmetic_iff_lem_206 b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem combinatorics_graph_exists_lem_190 {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → convexMeasureDef_696 D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o)
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → towerBound → convexMeasureDef_696 D m) (Q : (α : σ) → towerBound → (D → Fin (q α / m))),
      MatrixLinearNs1134 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (b α) (X α o) ≠
          core_arithmetic_iff_lem_206 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → towerBound → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → convexMeasureDef_696 D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : MatrixLinearNs1134 fun o p => X' p o := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  have h_step_hyp_63416 : Indep (fun o p => X' p o) Z := by
    refine ConvexMeasureNs72.convex_measure_eq_lem_6492 hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := zmod_exists_lem_30 (q := fun p : σ × D => q p.1) hX' IsConvexMeasureExistsPred82 h_step_hyp_63416 (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → convexMeasureDef_696 D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e'
  · refine ConvexMeasureNs72.convex_measure_eq_lem_6492 hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, core_arithmetic_iff_lem_206 (b α) (X α o) ≠
        core_arithmetic_iff_lem_206 (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (X' (α, j)) o ≠
          PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o coeff_ne_zero_of_val_lem
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      exact coeff_ne_zero_of_val_lem (sum_eq_lem_1870 (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => core_arithmetic_eq_lem_7230 j (Finset.mem_univ j)))
    calc _ ≤ _ := ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
      _ ≤ ∑ j : D, card_abs_prod_le_lem (fun o => PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (X' (α, j)) o ≠
            PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          sum_exists_lem_272 _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end AnalyticZeroFree.Field.CombinatoricsGraphNs996
