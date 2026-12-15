module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasure834
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs476
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_mem_lem_264 {Γ ι : Type} (Z : towerBound → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ absDef_476 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ absDef_476 w.A Z := by
  induction l with
  | nil => exact (core_arithmetic_mem_lem_642 w.A Z).zero
  | cons i l ih => exact (core_arithmetic_mem_lem_642 w.A Z).box _ (hu i) _ ih

theorem convex_measure_eq_lem_818 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ absDef_476 w.A (Z k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  | cons i l ih =>
    show core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((sum_eq_lem_1954 w.A IsConvexMeasureExistsPred82 (fun k => hu k i)
      fun k => convex_measure_mem_lem_264 (Z k) l (u k) fun j => hu k j).2).symm

theorem convex_measure_eq_zero_lem_228 {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem convex_measure_eq_lem_850 {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨polynomial_rings_eq_lem_148, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [convex_measure_eq_zero_lem_228 l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => polynomial_rings_eq_lem_148 (e ▸ hd), CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), convex_measure_eq_lem_5090,
        CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem convex_measure_eq_of_zmod_lem_132 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), ConvexMeasureNs1988 w (ZMod (q α))) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 F) (tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 q))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_step_hyp_7040, hI⟩ := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (h_step_hyp_7040 α), (F α).mean _ (h_step_hyp_7040 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ absDef_476 w.A (fun o => X o α) := fun α =>
    (core_arithmetic_mem_lem_642 w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have h_step_hyp_58522 : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ absDef_476 w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : core_arithmetic_prop_lem_1546 Finset.univ x = core_arithmetic_prop_lem_1546 Finset.univ fun φ : Φ =>
      core_arithmetic_prop_lem_1546 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := convex_measure_eq_lem_818 hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => h_step_hyp_58522 (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    rw [convex_measure_eq_lem_850 _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (core_arithmetic_prop_lem_1546 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := convex_measure_eq_lem_818 hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => h_step_hyp_58522 (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine convex_measure_eq_lem_5068 fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, convex_measure_eq_lem_850 _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, convex_measure_eq_zero_lem_228 _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (convex_measure_eq_lem_850 _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show core_arithmetic_prop_lem_1546 Finset.univ x = core_arithmetic_prop_lem_1546 Finset.univ fun φ : Φ => core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact convex_measure_eq_lem_5068 fun φ _ => hB φ

end ArtinDedekindLSeries.Full.ConvexMeasureNs476
