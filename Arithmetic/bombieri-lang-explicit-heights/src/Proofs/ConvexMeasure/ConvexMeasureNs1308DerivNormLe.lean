module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {Γ Δ : Type}

theorem deriv_norm_le_lem_12 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem convex_measure_eq_lem_4490 [Fintype Γ] {E E' : towerBound → Γ} {Z : towerBound → Δ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' ∧ convex_measure_eq_lem_1760 g Z = Z := by
  have law : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 E Z) (mvpoly_poly_eq_lem_28 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.mvpoly_poly_eq_lem_28 i.2.1) (h'.1.mvpoly_poly_eq_lem_28 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem combinatorics_graph_eq_lem_6082 {g : convexMeasureDef_312} {Z : towerBound → Γ} {E : towerBound → Δ} (h : IsConvexMeasureEqPred184 E Z) (hg : convex_measure_eq_lem_1760 g Z = Z) : convex_measure_eq_lem_1760 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n n.2

theorem disjoint_exists_lem_58 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CombinatoricsGraphNs16) :
    ∃ (E : towerBound → Γ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ MatrixLinearNs1134 E ∧ DependsOn E (J : Set CombinatoricsGraphNs16) := by
  obtain ⟨E, J, hd, hE, hB⟩ := disjoint_exists_lem_62 Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (IsPrimeLePred116 J) := hB.trans (convex_measure_eq_lem_5010 1 (IsPrimeLePred116 J)).symm
  have : Setoid.ker E ω ω' := ker ▸ convex_measure_eq_lem_6710 J h
  exact this

theorem convex_measure_exists_lem_2 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z) :
    ∃ (MatrixLinearNs2518 : ℕ → towerBound → Γ) (g : ℕ → convexMeasureDef_312), MatrixLinearNs2518 0 = E ∧ TendstoStruct2 Z MatrixLinearNs2518 g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.mvpoly_poly_eq_lem_28 hi.2.1
  obtain ⟨f, hf, lin_indep_submodule_disjoint_exists_lem⟩ := exists_seq_of_forall_finset_exists
    (fun x : (towerBound → Γ) × Finset CombinatoricsGraphNs16 => MatrixLinearNs1134 x.1 ∧ DependsOn x.1 (x.2 : Set CombinatoricsGraphNs16) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, h_exp_le_hyp_114, dep⟩ := disjoint_exists_lem_58 Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨h_exp_le_hyp_114, dep, hd.1⟩, hd.2⟩
  let MatrixLinearNs2518 : ℕ → towerBound → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have deriv_norm_eventually_lem : ∀ l, MatrixLinearNs1134 (MatrixLinearNs2518 l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (MatrixLinearNs2518 i) (mvpoly_poly_eq_lem_28 Z fun ω (l : Fin i) => MatrixLinearNs2518 l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine convex_measure_prop_of_disjoint_lem_2 (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (lin_indep_submodule_disjoint_exists_lem l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => convex_measure_eq_lem_4490 hE (deriv_norm_eventually_lem l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨MatrixLinearNs2518, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem convex_measure_prop_lem_398 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsConvexMeasureLePred118 δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := deriv_norm_le_lem_12 h hF
  obtain rfl : convex_measure_eq_lem_1760 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : convex_measure_eq_lem_1760 g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, h_exp_le_hyp_114, hi⟩ := convex_measure_iff_lem_102.1 h
  have sum : MatrixLinearNs1134 fun ω => E ω + E' ω := (hi.wittSubspaceDef_454 hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hx g _ sum, hx g _ hE, hy g _ h_exp_le_hyp_114] at hd
  exact hd

theorem convex_measure_prop_lem_742 [Fintype Δ] {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : towerBound → Δ) (hX' : MatrixLinearNs1134 X') :
    ConvexMeasureNs250 δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := deriv_norm_le_lem_12 h (convex_measure_iff_lem_102.2 ⟨hF, hX', hi'⟩)
  obtain rfl : convex_measure_eq_lem_1760 g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : convex_measure_eq_lem_1760 g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := convex_measure_iff_lem_102.1 h
  have sum : MatrixLinearNs1134 fun ω => E ω + f (X ω) := (hi.wittSubspaceDef_454 hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem convex_measure_le_lem_2418 {g : convexMeasureDef_312} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z (convex_measure_eq_lem_1760 g Z)) (h' : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z) Z) (v : W.M.F) :
    dist (g • absDef_484 Z v) (absDef_484 Z v) ≤ dist (g • v) v := by
  rw [convex_measure_eq_lem_4778, ← convex_measure_eq_lem_4194 h h']
  simpa [absDef_484] using (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul (g • v) v

theorem convex_measure_le_lem_1530 (Z : towerBound → Δ) (v : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z v) := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 v).1

theorem convex_measure_eq_lem_4636 {Z : towerBound → Δ} {v : W.M.F} (h : ConvexMeasureConeNs2 Z v) : absDef_484 Z v = v :=
  CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) h

theorem convex_measure_eq_lem_178 {Z : towerBound → Δ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  (closed_abs_eq_lem_2 Z).1.box x hx y hy

theorem convex_measure_eq_lem_7566 {Z : towerBound → Δ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) := (closed_abs_eq_lem_2 Z).1.smul c x hx

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
