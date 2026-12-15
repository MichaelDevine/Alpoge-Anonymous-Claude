module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {Γ Δ : Type}

theorem deriv_norm_le_lem_12 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem convex_measure_eq_lem_4490 [Fintype Γ] {E E' : towerBound → Γ} {Z : towerBound → Δ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' ∧ convex_measure_eq_lem_1760 g Z = Z :=
  CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (i.1.mvpoly_poly_eq_lem_28 i.2.1) (i'.1.mvpoly_poly_eq_lem_28 i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem combinatorics_graph_eq_lem_6082 {g : convexMeasureDef_312} {Z : towerBound → Γ} {E : towerBound → Δ} (h : IsConvexMeasureEqPred184 E Z) (hg : convex_measure_eq_lem_1760 g Z = Z) :
    convex_measure_eq_lem_1760 g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I

theorem disjoint_exists_lem_58 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CombinatoricsGraphNs16) :
    ∃ (E : towerBound → Γ) (J : Finset CombinatoricsGraphNs16), Disjoint I J ∧ MatrixLinearNs1134 E ∧ DependsOn E (J : Set CombinatoricsGraphNs16) :=
  let ⟨E, J, hd, hE, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_62 Γ I
  ⟨E, J, hd, hE, CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168⟩

theorem convex_measure_exists_lem_2 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z) :
    ∃ (MatrixLinearNs2518 : ℕ → towerBound → Γ) (g : ℕ → convexMeasureDef_312), MatrixLinearNs2518 0 = E ∧ TendstoStruct2 Z MatrixLinearNs2518 g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF matrix_eq_zero_lem_168 using disjoint_exists_lem_58 Γ
  let U : ℕ → Finset CombinatoricsGraphNs16 := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let MatrixLinearNs2518 : ℕ → towerBound → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, MatrixLinearNs1134 (MatrixLinearNs2518 i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (MatrixLinearNs2518 i) (mvpoly_poly_eq_lem_28 Z fun ω (l : Fin i) => MatrixLinearNs2518 l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine convex_measure_prop_of_disjoint_lem_2 (matrix_eq_zero_lem_168 (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact matrix_eq_zero_lem_168 (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    convex_measure_eq_lem_4490 hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨MatrixLinearNs2518, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem convex_measure_eq_lem_4406 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : towerBound → Γ} {X : towerBound → Δ}
    (f : Δ → Γ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E X)) : MatrixLinearNs1134 fun ω => E ω + f (X ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := X) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem convex_measure_prop_lem_398 {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : towerBound → Γ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : IsConvexMeasureLePred118 δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h.1 hF.1 fun c => by rw [h.2, hF.2]
  have sum_eq_lem_1098 : convex_measure_eq_lem_1760 g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← sum_eq_lem_1098, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (convex_measure_eq_lem_4406 id h),
    ← hx g _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h), ← hy g _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h), ← convex_measure_eq_lem_3814,
    ← convex_measure_eq_lem_3814, _root_.dist_smul]
  exact hd

theorem convex_measure_prop_lem_742 [Fintype Δ] {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : towerBound → Δ)
    (hX' : MatrixLinearNs1134 X') : ConvexMeasureNs250 δ x X' f (y X') := by
  intro F hF hi
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F X') := ⟨hF.1.mvpoly_poly_eq_lem_28 hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h.1 hp.1 fun c => by rw [h.2, hp.2]
  have sum_eq_lem_1098 : convex_measure_eq_lem_1760 g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← sum_eq_lem_1098, ← e1, ← e2, ← hx g _ (convex_measure_eq_lem_4406 f h), ← hx g _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h),
    ← hy g _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h), ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul]
  exact hd

theorem convex_measure_le_lem_2418 {g : convexMeasureDef_312} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z (convex_measure_eq_lem_1760 g Z)) (h' : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g Z) Z)
    (v : W.M.F) : dist (g • absDef_484 Z v) (absDef_484 Z v) ≤ dist (g • v) v := by
  rw [convex_measure_eq_lem_4778, convex_measure_eq_lem_4194 h' h]
  simpa [absDef_484] using (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul (g • v) v

theorem convex_measure_le_lem_1530 (Z : towerBound → Δ) (v : W.M.F) : ConvexMeasureConeNs2 Z (absDef_484 Z v) :=
  CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) v

theorem convex_measure_eq_lem_4636 {Z : towerBound → Δ} {v : W.M.F} (h : ConvexMeasureConeNs2 Z v) : absDef_484 Z v = v :=
  CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) h

theorem convex_measure_eq_lem_178 {Z : towerBound → Δ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  fun g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem convex_measure_eq_lem_7566 {Z : towerBound → Δ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : ConvexMeasureConeNs2 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
