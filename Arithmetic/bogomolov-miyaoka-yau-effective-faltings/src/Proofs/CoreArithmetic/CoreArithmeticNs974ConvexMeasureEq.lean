module

public import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticPoly
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
open Flat (PolynomialRingsNs1990)
variable (F : Flat) {a b : CoreArithmeticNs3752}

theorem convex_measure_eq_lem_3028 {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlaneR2) : F.g y = PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => hV.elim u, zero_div, ← convex_measure_eq_zero_lem_996 (V := V) 0]
    exact congrArg PolynomialRingsNs1990 (Subsingleton.elim ..)
  · exact F.convex_measure_eq_lem_3028 y

theorem core_arithmetic_ne_zero_lem_738 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F = a.polynomial_rings_lt_lem_158 := by
  rw [IsMatrixDetNeZeroPred8, show a.wt = 0 from Subsingleton.elim .., CoreArithmeticNs1488.core_arithmetic_eq_lem_9288 _ ha, core_arithmetic_eq_lem_6898,
    F.matrix_linear_prop_lem_2592 _ _ fun u => hV.elim u, zero_add]

theorem core_arithmetic_ne_zero_lem_12 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem core_arithmetic_eq_lem_13226 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + b.IsMatrixDetNeZeroPred8 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → EuclideanPlaneR2 := Sum.elim a.y b.y
  have h1 := convex_measure_eq_lem_7064 F.toLogPlacedTensorCost y (core_arithmetic_ne_zero_lem_100 ha Sum.inl) (core_arithmetic_ne_zero_lem_100 hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [sum_eq_lem_214 _ _ ha, sum_eq_lem_214 _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).prop_fld_1054
  have h2 : (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 a.T a.wt + (coreArithmeticDef_2422 F.toLogPlacedTensorCost b.y).IsAbsExistsPred88 b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_lem_3354 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (core_arithmetic_ne_zero_lem_12 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_lem_3354 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_100 ha _) (core_arithmetic_ne_zero_lem_100 hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158) = _
  rw [h2, IsMatrixDetNeZeroPred8, IsMatrixDetNeZeroPred8]
  ring

open Classical in
@[reducible] def coreArithmeticDef_34 {M : Type} [Fintype M] (Y : M → CoreArithmeticNs3752) : CoreArithmeticNs3752 where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  polynomial_rings_lt_lem_158 := ∑ m, (Y m).polynomial_rings_lt_lem_158

theorem sum_eq_lem_2254 {M : Type} [Fintype M] (Y : M → CoreArithmeticNs3752) (z : ∀ p, (coreArithmeticDef_34 Y).X p) :
    (coreArithmeticDef_34 Y).witt_subspace_eq_lem_40 z = ∑ m, (Y m).witt_subspace_eq_lem_40 fun l => z ⟨m, l⟩ := by
  have : (coreArithmeticDef_34 Y).witt_subspace_eq_lem_40 z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).polynomial_rings_lt_lem_158 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem core_arithmetic_ne_zero_lem_10 {M : Type} [Fintype M] {Y : M → CoreArithmeticNs3752} (h : ∀ m, (Y m).T ≠ 0) : (coreArithmeticDef_34 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem core_arithmetic_eq_lem_4644 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → CoreArithmeticNs3752) :
    (coreArithmeticDef_34 Y).CoreArithmeticNs24 (coreArithmeticDef_34 fun m => Y (e m)) :=
  CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := coreArithmeticDef_34 Y) (b := coreArithmeticDef_34 fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [sum_eq_lem_2254, sum_eq_lem_2254]
      exact (e.sum_comp fun m => (Y m).witt_subspace_eq_lem_40 fun l => z ⟨m, l⟩).ge

theorem sum_eq_lem_584 {M : Type} [Fintype M] [IsEmpty M] (Y : M → CoreArithmeticNs3752) (h : ∀ m, (Y m).T ≠ 0) :
    (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ∑ m, (Y m).IsMatrixDetNeZeroPred8 F := by
  rw [core_arithmetic_ne_zero_lem_738 F (a := coreArithmeticDef_34 Y) ⟨fun p => isEmptyElim p.1⟩ (core_arithmetic_ne_zero_lem_10 h)]
  simp

theorem core_arithmetic_eq_lem_9122 {M : Type} [Fintype M] (Y : Option M → CoreArithmeticNs3752) (h : ∀ m, (Y m).T ≠ 0) :
    (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ((Y none).mul (coreArithmeticDef_34 fun m => Y (some m))).IsMatrixDetNeZeroPred8 F := by
  refine le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F ?_ (core_arithmetic_ne_zero_lem_10 h)) (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F ?_ (core_arithmetic_ne_zero_lem_12 (h _) (core_arithmetic_ne_zero_lem_10 fun _ => h _)))
  · refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := coreArithmeticDef_34 Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((sum_eq_lem_2254 Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (core_arithmetic_eq_lem_25208 ..).trans (congrArg _ (sum_eq_lem_2254 ..))).le
  · refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (b := coreArithmeticDef_34 Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((sum_eq_lem_2254 ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (core_arithmetic_eq_lem_25208 ..).trans (congrArg _ (sum_eq_lem_2254 ..))).ge

theorem sum_eq_lem_1552 {M : Type} [Fintype M] (Y : M → CoreArithmeticNs3752) (h : ∀ m, (Y m).T ≠ 0) : (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ∑ m, (Y m).IsMatrixDetNeZeroPred8 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → CoreArithmeticNs3752, (∀ m, (Y m).T ≠ 0) → (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ∑ m, (Y m).IsMatrixDetNeZeroPred8 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (core_arithmetic_eq_lem_4644 e Y) (core_arithmetic_ne_zero_lem_10 h)) ?_
    have := CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (core_arithmetic_eq_lem_4644 e.symm fun m => Y (e m)) (core_arithmetic_ne_zero_lem_10 fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact sum_eq_lem_584 F Y h
  · rw [core_arithmetic_eq_lem_9122 F Y h, core_arithmetic_eq_lem_13226 F (h _) (core_arithmetic_ne_zero_lem_10 fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : CoreArithmeticNs3752) (n : ℕ) : CoreArithmeticNs3752 where
  V := a.V
  X v := Fin n → a.X v
  T := tensorPower n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  polynomial_rings_lt_lem_158 := n * a.polynomial_rings_lt_lem_158

theorem sum_eq_lem_1736 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).IsMatrixDetNeZeroPred8 F = n * a.IsMatrixDetNeZeroPred8 F := by
  rw [IsMatrixDetNeZeroPred8, IsMatrixDetNeZeroPred8, mul_add, ← CoreArithmeticNs1488.sum_eq_lem_990 _ ha]

theorem sum_eq_lem_1304 (a : CoreArithmeticNs3752) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).witt_subspace_eq_lem_40 z = ∑ i, a.witt_subspace_eq_lem_40 fun v => z v i := by
  have : (pow a n).witt_subspace_eq_lem_40 z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.polynomial_rings_lt_lem_158 := rfl
  rw [this, sum_comm]
  simp [witt_subspace_eq_lem_40, sum_add_distrib]

open Classical in
@[reducible] def convexMeasureDef_462 (a : CoreArithmeticNs3752) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : CoreArithmeticNs3752 :=
  { pow a n with T := fun z => if card_le_of_mvpoly_poly_lem_20 c (z u) = k then tensorPower n a.T z else 0 }

theorem core_arithmetic_le_lem_6244 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (convexMeasureDef_462 a u c n k).T ≠ 0 → (convexMeasureDef_462 a u c n k).IsMatrixDetNeZeroPred8 F ≤ n * s) : a.IsMatrixDetNeZeroPred8 F ≤ s := by
  classical
  rw [IsMatrixDetNeZeroPred8, ← le_sub_iff_add_le]
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_1420 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = τ v) :
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) a.T n τ z = (convexMeasureDef_462 a u c n (card_le_of_mvpoly_poly_lem_20 c (z₀ u))).T z :=
    (core_arithmetic_eq_lem_2220 _ _ hz).trans
      (ite_eq_left (core_arithmetic_eq_lem_19602 c ((hz u).trans (core_arithmetic_eq_lem_23474 hz₀ u).symm))).symm
  have h0 : (convexMeasureDef_462 a u c n (card_le_of_mvpoly_poly_lem_20 c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (core_arithmetic_eq_lem_23474 hz₀) ▸ hz₀⟩
  have h1 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).core_arithmetic_le_of_sum_lem_36 (n := 1) (T := (convexMeasureDef_462 a u c n (card_le_of_mvpoly_poly_lem_20 c (z₀ u))).T)
    (wt := (pow a n).wt) (w := IsSumEqPred24 a.wt τ) (fun _ x _ => x) (fun v x => card_le_of_mvpoly_poly_lem_20 (fun a => a) x = τ v)
    (fun z hz => by simp [tensorPower, hT z hz]) (fun _ => core_arithmetic_eq_zero_lem_242 _ _)
    (fun z hz => by simp [sum_eq_lem_1074 a.wt hz]) hp
  have h2 : (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 (convexMeasureDef_462 a u c n (card_le_of_mvpoly_poly_lem_20 c (z₀ u))).T (pow a n).wt + n * a.polynomial_rings_lt_lem_158 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
