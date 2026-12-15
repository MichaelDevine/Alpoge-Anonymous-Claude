module

public import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticPolyPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
open Flat (PolynomialRingsNs1990)
variable (F : Flat) {a b : CoreArithmeticNs3752}

theorem convex_measure_eq_lem_3028 {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlaneR2) : F.g y = PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain rfl : y = fun _ => 0 := funext hV.elim
    rw [convex_measure_eq_zero_lem_996, LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => hV.elim u, zero_div]
  · exact F.convex_measure_eq_lem_3028 y

theorem core_arithmetic_ne_zero_lem_738 (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F = a.polynomial_rings_lt_lem_158 := by
  have hw : a.wt = 0 := funext hV.elim
  rw [IsMatrixDetNeZeroPred8, hw, CoreArithmeticNs1488.core_arithmetic_eq_lem_9288 _ ha]
  simp [coreArithmeticDef_2422, F.matrix_linear_prop_lem_2592 _ _ fun u => hV.elim u]

theorem core_arithmetic_ne_zero_lem_12 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec (motive := (a.mul b).X) x x', _root_.mul_ne_zero hx hx'⟩

theorem core_arithmetic_eq_lem_13226 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + b.IsMatrixDetNeZeroPred8 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  have e := le_antisymm
    (CoreArithmeticNs1488.core_arithmetic_le_lem_3354 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.mul b).y) (T := tensorKronecker (push Sum.inl a.T) (push Sum.inr b.T))
      (Sum.rec (motive := fun v => (a.mul b).X v → _) (fun v z => (Function.update x v z, x'))
        fun v z => (x, Function.update x' v z))
      (fun z => by
        simp only [tensorKronecker, push, CoreArithmeticNs3752.mul]
        congr 1 <;> congr 1 <;> funext v
        exacts [(Function.update_self (β := a.X) v (z (.inl v)) x).symm,
          (Function.update_self (β := b.X) v (z (.inr v)) x').symm])
      (core_arithmetic_ne_zero_lem_12 ha hb) (ws := (a.mul b).wt) fun v z => by
        cases v with
        | inl v => simpa [CoreArithmeticNs3752.mul, filter_eq'] using
            (congrArg (a.wt v) (Function.update_self v z x)).ge
        | inr v => simpa [CoreArithmeticNs3752.mul, filter_eq'] using
            (congrArg (b.wt v) (Function.update_self v z x')).ge)
    (CoreArithmeticNs1488.core_arithmetic_le_lem_3354 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.mul b).y) (T := (a.mul b).T)
      (Sum.rec (motive := fun v => _ → (a.mul b).X v) (fun v p => p.1 v) fun v p => p.2 v)
      (fun _ => rfl) (Function.ne_iff.2 ⟨fun _ => (x, x'), _root_.mul_ne_zero hx hx'⟩)
      (ws := fun (v : a.V ⊕ b.V) p => (∑ u with Sum.inl u = v, a.wt u (p.1 u)) +
        ∑ u with Sum.inr u = v, b.wt u (p.2 u))
      fun v z => by cases v <;> simp [CoreArithmeticNs3752.mul, filter_eq'])
  have k := convex_measure_eq_lem_7064 F.toLogPlacedTensorCost (a.mul b).y (S := push Sum.inl a.T)
    (T := push Sum.inr b.T) (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x, hx⟩)
    (Function.ne_iff.2 ⟨fun (_ : a.V ⊕ b.V) => x', hx'⟩)
    (fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inl u = v, a.wt u (q u))
    fun (v : a.V ⊕ b.V) q => ∑ u with Sum.inr u = v, b.wt u (q u)
  beta_reduce at k
  have := (e.trans k).trans (congrArg₂ (· + ·) (sum_eq_lem_214 F.toLogPlacedTensorCost Sum.inl ha (a.mul b).y a.wt)
    (sum_eq_lem_214 F.toLogPlacedTensorCost Sum.inr hb (a.mul b).y b.wt))
  change _ = (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 a.T a.wt + (coreArithmeticDef_2422 F.toLogPlacedTensorCost b.y).IsAbsExistsPred88 b.T b.wt at this
  have h0 : (a.mul b).polynomial_rings_lt_lem_158 = a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158 := rfl
  rw [IsMatrixDetNeZeroPred8, IsMatrixDetNeZeroPred8, IsMatrixDetNeZeroPred8]
  linarith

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
  simp [witt_subspace_eq_lem_40, Fintype.sum_sigma, sum_add_distrib]

theorem core_arithmetic_ne_zero_lem_10 {M : Type} [Fintype M] {Y : M → CoreArithmeticNs3752} (h : ∀ m, (Y m).T ≠ 0) :
    (coreArithmeticDef_34 Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem core_arithmetic_eq_lem_4644 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → CoreArithmeticNs3752) :
    (coreArithmeticDef_34 Y).CoreArithmeticNs24 (coreArithmeticDef_34 fun m => Y (e m)) := by
  refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
    (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => ?_
  rw [sum_eq_lem_2254, sum_eq_lem_2254]
  exact (e.sum_comp fun m => (Y m).witt_subspace_eq_lem_40 fun l => z ⟨m, l⟩).ge

private def absDef_6 {M : Type} [Fintype M] (Y : Option M → CoreArithmeticNs3752) :
    (coreArithmeticDef_34 Y).V → ((Y none).mul (coreArithmeticDef_34 fun m => Y (some m))).V
  | ⟨none, l⟩ => .inl l
  | ⟨some m, l⟩ => .inr ⟨m, l⟩

private def absDef_92 {M : Type} [Fintype M] (Y : Option M → CoreArithmeticNs3752) :
    ∀ p, ((Y none).mul (coreArithmeticDef_34 fun m => Y (some m))).X (absDef_6 Y p) → (coreArithmeticDef_34 Y).X p
  | ⟨none, _⟩, x => x
  | ⟨some _, _⟩, x => x

theorem core_arithmetic_eq_lem_9122 {M : Type} [Fintype M] (Y : Option M → CoreArithmeticNs3752) (h : ∀ m, (Y m).T ≠ 0) :
    (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ((Y none).mul (coreArithmeticDef_34 fun m => Y (some m))).IsMatrixDetNeZeroPred8 F := by
  refine le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F ?_ (core_arithmetic_ne_zero_lem_10 h))
    (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F ?_ (core_arithmetic_ne_zero_lem_12 (h none) (core_arithmetic_ne_zero_lem_10 fun m => h (some m))))
  · refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (fun v => by cases v <;> rfl) (fun _ _ => True)
      (Sum.rec (motive := fun v => (coreArithmeticDef_34 Y).X (Sum.elim (fun l => ⟨none, l⟩)
        (fun p => ⟨some p.1, p.2⟩) v) → ((Y none).mul (coreArithmeticDef_34 fun m => Y (some m))).X v)
        (fun _ => id) fun _ => id)
      (fun z _ => Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => by
      rw [core_arithmetic_eq_lem_25208, sum_eq_lem_2254, Fintype.sum_option]
      exact add_le_add le_rfl (sum_eq_lem_2254 (fun m => Y (some m)) fun p => z ⟨some p.1, p.2⟩).ge
  · refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (absDef_6 Y) (fun p => by rcases p with ⟨_ | m, l⟩ <;> rfl)
      (fun _ _ => True) (absDef_92 Y) (fun z _ => (Fintype.prod_option fun o =>
        (Y o).T fun l => absDef_92 Y ⟨o, l⟩ (z (absDef_6 Y ⟨o, l⟩))).symm)
      (fun _ _ _ => trivial) fun z _ => by
      rw [core_arithmetic_eq_lem_25208, sum_eq_lem_2254 Y, Fintype.sum_option]
      exact add_le_add le_rfl (sum_eq_lem_2254 _ _).le

theorem sum_eq_lem_1552 {M : Type} [Fintype M] (Y : M → CoreArithmeticNs3752) (h : ∀ m, (Y m).T ≠ 0) :
    (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ∑ m, (Y m).IsMatrixDetNeZeroPred8 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → CoreArithmeticNs3752, (∀ m, (Y m).T ≠ 0) → (coreArithmeticDef_34 Y).IsMatrixDetNeZeroPred8 F = ∑ m, (Y m).IsMatrixDetNeZeroPred8 F)
    ?_ ?_ ?_ M
  · intro α β _ e ih Y h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (core_arithmetic_eq_lem_4644 e Y) (core_arithmetic_ne_zero_lem_10 h)
    have h2 := CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (core_arithmetic_eq_lem_4644 e.symm fun m => Y (e m)) (core_arithmetic_ne_zero_lem_10 fun _ => h _)
    simp only [Equiv.apply_symm_apply] at h2
    rw [le_antisymm h1 h2, ih _ fun _ => h _]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro Y h
    rw [core_arithmetic_ne_zero_lem_738 (a := coreArithmeticDef_34 Y) F ⟨fun p => p.1.elim⟩ (core_arithmetic_ne_zero_lem_10 h)]
    simp
  · intro α _ ih Y h
    rw [core_arithmetic_eq_lem_9122 F Y h, core_arithmetic_eq_lem_13226 F (h none) (core_arithmetic_ne_zero_lem_10 fun _ => h _), ih _ fun _ => h _,
      Fintype.sum_option]

@[reducible] def pow (a : CoreArithmeticNs3752) (n : ℕ) : CoreArithmeticNs3752 where
  V := a.V
  X v := Fin n → a.X v
  T := tensorPower n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  polynomial_rings_lt_lem_158 := n * a.polynomial_rings_lt_lem_158

theorem sum_eq_lem_1736 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).IsMatrixDetNeZeroPred8 F = n * a.IsMatrixDetNeZeroPred8 F := by
  simp only [IsMatrixDetNeZeroPred8, pow, CoreArithmeticNs1488.sum_eq_lem_990 _ ha]
  ring

theorem sum_eq_lem_1304 (a : CoreArithmeticNs3752) (n : ℕ) (z : ∀ v, (pow a n).X v) :
    (pow a n).witt_subspace_eq_lem_40 z = ∑ i, a.witt_subspace_eq_lem_40 fun v => z v i := by
  simp only [witt_subspace_eq_lem_40, pow, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

open Classical in
@[reducible] def convexMeasureDef_462 (a : CoreArithmeticNs3752) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) :
    CoreArithmeticNs3752 :=
  { pow a n with T := fun z => if card_le_of_mvpoly_poly_lem_20 c (z u) = k then tensorPower n a.T z else 0 }

theorem core_arithmetic_le_lem_6244 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (convexMeasureDef_462 a u c n k).T ≠ 0 → (convexMeasureDef_462 a u c n k).IsMatrixDetNeZeroPred8 F ≤ n * s) : a.IsMatrixDetNeZeroPred8 F ≤ s := by
  rw [IsMatrixDetNeZeroPred8, ← le_sub_iff_add_le]
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_1420 _ ha fun n τ hP => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hP
  have hτ := core_arithmetic_eq_lem_23474 hz₀
  have hk : ∀ z : ∀ v, Fin n → a.X v, (∀ v, card_le_of_mvpoly_poly_lem_20 (fun x => x) (z v) = τ v) →
      card_le_of_mvpoly_poly_lem_20 c (z u) = card_le_of_mvpoly_poly_lem_20 c (z₀ u) :=
    fun z hz => core_arithmetic_eq_lem_19602 c ((hz u).trans (hτ u).symm)
  generalize card_le_of_mvpoly_poly_lem_20 c (z₀ u) = k at hk
  have key := CoreArithmeticNs1488.core_arithmetic_le_of_sum_lem_36 (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y) (T := (convexMeasureDef_462 a u c n k).T) (n := 1)
    (wt := (convexMeasureDef_462 a u c n k).wt) (w := IsSumEqPred24 a.wt τ) (fun _ x _ => x)
    (fun v x => card_le_of_mvpoly_poly_lem_20 (fun x => x) x = τ v)
    (fun z hz => (core_arithmetic_eq_lem_2220 _ _ hz).trans ((ite_eq_left (hk z hz)).symm.trans
      (Fin.prod_univ_one fun _ => (convexMeasureDef_462 a u c n k).T z).symm))
    (fun _ => core_arithmetic_eq_zero_lem_242 _ _) (fun z hz => by rw [sum_eq_lem_1074 a.wt hz]; simp) hP
  have hL : (convexMeasureDef_462 a u c n k).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, by simpa [convexMeasureDef_462, hk z₀ hτ, core_arithmetic_eq_lem_2220 _ _ hτ] using hz₀⟩
  have h0 : (convexMeasureDef_462 a u c n k).IsMatrixDetNeZeroPred8 F = (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 (convexMeasureDef_462 a u c n k).T (convexMeasureDef_462 a u c n k).wt +
    n * a.polynomial_rings_lt_lem_158 := rfl
  rw [Nat.cast_one, one_mul] at key
  change (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).val (poly_tot_deg_mem_of_mvpoly_lem (fun _ x => x) a.T n τ) + _ ≤ _ at key
  linarith [h n k hL]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
