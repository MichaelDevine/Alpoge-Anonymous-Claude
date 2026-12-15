module

public import Proofs.CoreArithmetic.CoreArithmeticNs974CompressCoreArithmeticEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs974CombinatoricsGraph1496

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
open Flat (PolynomialRingsNs1990)
variable (F : Flat) (a : CoreArithmeticNs3752) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem core_arithmetic_ne_zero_lem_740 {a : CoreArithmeticNs3752} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (convexMeasureDef_462 a v₀ c n k).T z ≠ 0) : card_le_of_mvpoly_poly_lem_20 c (z v₀) = k ∧ tensorPower n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem core_arithmetic_eq_lem_6556 (n : ℕ) (k : M → ℕ) : (convexMeasureDef_462 a v₀ c n k).CoreArithmeticNs24 (pow a n) := by
  refine CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := convexMeasureDef_462 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, card_le_of_mvpoly_poly_lem_20 c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (core_arithmetic_ne_zero_lem_740 hz).1

theorem core_arithmetic_le_lem_4756 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (convexMeasureDef_462 a v₀ c n k).T ≠ 0) :
    (convexMeasureDef_462 a v₀ c n k).IsMatrixDetNeZeroPred8 F ≤ n * a.IsMatrixDetNeZeroPred8 F :=
  (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (core_arithmetic_eq_lem_6556 a v₀ c n k) h).trans_eq (sum_eq_lem_1736 F ha n)

theorem sum_eq_lem_1388 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.coreArithmeticDef_2944 v₀ g).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + g (x v₀) := by
  have : (a.coreArithmeticDef_2944 v₀ g).witt_subspace_eq_lem_40 x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.polynomial_rings_lt_lem_158 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), witt_subspace_eq_lem_40, add_right_comm]

variable [Fintype M]

theorem sum_eq_lem_220 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (convexMeasureDef_462 a v₀ c n k).T ≠ 0) :
    (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k).IsMatrixDetNeZeroPred8 F = (convexMeasureDef_462 a v₀ c n k).IsMatrixDetNeZeroPred8 F + ∑ m, k m * g m := by
  classical
  have h_le_hyp_7034 (z : ∀ v, Fin n → a.X v) (hz : (convexMeasureDef_462 a v₀ c n k).T z ≠ 0) :
      (pow (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) n).witt_subspace_eq_lem_40 z = (pow a n).witt_subspace_eq_lem_40 z + ∑ m, k m * g m := by
    refine (sum_eq_lem_1304 ..).trans <| (sum_congr rfl fun i _ => sum_eq_lem_1388 a v₀ _ _).trans ?_
    rw [sum_add_distrib, sum_eq_lem_1304, sum_eq_lem_1362 c (z v₀) g, (core_arithmetic_ne_zero_lem_740 hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k).CoreArithmeticNs24 ((convexMeasureDef_462 a v₀ c n k).up (∑ m, k m * g m)) :=
    CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_le_hyp_7034 z hz).trans (add_assoc ..)).le
  have h2 : ((convexMeasureDef_462 a v₀ c n k).up (∑ m, k m * g m)).CoreArithmeticNs24 (convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k) :=
    CoreArithmeticNs24.convex_measure_prop_lem_1706 (b := convexMeasureDef_462 (a.coreArithmeticDef_2944 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_le_hyp_7034 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F h1 h) (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F h2 h)).trans (add_assoc ..).symm

variable (Y : M → CoreArithmeticNs3752)

theorem sum_eq_lem_484 (z : ∀ v, (a.coreArithmeticDef_46 v₀ c Y).X v) : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).polynomial_rings_lt_lem_158 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.coreArithmeticDef_46 v₀ c Y).witt_subspace_eq_lem_40 z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.coreArithmeticDef_46 v₀ c Y).wt v (z v) + a.polynomial_rings_lt_lem_158 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (sum_eq_lem_1388 a v₀ (fun x => (Y (c x)).polynomial_rings_lt_lem_158) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v}

theorem pattern (hz : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_740 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [prod_iff_lem]
  exact core_arithmetic_iff_lem_710 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, Comp2 (convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem core_arithmetic_eq_lem_1068 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z =
    (convexMeasureDef_462 a v₀ c n k).T (fun v => z (.inl v)) * (coreArithmeticDef_34 fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_eq_lem_44 Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem core_arithmetic_eq_lem_18378 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).witt_subspace_eq_lem_40 z =
    (convexMeasureDef_462 a v₀ c n k).witt_subspace_eq_lem_40 (fun v => z (.inl v)) + (coreArithmeticDef_34 fun m => pow (Y m) (k m)).witt_subspace_eq_lem_40 ξ := by
  refine (sum_eq_lem_1304 (a.coreArithmeticDef_46 v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => sum_eq_lem_484 a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum_eq_lem_1304 a n _).symm (sum_eq_lem_1414 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem core_arithmetic_eq_lem_5456 :
    ((convexMeasureDef_462 a v₀ c n k).mul (coreArithmeticDef_34 fun m => pow (Y m) (k m))).CoreArithmeticNs24 (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v} (hz : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, Comp2 P h (z (.inr p)) ξ) :
      Comp2 (convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.core_arithmetic_iff_lem_24 i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨(a.coreArithmeticDef_46 v₀ c Y).V, (a.coreArithmeticDef_46 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, Comp2 P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, Comp2 P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((core_arithmetic_eq_lem_1068 _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((core_arithmetic_eq_lem_18378 _ hc).trans <| Eq.symm <| (core_arithmetic_eq_lem_25208 ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.core_arithmetic_mem_lem_30 h2
  · have h : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (core_arithmetic_ne_zero_lem_740 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => core_arithmetic_iff_lem_1028 (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (core_arithmetic_eq_lem_1068 (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def IsCoreArithmeticNeZeroPred30 : CoreArithmeticNs3752 := a.IsTensorLiouvillePropPred4 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem core_arithmetic_eq_lem_2546 {x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v}
    (hx : (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (core_arithmetic_ne_zero_lem_740 hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem core_arithmetic_eq_lem_4672 {x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T x = (convexMeasureDef_462 a v₀ c n k).T fun v => x (.inl v) := by
  have h : tensorPower n (IsCoreArithmeticNeZeroPred30 a v₀ c Y).T x = tensorPower n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem core_arithmetic_eq_lem_1270 (x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v) :
    (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).witt_subspace_eq_lem_40 x = (convexMeasureDef_462 a v₀ c n k).witt_subspace_eq_lem_40 fun v => x (.inl v) := by
  classical
  exact (sum_eq_lem_1304 _ n x).trans ((sum_congr rfl fun i _ => sum_eq_lem_1594 ..).trans (sum_eq_lem_1304 a n _).symm)

theorem core_arithmetic_eq_lem_12552 : (convexMeasureDef_462 (a.coreArithmeticDef_46 v₀ c Y) (.inl v₀) c n k).CoreArithmeticNs24
    ((convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).mul (coreArithmeticDef_34 fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.coreArithmeticDef_46 v₀ c Y).X v} {x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v}
      (hx : (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, Comp2 (convex_measure_eq_lem_120 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, Comp2 (convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [core_arithmetic_eq_lem_2546 hx, e] at hξ
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨(a.coreArithmeticDef_46 v₀ c Y).V, (a.coreArithmeticDef_46 v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, Comp2 (convex_measure_eq_lem_120 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, Comp2 (convex_measure_eq_lem_120 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, Comp2 (convex_measure_eq_lem_120 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(convex_measure_eq_lem_120 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (card_le_of_mvpoly_poly_lem_20 c) (hA (.inl v₀))).symm.trans (core_arithmetic_ne_zero_lem_740 h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(core_arithmetic_eq_lem_1068 h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (core_arithmetic_eq_lem_4672 (core_arithmetic_eq_lem_2546 h0)).trans (congrArg _ e),
      ((core_arithmetic_eq_lem_18378 h hc).trans <| Eq.symm <| (core_arithmetic_eq_lem_25208 ..).trans <| congrArg (· + _) <|
        (core_arithmetic_eq_lem_1270 ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (core_arithmetic_eq_lem_2546 (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (core_arithmetic_eq_lem_2546 (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.core_arithmetic_exists_lem_10
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => prod_exists_lem_26 (h p.1) (hp p)
    let x : ∀ v, Fin n → (IsCoreArithmeticNeZeroPred30 a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((core_arithmetic_eq_lem_1068 h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (core_arithmetic_eq_lem_4672 (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem sum_ne_zero_lem_36 : (coreArithmeticDef_34 fun m => pow (Y m) (k m)).T ≠ 0 := core_arithmetic_ne_zero_lem_10 fun m => core_arithmetic_ne_zero_lem_650 (hY m) _

theorem sum_ne_zero_lem_50 : (coreArithmeticDef_34 fun m => pow (Y m) (k m)).IsMatrixDetNeZeroPred8 F = ∑ m, k m * (Y m).IsMatrixDetNeZeroPred8 F :=
  (sum_eq_lem_1552 F _ fun m => core_arithmetic_ne_zero_lem_650 (hY m) _).trans (sum_congr rfl fun m _ => sum_eq_lem_1736 F (hY m) _)

include ha

theorem core_arithmetic_ne_zero_lem_756 : (a.coreArithmeticDef_46 v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (core_arithmetic_eq_lem_21938 (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem core_arithmetic_le_lem_480 : (a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).IsMatrixDetNeZeroPred8 F ≤ (a.coreArithmeticDef_46 v₀ c Y).IsMatrixDetNeZeroPred8 F := by
  refine core_arithmetic_le_lem_6244 F (a := a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F) ha v₀ c fun n k h => ?_
  have h0 := core_arithmetic_ne_zero_lem_12 (a := convexMeasureDef_462 a v₀ c n k) h (sum_ne_zero_lem_36 k hY)
  have hs := core_arithmetic_eq_lem_5456 a v₀ c Y n k
  have h1 := (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs h0).trans (core_arithmetic_le_lem_4756 F _ _ _ (core_arithmetic_ne_zero_lem_756 v₀ c ha hY) (CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs h0))
  rw [core_arithmetic_eq_lem_13226 F (a := convexMeasureDef_462 a v₀ c n k) h (sum_ne_zero_lem_36 k hY), sum_ne_zero_lem_50 F k hY] at h1
  exact (sum_eq_lem_220 F a v₀ c (fun m => (Y m).IsMatrixDetNeZeroPred8 F) h).trans_le h1

theorem core_arithmetic_le_lem_1450 :
    (a.coreArithmeticDef_46 v₀ c Y).IsMatrixDetNeZeroPred8 F ≤ ((IsCoreArithmeticNeZeroPred30 a v₀ c Y).coreArithmeticDef_2944 (.inl v₀) fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).IsMatrixDetNeZeroPred8 F := by
  have hB : (IsCoreArithmeticNeZeroPred30 a v₀ c Y).T ≠ 0 := by
    classical
    exact CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (combinatorics_graph_eq_lem_3322 ..) ha
  refine core_arithmetic_le_lem_6244 F (core_arithmetic_ne_zero_lem_756 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := core_arithmetic_eq_lem_12552 a v₀ c Y n k
  have h0 : (convexMeasureDef_462 (IsCoreArithmeticNeZeroPred30 a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs h
  rw [core_arithmetic_eq_lem_13226 F h0 (sum_ne_zero_lem_36 k hY), sum_ne_zero_lem_50 F k hY] at h1
  exact (h1.trans_eq (sum_eq_lem_220 F _ _ _ (fun m => (Y m).IsMatrixDetNeZeroPred8 F) h0).symm).trans
    (core_arithmetic_le_lem_4756 F ((IsCoreArithmeticNeZeroPred30 a v₀ c Y).coreArithmeticDef_2944 (.inl v₀) fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F) (.inl v₀) c hB h0)

omit ha hY in
theorem core_arithmetic_prop_lem_2954 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlaneR2) (g : a.X v₀ → ℝ) :
    ((a.IsTensorLiouvillePropPred4 v₀ c q).coreArithmeticDef_2944 (.inl v₀) g).CoreArithmeticNs24 ((a.coreArithmeticDef_2944 v₀ g).IsTensorLiouvillePropPred4 v₀ c q) :=
  CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := (a.IsTensorLiouvillePropPred4 v₀ c q).coreArithmeticDef_2944 (.inl v₀) g) (b := (a.coreArithmeticDef_2944 v₀ g).IsTensorLiouvillePropPred4 v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((sum_eq_lem_1388 ..).trans <| Eq.symm <| (sum_eq_lem_1594 (a.coreArithmeticDef_2944 v₀ g) v₀ c q z).trans <| (sum_eq_lem_1388 ..).trans <|
      congrArg (· + _) (sum_eq_lem_1594 a v₀ c q z).symm).le

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
