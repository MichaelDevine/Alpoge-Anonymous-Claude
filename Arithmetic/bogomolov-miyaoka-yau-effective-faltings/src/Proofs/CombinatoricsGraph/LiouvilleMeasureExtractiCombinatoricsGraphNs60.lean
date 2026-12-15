module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEq
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs974ExpSumLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)

def CombinatoricsGraphNs60 (F F' : Flat) : Prop := ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, F'.val x = F.val { x with y := fun v => coreArithmeticDef_1164 (x.y v) }

def CoreArithmeticNs3752.IsCombinatoricsGraphNeZeroPred6 (a : CoreArithmeticNs3752) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace CoreArithmeticNs3752
variable (F : Flat) {G : ℝ} {a b c : CoreArithmeticNs3752}

theorem exp_ne_zero_lem_4 (G : ℝ) (a : CoreArithmeticNs3752) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem exp_eq_zero_lem_12 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.IsMatrixDetNeZeroPred8 F / G) := ite_eq_right h
theorem exp_ne_zero_lem_16 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem exp_le_lem_674 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (exp_ne_zero_lem_16 F G h0).trans_le (mul_nonneg (exp_ne_zero_lem_4 F G b) (Real.exp_pos _).le)
  · rw [exp_eq_zero_lem_12 F G h0, exp_eq_zero_lem_12 F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem combinatorics_graph_le_lem_1720 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F) : a.ex F G ≤ b.ex F G := by
  simpa using exp_le_lem_674 F hG (s := 0) (by simpa using h)

theorem exp_lt_lem_30 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (exp_eq_zero_lem_12 F G h).symm
theorem exp_eq_zero_lem_2 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : CoreArithmeticNs3752) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [exp_ne_zero_lem_16 F G h0, exp_ne_zero_lem_16 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [exp_eq_zero_lem_12 F G h0, exp_eq_zero_lem_12 F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem exp_eq_lem_26 (a : CoreArithmeticNs3752) (c : ℝ) : (a.up c).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + c := (add_assoc ..).symm
theorem exp_eq_zero_lem (a : CoreArithmeticNs3752) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [exp_ne_zero_lem_16 F G h0, exp_ne_zero_lem_16 F G (a := a.up c) h0, mul_zero]
  · rw [exp_eq_zero_lem_12 F G h0, exp_eq_zero_lem_12 F G (a := a.up c) h0, exp_eq_lem_26, add_div, Real.exp_add, mul_comm]

theorem TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (a : CoreArithmeticNs3752) : a.TensorLiouvilleNs146 a := Relation.ReflTransGen.refl
theorem TensorLiouvilleNs146.trans (h : a.TensorLiouvilleNs146 b) (h' : b.TensorLiouvilleNs146 c) : a.TensorLiouvilleNs146 c := Relation.ReflTransGen.trans h h'
theorem CoreArithmeticNs24.IsAbsExistsPred156 (h : a.CoreArithmeticNs24 b) : a.TensorLiouvilleNs146 b := Relation.ReflTransGen.single h

theorem TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.TensorLiouvilleNs146 b :=
  CoreArithmeticNs24.IsAbsExistsPred156 (CoreArithmeticNs974.CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem h hy f r hT hw)
theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_76 (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := CoreArithmeticNs974.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F h h0
theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_722 (h : a.TensorLiouvilleNs146 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  combinatorics_graph_le_lem_1720 F hG fun h0 => ⟨CoreArithmeticNs974.TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 h h0, CoreArithmeticNs974.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F h h0⟩
theorem PolynomialRingsLemmasNs.combinatorics_graph_le_lem_722 (h : a.PolynomialRingsLemmasNs b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  combinatorics_graph_le_lem_1720 F hG fun h0 => ⟨CoreArithmeticNs974.PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 h h0, CoreArithmeticNs974.PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 F h h0⟩

theorem core_arithmetic_eq_lem_13226 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + b.IsMatrixDetNeZeroPred8 F := CoreArithmeticNs974.core_arithmetic_eq_lem_13226 F ha hb
theorem exp_eq_zero_lem_6 (a b : CoreArithmeticNs3752) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G ha, zero_mul]
    exact exp_ne_zero_lem_16 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [exp_ne_zero_lem_16 F G hb, mul_zero]
    exact exp_ne_zero_lem_16 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [exp_eq_zero_lem_12 F G ha, exp_eq_zero_lem_12 F G hb, exp_eq_zero_lem_12 F G (CoreArithmeticNs974.core_arithmetic_ne_zero_lem_12 ha hb), core_arithmetic_eq_lem_13226 F ha hb, add_div,
    Real.exp_add]

theorem log_card_eq_lem_20 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlaneR2) :
    (tensor_liouville_prop_lem_2 M y).IsMatrixDetNeZeroPred8 F = PolynomialRingsNs1990 y * Real.log (Fintype.card M) := by
  classical
  have hT : (tensor_liouville_prop_lem_2 M y).T = core_arithmetic_prop_lem_1934 (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← CoreArithmeticNs974.convex_measure_eq_lem_3028 F, ← F.tensor_liouville_prop_lem_2, ← core_arithmetic_eq_lem_6898, ← CoreArithmeticNs1488.core_arithmetic_eq_lem_9288 _ (core_arithmetic_ne_zero_lem_664 _)]
  exact (add_zero _).trans (congrArg (fun T => (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 (X := fun _ => M) T 0) hT)

theorem matrix_sum_prod_eq_lem {ι : Type} [Fintype ι] (a : CoreArithmeticNs3752) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : PolynomialRingsNs1990 a.y ≤ G) :
    (a.IsCoreArithmeticEqPred1516 (∑ i, T i)).ex F G ≤ ∑ i, (a.IsCoreArithmeticEqPred1516 (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (exp_ne_zero_lem_16 F G (a := a.IsCoreArithmeticEqPred1516 _) h0).trans_le (sum_nonneg fun _ _ => exp_ne_zero_lem_4 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).exp_sum_ne_zero_lem_4 T a.wt ((CoreArithmeticNs974.convex_measure_eq_lem_3028 F a.y).trans_le h) hG h0) (Real.exp_pos (a.polynomial_rings_lt_lem_158 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (exp_eq_zero_lem_12 F G (a := a.IsCoreArithmeticEqPred1516 _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (exp_eq_zero_lem_12 F G (a := a.IsCoreArithmeticEqPred1516 _) hi).symm
  · exact (exp_ne_zero_lem_16 F G (a := a.IsCoreArithmeticEqPred1516 _) (not_not.1 hi)).symm

open Classical in
theorem sum_le_lem_1292 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.IsCombinatoricsGraphNeZeroPred6 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ PolynomialRingsNs1990 fun v : S => a.y v) :
    ∑ m, (a.IsCoreArithmeticEqPred1516 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => exp_ne_zero_lem_16 F G (funext fun x => ?_)).trans_le (exp_ne_zero_lem_4 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [exp_eq_zero_lem_12 F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => exp_ne_zero_lem_16 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => exp_eq_zero_lem_12 F G m.2).trans_le
    (CoreArithmeticNs974.exp_sum_le_of_inj_lem F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem log_exp_card_le_lem_8 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.IsCombinatoricsGraphNeZeroPred6 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) - PolynomialRingsNs1990 fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  exp_le_lem_674 F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, CoreArithmeticNs974.log_card_le_lem_62 F a v₀ q c h0 S hc h₀⟩

theorem combinatorics_graph_prop_lem_1560 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → EuclideanPlaneR2) : a.TensorLiouvilleNs146 (a.IsTensorLiouvillePropPred4 v₀ c q) := CoreArithmeticNs24.IsAbsExistsPred156 (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 a v₀ c q)

theorem log_exp_card_le_lem_26 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : CoreArithmeticNs3752) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    a.ex F G * Real.exp ((PolynomialRingsNs1990 (Sum.elim a.y q) - PolynomialRingsNs1990 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.IsTensorLiouvillePropPred4 v₀ c q).ex F G := by
  rw [mul_comm, ← exp_eq_zero_lem]
  refine combinatorics_graph_le_lem_1720 F hG fun h0 => ⟨CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (exp_eq_lem_26 ..).trans_le (CoreArithmeticNs974.log_card_le_lem_88 F a v₀ q c' ρ h0 hT hw hc)

theorem combinatorics_graph_le_lem_842 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → CoreArithmeticNs3752)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).ex F G ≤ (a.coreArithmeticDef_46 v₀ c Y).ex F G :=
  combinatorics_graph_le_lem_1720 F hG fun h0 => ⟨CoreArithmeticNs974.core_arithmetic_ne_zero_lem_756 v₀ c h0 hY, CoreArithmeticNs974.core_arithmetic_le_lem_480 F v₀ c h0 hY⟩

open Classical in
theorem log_exp_card_le_lem_6 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.IsCombinatoricsGraphNeZeroPred6 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → CoreArithmeticNs3752) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.coreArithmeticDef_46 v₀ (c v₀) Y).ex F G ≤ (a.coreArithmeticDef_2944 v₀ fun x => (Y (c v₀ x)).IsMatrixDetNeZeroPred8 F).ex F G *
      Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - PolynomialRingsNs1990 fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (log_exp_card_le_lem_8 F (a.coreArithmeticDef_2944 v₀ fun x => (Y (c v₀ x)).IsMatrixDetNeZeroPred8 F) S c hc h₀ _ hG)
  refine le_trans (combinatorics_graph_le_lem_1720 F hG fun h => ?_) ((CoreArithmeticNs974.core_arithmetic_prop_lem_2954 v₀ (c v₀) _ _).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, CoreArithmeticNs974.core_arithmetic_le_lem_1450 F v₀ (c v₀) h0 hY⟩

theorem combinatorics_graph_le_lem_906 (a : CoreArithmeticNs3752) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.core_arithmetic_mem_lem_676 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.core_arithmetic_mem_lem_676 y w c).ex F G ^ (1 - θ) * (a.core_arithmetic_mem_lem_676 y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (exp_ne_zero_lem_4 ..) _) (Real.rpow_nonneg (exp_ne_zero_lem_4 ..) _))
  have h := (convex_measure_eq_of_convex_lem_4 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.core_arithmetic_mem_lem_676 y w c).ex F G = Real.exp (((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem combinatorics_graph_lt_lem_448 (hF : F.WittSubspaceNs908) (a : CoreArithmeticNs3752) {t : ℝ} (ht : 0 ≤ t) : (a.tensorLiouvilleDef_6 t).IsMatrixDetNeZeroPred8 F = t * a.IsMatrixDetNeZeroPred8 F :=
  (congrArg (· + t * a.polynomial_rings_lt_lem_158) (convex_measure_eq_lem_6720 F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem combinatorics_graph_eq_zero_lem_56 (hF : F.WittSubspaceNs908) (a : CoreArithmeticNs3752) {t : ℝ} (ht : 0 < t) : (a.tensorLiouvilleDef_6 t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [exp_ne_zero_lem_16 F G h0, exp_ne_zero_lem_16 F _ (a := a.tensorLiouvilleDef_6 t) h0]
  · rw [exp_eq_zero_lem_12 F G h0, exp_eq_zero_lem_12 F _ (a := a.tensorLiouvilleDef_6 t) h0, combinatorics_graph_lt_lem_448 F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem combinatorics_graph_eq_lem_92 (a : CoreArithmeticNs3752) (h : a.T ≠ 0) (c : EuclideanPlaneR2) : (a.shift c).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F :=
  have _ := h
  congrArg (· + a.polynomial_rings_lt_lem_158) (convex_measure_eq_lem_6514 F a.y a.wt c)

theorem combinatorics_graph_eq_lem_1622 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (a : CoreArithmeticNs3752) : a.IsMatrixDetNeZeroPred8 F' = a.matrix_lt_lem.IsMatrixDetNeZeroPred8 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (core_arithmetic_eq_lem_4396 R a.y) = F.val (core_arithmetic_eq_lem_4396 R fun v => coreArithmeticDef_1164 (a.y v)) := h _
  change _ = (coreArithmeticDef_2422 F.toLogPlacedTensorCost fun v => coreArithmeticDef_1164 (a.y v)).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158
  simp only [IsMatrixDetNeZeroPred8, CoreArithmeticNs1488.IsAbsExistsPred88, core_arithmetic_eq_lem_6898, h1]
end CoreArithmeticNs3752

theorem combinatorics_graph_eq_lem_2560 (F : Flat) (h : F.WittSubspaceNs908) : ∃ F' : Flat, F'.WittSubspaceNs908 ∧ CombinatoricsGraphNs60 F F' := convex_measure_eq_lem_5630 F h
theorem CombinatoricsGraphNs60.symm {F F' : Flat} (h : CombinatoricsGraphNs60 F F') : CombinatoricsGraphNs60 F' F := fun x => by
  have h2 (p : EuclideanPlaneR2) : coreArithmeticDef_1164 (coreArithmeticDef_1164 p) = p := by
    ext i
    fin_cases i <;> simp [coreArithmeticDef_1164]
  simp only [h _, h2]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
