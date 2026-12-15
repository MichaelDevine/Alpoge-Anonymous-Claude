module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs974CoreArithmeticNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs974ExpSumLePart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)

def CombinatoricsGraphNs60 (F F' : Flat) : Prop :=
  ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, F'.val x = F.val { x with y := fun v => coreArithmeticDef_1164 (x.y v) }

def CoreArithmeticNs3752.IsCombinatoricsGraphNeZeroPred6 (a : CoreArithmeticNs3752) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace CoreArithmeticNs3752
variable (F : Flat) {G : ℝ} {a b c : CoreArithmeticNs3752}

private theorem combinatorics_graph_le_lem_808 {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlaneR2) : F.g y = PolynomialRingsNs1990 y := by
  cases isEmpty_or_nonempty V
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592] <;> simp [Flat.PolynomialRingsNs1990]
  · exact F.convex_measure_eq_lem_3028 y

theorem exp_ne_zero_lem_4 (G : ℝ) (a : CoreArithmeticNs3752) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem exp_eq_zero_lem_12 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.IsMatrixDetNeZeroPred8 F / G) := by
  simp [ex, h]
theorem exp_ne_zero_lem_16 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem exp_le_lem_674 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G ha]; exact mul_nonneg (exp_ne_zero_lem_4 F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [exp_eq_zero_lem_12 F G ha, exp_eq_zero_lem_12 F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem combinatorics_graph_le_lem_1720 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F) :
    a.ex F G ≤ b.ex F G := by
  simpa using exp_le_lem_674 F hG (s := 0) (by simpa using h)

theorem exp_lt_lem_30 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [exp_eq_zero_lem_12 F G h]; exact Real.exp_pos _
theorem exp_eq_zero_lem_2 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : CoreArithmeticNs3752) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F _ ha, exp_ne_zero_lem_16 F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [exp_eq_zero_lem_12 F _ ha, exp_eq_zero_lem_12 F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem exp_eq_lem_26 (a : CoreArithmeticNs3752) (c : ℝ) : (a.up c).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + c := by
  exact (add_assoc _ _ _).symm
theorem exp_eq_zero_lem (a : CoreArithmeticNs3752) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G ha, exp_ne_zero_lem_16 F G (a := a.up c) ha, mul_zero]
  rw [exp_eq_zero_lem_12 F G ha, exp_eq_zero_lem_12 F G (a := a.up c) ha, exp_eq_lem_26, ← Real.exp_add, add_div,
    add_comm]

theorem TensorLiouvilleNs146.core_arithmetic_eq_lem_114 (a : CoreArithmeticNs3752) : a.TensorLiouvilleNs146 a := Relation.ReflTransGen.refl
theorem TensorLiouvilleNs146.trans (h : a.TensorLiouvilleNs146 b) (h' : b.TensorLiouvilleNs146 c) : a.TensorLiouvilleNs146 c := Relation.ReflTransGen.trans h h'
theorem CoreArithmeticNs24.IsAbsExistsPred156 (h : a.CoreArithmeticNs24 b) : a.TensorLiouvilleNs146 b := Relation.ReflTransGen.single h

theorem TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.TensorLiouvilleNs146 b :=
  (CoreArithmeticNs974.CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem h hy f r hT hw).IsAbsExistsPred156

private theorem TensorLiouvilleNs146.both (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs ih.1, ih.2.trans (CoreArithmeticNs974.CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs ih.1)⟩

theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_76 (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := (h.both F h0).2
theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_722 (h : a.TensorLiouvilleNs146 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  combinatorics_graph_le_lem_1720 F hG (h.both F)
theorem PolynomialRingsLemmasNs.combinatorics_graph_le_lem_722 (h : a.PolynomialRingsLemmasNs b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  combinatorics_graph_le_lem_1720 F hG fun h0 =>
    ⟨CoreArithmeticNs974.PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 h h0, CoreArithmeticNs974.PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 F h h0⟩

theorem core_arithmetic_eq_lem_13226 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F + b.IsMatrixDetNeZeroPred8 F :=
  CoreArithmeticNs974.core_arithmetic_eq_lem_13226 F ha hb
theorem exp_eq_zero_lem_6 (a b : CoreArithmeticNs3752) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G ha, zero_mul, exp_ne_zero_lem_16]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [exp_ne_zero_lem_16 F G hb, mul_zero, exp_ne_zero_lem_16]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [exp_eq_zero_lem_12 F G ha, exp_eq_zero_lem_12 F G hb,
    exp_eq_zero_lem_12 F G (CoreArithmeticNs974.core_arithmetic_ne_zero_lem_12 ha hb), core_arithmetic_eq_lem_13226 F ha hb, add_div, Real.exp_add]

theorem log_card_eq_lem_20 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlaneR2) : (tensor_liouville_prop_lem_2 M y).IsMatrixDetNeZeroPred8 F = PolynomialRingsNs1990 y * Real.log (Fintype.card M) := by
  classical
  have hT : (tensor_liouville_prop_lem_2 M y).T = core_arithmetic_prop_lem_1934 univ := by
    funext (z : V → M); simp only [tensor_liouville_prop_lem_2, core_arithmetic_prop_lem_1934]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (tensor_liouville_prop_lem_2 M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, core_arithmetic_prop_lem_1934] : (tensor_liouville_prop_lem_2 M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [IsMatrixDetNeZeroPred8, show (tensor_liouville_prop_lem_2 M y).wt = 0 from rfl, CoreArithmeticNs1488.core_arithmetic_eq_lem_9288 _ h0, hT]
  exact (add_zero _).trans ((F.tensor_liouville_prop_lem_2 (A := M) y).trans (by rw [combinatorics_graph_le_lem_808]))

theorem matrix_sum_prod_eq_lem {ι : Type} [Fintype ι] (a : CoreArithmeticNs3752) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : PolynomialRingsNs1990 a.y ≤ G) : (a.IsCoreArithmeticEqPred1516 (∑ i, T i)).ex F G ≤ ∑ i, (a.IsCoreArithmeticEqPred1516 (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (exp_ne_zero_lem_16 (a := a.IsCoreArithmeticEqPred1516 _) F G hs).trans_le (sum_nonneg fun i _ => exp_ne_zero_lem_4 F G _)
  have e : ∀ U, U ≠ 0 → (a.IsCoreArithmeticEqPred1516 U).ex F G =
      Real.exp ((coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 U a.wt / G) * Real.exp (a.polynomial_rings_lt_lem_158 / G) := fun U hU => by
    rw [exp_eq_zero_lem_12 F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (CoreArithmeticNs1488.exp_sum_ne_zero_lem_4 _ T a.wt (by simpa [coreArithmeticDef_2422, combinatorics_graph_le_lem_808] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => exp_ne_zero_lem_4 F G _

open Classical in
theorem sum_le_lem_1292 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.IsCombinatoricsGraphNeZeroPred6 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ PolynomialRingsNs1990 fun v : S => a.y v) :
    ∑ m, (a.IsCoreArithmeticEqPred1516 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G ha]
    exact (sum_eq_zero fun m _ => exp_ne_zero_lem_16 F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [exp_eq_zero_lem_12 F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => exp_ne_zero_lem_16 F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => exp_eq_zero_lem_12 F G m.2).trans_le
    (CoreArithmeticNs974.exp_sum_le_of_inj_lem F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem log_exp_card_le_lem_8 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.IsCombinatoricsGraphNeZeroPred6 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) -
      PolynomialRingsNs1990 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine exp_le_lem_674 F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold IsTensorLiouvillePropPred4; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, CoreArithmeticNs974.log_card_le_lem_62 F a v₀ q c ha S hc h₀⟩

theorem combinatorics_graph_prop_lem_1560 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) : a.TensorLiouvilleNs146 (a.IsTensorLiouvillePropPred4 v₀ c q) :=
  (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 a v₀ c q).IsAbsExistsPred156

theorem log_exp_card_le_lem_26 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : CoreArithmeticNs3752)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    a.ex F G * Real.exp ((PolynomialRingsNs1990 (Sum.elim a.y q) - PolynomialRingsNs1990 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.IsTensorLiouvillePropPred4 v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [exp_ne_zero_lem_16 F G ha] using exp_ne_zero_lem_4 F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := CoreArithmeticNs974.log_card_le_lem_88 F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← exp_eq_zero_lem]
  exact combinatorics_graph_le_lem_1720 F hG fun _ =>
    ⟨CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 a v₀ c q) ha, by rw [exp_eq_lem_26]; exact key⟩

theorem combinatorics_graph_le_lem_842 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → CoreArithmeticNs3752)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.coreArithmeticDef_2944 v₀ fun x => (Y (c x)).IsMatrixDetNeZeroPred8 F).ex F G ≤ (a.coreArithmeticDef_46 v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G (a := a.coreArithmeticDef_2944 _ _) ha]; exact exp_ne_zero_lem_4 F G _
  exact combinatorics_graph_le_lem_1720 F hG fun _ =>
    ⟨CoreArithmeticNs974.core_arithmetic_ne_zero_lem_756 v₀ c ha hY, CoreArithmeticNs974.core_arithmetic_le_lem_480 F v₀ c ha hY⟩

open Classical in
theorem log_exp_card_le_lem_6 {M : Type} [Fintype M] (a : CoreArithmeticNs3752) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.IsCombinatoricsGraphNeZeroPred6 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → CoreArithmeticNs3752) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.coreArithmeticDef_46 v₀ (c v₀) Y).ex F G ≤ (a.coreArithmeticDef_2944 v₀ fun x => (Y (c v₀ x)).IsMatrixDetNeZeroPred8 F).ex F G *
      Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        PolynomialRingsNs1990 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F G (a := a.coreArithmeticDef_46 _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (exp_ne_zero_lem_4 F G _) (Real.exp_pos _).le
  have hs := CoreArithmeticNs974.core_arithmetic_prop_lem_2954 v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).IsMatrixDetNeZeroPred8 F
  have h1 := CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs974.combinatorics_graph_eq_lem_3322 a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (combinatorics_graph_le_lem_1720 F hG fun _ => ⟨CoreArithmeticNs974.CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs h1,
    (CoreArithmeticNs974.core_arithmetic_le_lem_1450 F v₀ (c v₀) ha hY).trans (CoreArithmeticNs974.CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs h1)⟩).trans
    (log_exp_card_le_lem_8 F (a.coreArithmeticDef_2944 v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem combinatorics_graph_le_lem_906 (a : CoreArithmeticNs3752) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.core_arithmetic_mem_lem_676 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.core_arithmetic_mem_lem_676 y w c).ex F G ^ (1 - θ) * (a.core_arithmetic_mem_lem_676 y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.core_arithmetic_mem_lem_676 y w c).ex F G = 0 from fun _ _ _ => exp_ne_zero_lem_16 F G ha]
    exact mul_nonneg (Real.rpow_nonneg (exp_ne_zero_lem_4 F G _) _) (Real.rpow_nonneg (exp_ne_zero_lem_4 F G _) _)
  have core_arithmetic_eq_lem_15176 := (convex_measure_eq_of_convex_lem_4 F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at core_arithmetic_eq_lem_15176
  have E : ∀ y w c, (a.core_arithmetic_mem_lem_676 y w c).ex F G = Real.exp (((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + c) / G) :=
    fun _ _ _ => exp_eq_zero_lem_12 F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem combinatorics_graph_lt_lem_448 (hF : F.WittSubspaceNs908) (a : CoreArithmeticNs3752) {t : ℝ} (ht : 0 ≤ t) : (a.tensorLiouvilleDef_6 t).IsMatrixDetNeZeroPred8 F = t * a.IsMatrixDetNeZeroPred8 F := by
  rw [IsMatrixDetNeZeroPred8, IsMatrixDetNeZeroPred8, mul_add, ← convex_measure_eq_lem_6720 F hF a.y a.wt ht]; rfl
theorem combinatorics_graph_eq_zero_lem_56 (hF : F.WittSubspaceNs908) (a : CoreArithmeticNs3752) {t : ℝ} (ht : 0 < t) :
    (a.tensorLiouvilleDef_6 t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [exp_ne_zero_lem_16 F _ ha, exp_ne_zero_lem_16 F _ (a := a.tensorLiouvilleDef_6 t) ha]
  rw [exp_eq_zero_lem_12 F _ ha, exp_eq_zero_lem_12 F _ (a := a.tensorLiouvilleDef_6 t) ha, combinatorics_graph_lt_lem_448 F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem combinatorics_graph_eq_lem_92 (a : CoreArithmeticNs3752) (h : a.T ≠ 0) (c : EuclideanPlaneR2) : (a.shift c).IsMatrixDetNeZeroPred8 F = a.IsMatrixDetNeZeroPred8 F := by
  exact congrArg (· + a.polynomial_rings_lt_lem_158) (convex_measure_eq_lem_6514 F a.y a.wt c)

theorem combinatorics_graph_eq_lem_1622 {F F' : Flat} (h : CombinatoricsGraphNs60 F F') (a : CoreArithmeticNs3752) : a.IsMatrixDetNeZeroPred8 F' = a.matrix_lt_lem.IsMatrixDetNeZeroPred8 F := by
  simp only [IsMatrixDetNeZeroPred8, matrix_lt_lem, core_arithmetic_mem_lem_676, CoreArithmeticNs1488.IsAbsExistsPred88, coreArithmeticDef_2422, h _]
  rfl
end CoreArithmeticNs3752

theorem combinatorics_graph_eq_lem_2560 (F : Flat) (h : F.WittSubspaceNs908) : ∃ F' : Flat, F'.WittSubspaceNs908 ∧ CombinatoricsGraphNs60 F F' :=
  convex_measure_eq_lem_5630 F h
theorem CombinatoricsGraphNs60.symm {F F' : Flat} (h : CombinatoricsGraphNs60 F F') : CombinatoricsGraphNs60 F' F := by
  intro x
  have r : ∀ p : EuclideanPlaneR2, coreArithmeticDef_1164 (coreArithmeticDef_1164 p) = p := fun p => by ext i; fin_cases i <;> simp [coreArithmeticDef_1164]
  rw [h]; cases x; simp [r]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
