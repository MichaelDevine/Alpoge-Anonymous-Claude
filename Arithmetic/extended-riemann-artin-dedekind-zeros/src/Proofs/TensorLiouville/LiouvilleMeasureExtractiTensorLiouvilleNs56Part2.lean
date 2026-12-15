module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiExpIntegralPart2
import Proofs.CoreArithmetic.ConvexMeasureLatticeNs4CoreArithmetic1566Part2
import Proofs.ConvexMeasure.ConvexMeasureLatticeNs4LatticeConvexMeasureLePart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def TensorLiouvilleNs56 (r : PolynomialRingsNs2058 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : PolynomialRingsNs2058 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    CoreArithmeticNs2054 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure ExpStruct4 (r : PolynomialRingsNs2058 C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.MatrixStruct16 u c₀
  kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : IsNormAbsLePred σ b ≤ r.mvpoly_poly_eq_lem ⟨pr 0, 0⟩ ⟨u, 0⟩

structure ExpStruct12 (r : PolynomialRingsNs2058 C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.CoreArithmeticNs898 τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - IsNormAbsLePred σ b ≤ r.mvpoly_poly_eq_lem ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace TensorLiouvilleNs56
variable {r : PolynomialRingsNs2058 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : TensorLiouvilleNs56 r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : CoreArithmeticNs1212 r)
include h hc hr

private theorem convex_measure_exists_lem_112 : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : PolynomialRingsNs2058 _ _),
    ConvexMeasureLatticeNs4.ComplexAnalyticNs64 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem exp_norm_eq_lem (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := convex_measure_exists_lem_112 h hc hr
  rw [← hr j, hC.exp_norm_eq_lem j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem exp_eq_lem_6 (j : J) (c b : ℝ) : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * IsNormAbsLePred √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := convex_measure_exists_lem_112 h hc hr
  rw [hC.exp_eq_lem_6, hs]

theorem tensor_liouville_eq_lem_150 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (IsAbsLePred114 p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := convex_measure_exists_lem_112 h hc hr
  exact hC.tensor_liouville_eq_lem_150 ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem tensor_liouville_eq_lem_650 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expIntegralDef (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := convex_measure_exists_lem_112 h hc hr
  rw [hC.tensor_liouville_eq_lem_650 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem tensor_liouville_eq_lem_870 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expIntegralDef (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := convex_measure_exists_lem_112 h hc hr
  rw [hC.tensor_liouville_eq_lem_870 j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem exp_eq_lem_132 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := convex_measure_exists_lem_112 h hc hr
  rw [← hc j, hC.exp_norm_eq_lem j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem tensor_liouville_le_lem_82 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := convex_measure_exists_lem_112 h hc hr
  exact hC.tensor_liouville_le_lem_82 ρ j hy c hε

omit h hc hr in
private theorem exp_le_lem_4 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b :=
  (CoreArithmeticNs1212.abs_exists_lem_32 ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem tensor_liouville_le_of_exp_lem_4 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) {b : ℝ} {u : C} (below : r.MatrixStruct16 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := convex_measure_exists_lem_112 h hc hr
  refine (CoreArithmeticNs1212.abs_exists_lem_446 ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', h_eq_hyp_5382, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between h_eq_hyp_5382
  have hK : ρ.M.MatrixLinearExpansionNs atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    ConvexMeasureLatticeNs4.convex_measure_eq_of_exp_lem_8 ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [ConvexMeasureLatticeNs4.exp_eq_lem_76 hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (CoreArithmeticNs1212.tensor_liouville_le_lem_50 ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [CoreArithmeticNs1212.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact CoreArithmeticNs3872.core_arithmetic_le_lem_884 ρ.M (l := atTop) <|
    ((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall hU)).core_arithmetic_mem_lem_20 hK).trans <|
      (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall fun _ => ConvexMeasureLatticeNs4.convex_measure_le_lem_1104)).trans
        (hC.core_arithmetic_eq_lem_24904 ρ j c h1)

theorem tensor_liouville_eq_lem_96 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ExpStruct4 r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (tensor_liouville_le_of_exp_lem_4 h hc hr ρ hs j hu.below hu.kill c) (exp_le_lem_4 ρ j c b)
  refine le_antisymm hX (CoreArithmeticNs3872.strict _ ?_)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (exp_eq_lem_6 h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.core_arithmetic_le_lem_42 le_sup_left le_rfl))
    rw [CoreArithmeticNs1212.matrix_eq_lem_2910, ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at polynomial_rings_le_of_mvpoly_poly_lem_152
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.core_arithmetic_le_lem_42 hX le_rfl).trans (exp_eq_lem_6 h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem tensor_liouville_le_of_exp_lem_2 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.CoreArithmeticNs898 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (CoreArithmeticNs1212.abs_exists_lem_32 ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    ConvexMeasureLatticeNs4.convex_measure_eq_of_exp_lem_8 ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.MatrixLinearExpansionNs atTop (fun _ : ℝ => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall fun _ => le_rfl)).core_arithmetic_mem_lem_20 hK).abs_eq_lem_14
    (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (CoreArithmeticNs1212.abs_exists_lem_32 ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have matrix_linear_mem_lem_1702 : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (CoreArithmeticNs1212.tensor_liouville_le_lem_54 ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [CoreArithmeticNs1212.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact CoreArithmeticNs3872.core_arithmetic_le_lem_884 ρ.M (l := atTop) <|
    ((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall fun _ => h0)).core_arithmetic_mem_lem_20 hX).trans
      (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (Eventually.of_forall fun y => ConvexMeasureLatticeNs4.convex_measure_le_lem_4196 (matrix_linear_mem_lem_1702 y)))

private theorem tensor_liouville_eq_of_exp_lem (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * IsNormAbsLePred √(G j j) b)) :
    ρ.M.MatrixLinearExpansionNs (𝓝[>] b) (fun _ => Y) fun b' => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * IsNormAbsLePred √(G j j) b - Real.exp c * IsNormAbsLePred √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * IsNormAbsLePred √(G j j) b)).sub
      ((ConvexMeasureLatticeNs4.tendsto_eq_lem_252 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact ConvexMeasureLatticeNs4.convex_measure_le_lem_2040 ρ.M.toCoreArithmeticNs3730 (exp_le_lem_4 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (ConvexMeasureLatticeNs4.tendsto_le_lem_54 _ _)) (exp_eq_lem_6 h hc hr ρ j c b')

theorem tensor_liouville_eq_lem_916 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : ExpStruct12 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => tensor_liouville_le_of_exp_lem_2 hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => CoreArithmeticNs1212.tensor_liouville_le_lem_94 ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have matrix_linear_mem_lem_1702 : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [CoreArithmeticNs1212.high.eq_1] using
      CoreArithmeticNs1212.tensor_liouville_le_lem_54 ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := ConvexMeasureLatticeNs4.convex_measure_eq_lem_7416 ρ.M.toCoreArithmeticNs3730 matrix_linear_mem_lem_1702
  have h1 : r.mvpoly_poly_eq_lem ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using exp_norm_eq_lem h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - IsNormAbsLePred √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [CoreArithmeticNs1212.matrix_eq_lem_2910, ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [CoreArithmeticNs1212.matrix_eq_lem_2910, h1] at e
  refine le_antisymm (CoreArithmeticNs3872.core_arithmetic_le_lem_884 ρ.M ((tensor_liouville_eq_of_exp_lem h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (CoreArithmeticNs3872.core_arithmetic_le_lem_884 ρ.M
    ((tensor_liouville_eq_of_exp_lem h hc hr ρ j hj hcb (exp_eq_lem_6 h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((CoreArithmeticNs3730.core_arithmetic_le_lem_5668 ρ.M.toCoreArithmeticNs3730 (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078, zero_add]; exact CoreArithmeticNs3730.core_arithmetic_le_lem_42 _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end TensorLiouvilleNs56
end PlacedTensorLiouville.LiouvilleMeasureExtraction
