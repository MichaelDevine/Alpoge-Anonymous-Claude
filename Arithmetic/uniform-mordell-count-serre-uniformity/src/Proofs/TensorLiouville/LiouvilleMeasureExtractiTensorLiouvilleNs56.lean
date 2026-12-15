module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiExpIntegral
import Proofs.CoreArithmetic.ConvexMeasureLatticeNs4CoreArithmetic1566
import Proofs.ConvexMeasure.ConvexMeasureLatticeNs4LatticeConvexMeasureLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def TensorLiouvilleNs56 (r : PolynomialRingsNs2058 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : PolynomialRingsNs2058 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    CoreArithmeticNs2054 r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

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
    ConvexMeasureLatticeNs4.ComplexAnalyticNs64 r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', val_fld_4574, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨val_fld_4574, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem exp_norm_eq_lem (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -, sq, -⟩ := convex_measure_exists_lem_112 h hc hr
  rw [← hr j, artin_galois_eq_lem_7100.exp_norm_eq_lem j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem exp_eq_lem_6 (j : J) (c b : ℝ) : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * IsNormAbsLePred √(G j j) b) := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -, -, norm⟩ := convex_measure_exists_lem_112 h hc hr
  rw [artin_galois_eq_lem_7100.exp_eq_lem_6, norm]

theorem tensor_liouville_eq_lem_150 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (IsAbsLePred114 p q s a b) := by
  obtain ⟨_, ξ, r', artin_galois_eq_lem_7100, gram, sq, -⟩ := convex_measure_exists_lem_112 h hc hr
  exact artin_galois_eq_lem_7100.tensor_liouville_eq_lem_150 ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem tensor_liouville_eq_lem_650 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expIntegralDef (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -, -, norm⟩ := convex_measure_exists_lem_112 h hc hr
  rw [artin_galois_eq_lem_7100.tensor_liouville_eq_lem_650 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem tensor_liouville_eq_lem_870 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expIntegralDef (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -, -, norm⟩ := convex_measure_exists_lem_112 h hc hr
  rw [artin_galois_eq_lem_7100.tensor_liouville_eq_lem_870 j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem exp_eq_lem_132 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -, sq, -⟩ := convex_measure_exists_lem_112 h hc hr
  rw [← hc j, artin_galois_eq_lem_7100.exp_norm_eq_lem j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem tensor_liouville_le_lem_82 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -⟩ := convex_measure_exists_lem_112 h hc hr
  exact artin_galois_eq_lem_7100.tensor_liouville_le_lem_82 ρ j hy c hε

omit h hc hr in
private theorem exp_le_lem_4 (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.abs_exists_lem_32 _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem tensor_liouville_le_of_exp_lem_4 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) {b : ℝ} {u : C} (below : r.MatrixStruct16 u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', artin_galois_eq_lem_7100, -⟩ := convex_measure_exists_lem_112 h hc hr
  refine (ρ.abs_exists_lem_446 hs _ _ _ _).2 ?_
  rintro _ ⟨b'', h_eq_hyp_5382, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between h_eq_hyp_5382
  have wittPrimeDef_2 : ρ.M.MatrixLinearExpansionNs atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine ConvexMeasureLatticeNs4.convex_measure_eq_of_exp_lem_8 ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [CoreArithmeticNs1212.low, univ_fin2] using ρ.tensor_liouville_le_lem_50 below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.core_arithmetic_le_lem_884 (((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall plain)).core_arithmetic_mem_lem_20 wittPrimeDef_2).trans
    ((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall fun _ => ConvexMeasureLatticeNs4.convex_measure_le_lem_1104)).trans (artin_galois_eq_lem_7100.core_arithmetic_eq_lem_24904 ρ j c hb)))

theorem tensor_liouville_eq_lem_96 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ExpStruct4 r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (tensor_liouville_le_of_exp_lem_4 h hc hr ρ hs j hu.below hu.kill c) (exp_le_lem_4 ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.mvpoly_poly_eq_lem ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.matrix_linear_eq_lem_12718, ρ.matrix_eq_lem_2910, ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, sub_zero, hr]
  have IsCombinatoricsGraphLtPred14 := ConvexMeasureLatticeNs4.convex_measure_le_lem_2040 ρ.M.toCoreArithmeticNs3730 le_sup_right le (exp_eq_lem_6 h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (ConvexMeasureLatticeNs4.exp_le_lem_492 r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at IsCombinatoricsGraphLtPred14
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 IsCombinatoricsGraphLtPred14))

omit h hr in
private theorem tensor_liouville_le_of_exp_lem_2 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.CoreArithmeticNs898 τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have convexMeasureDef_638 : ∀ y ≥ (0 : ℝ), ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.abs_exists_lem_32 _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using convexMeasureDef_638 0 le_rfl
  have wittPrimeDef_2 : ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine ConvexMeasureLatticeNs4.convex_measure_eq_of_exp_lem_8 ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [CoreArithmeticNs1212.high, univ_fin2] using ρ.tensor_liouville_le_lem_54 below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have sum_ne_zero_of_abs_lem : ρ.M.MatrixLinearExpansionNs atTop (fun _ => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 ((eventually_ge_atTop 0).mono convexMeasureDef_638)).trans
      (((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall fun _ => le_rfl)).core_arithmetic_mem_lem_20 wittPrimeDef_2).abs_eq_lem_14 (.core_arithmetic_le_lem_78 (.of_forall fun _ => le_rfl)))
  exact ρ.M.core_arithmetic_le_lem_884 (((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall fun _ => plain)).core_arithmetic_mem_lem_20 sum_ne_zero_of_abs_lem).trans
    (.core_arithmetic_le_lem_78 (.of_forall fun y => ConvexMeasureLatticeNs4.convex_measure_le_lem_4196 (trace y))))

private theorem tensor_liouville_eq_of_exp_lem (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * IsNormAbsLePred √(G j j) b)) :
    ρ.M.MatrixLinearExpansionNs (𝓝[>] b) (fun _ => Y) fun b' => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((ConvexMeasureLatticeNs4.tendsto_eq_lem_252 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * IsNormAbsLePred √(G j j) b)
  refine .core_arithmetic_prop_of_tendsto_lem_26 (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact ConvexMeasureLatticeNs4.convex_measure_le_lem_2040 ρ.M.toCoreArithmeticNs3730 (exp_le_lem_4 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (ConvexMeasureLatticeNs4.tendsto_le_lem_54 _ _)) (exp_eq_lem_6 h hc hr ρ j c b')

theorem tensor_liouville_eq_lem_916 (hs : r.HasHasseSchmidtDerivationKernel) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : ExpStruct12 r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => tensor_liouville_le_of_exp_lem_2 hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.tensor_liouville_le_lem_94 ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * IsNormAbsLePred √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [CoreArithmeticNs1212.high] using ρ.tensor_liouville_le_lem_54 hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.mvpoly_poly_eq_lem ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using exp_norm_eq_lem h hc hr j le_rfl c 0
    have split := ConvexMeasureLatticeNs4.convex_measure_eq_lem_7416 ρ.M.toCoreArithmeticNs3730 trace
    rw [ρ.matrix_eq_lem_2910, ρ.matrix_eq_lem_2910, plain, ConvexMeasureLatticeNs4.exp_eq_lem_76 hs, sub_zero, ← hc j] at split
    rw [ρ.M.matrix_linear_eq_lem_12718, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (ConvexMeasureLatticeNs4.exp_le_lem_492 r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.core_arithmetic_le_lem_884 ((tensor_liouville_eq_of_exp_lem h hc hr ρ j hj above len).trans (.core_arithmetic_le_lem_78 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.core_arithmetic_le_lem_884 ((tensor_liouville_eq_of_exp_lem h hc hr ρ j hj mono (exp_eq_lem_6 h hc hr ρ j c b).le).trans
      (.core_arithmetic_le_lem_78 (eventually_mem_nhdsWithin.mono above))))

end TensorLiouvilleNs56
end PlacedTensorLiouville.LiouvilleMeasureExtraction
