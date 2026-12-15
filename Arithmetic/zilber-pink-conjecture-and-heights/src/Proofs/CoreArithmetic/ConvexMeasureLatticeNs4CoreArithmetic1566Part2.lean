module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiExpIntegralPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmetic2538Part2
import Proofs.ConvexMeasure.ConvexMeasureNs340LenCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1106CutCoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureLatticeNs4

variable {C R J : Type}

def coreArithmeticDef_1566 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem core_arithmetic_eq_lem_7048 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    coreArithmeticDef_1566 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem core_arithmetic_eq_lem_16048 {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)).core_arithmetic_prop_lem_2 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.core_arithmetic_prop_lem_2 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).abs_exists_lem_32 _ _ c b).unique ?_
  convert ρ.abs_exists_lem_32 ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [CoreArithmeticNs1212.pull, core_arithmetic_eq_lem_7048, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coreArithmeticDef_2924 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure ComplexAnalyticNs64 (r : PolynomialRingsNs2058 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : PolynomialRingsNs2058 E E)
    (ξ : J → E) :
    Prop where
  val_fld_4574 : CoreArithmeticNs2054 r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (coreArithmeticDef_1566 pr ∘ b) (coreArithmeticDef_1566 pc ∘ a) m =
      r'.N (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ b) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ a) m

variable {r : PolynomialRingsNs2058 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : PolynomialRingsNs2058 E E} {ξ : J → E}

def CombinatoricsGraphNs772 (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  CoreArithmeticNs1212.CoreArithmeticNs262 (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)) (ρ'.pull (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace ComplexAnalyticNs64
variable (h : ComplexAnalyticNs64 r pc pr c₀ r₀ r' ξ)
include h

theorem exp_norm_eq_lem (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.mvpoly_poly_eq_lem ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.val_fld_4574.exp_norm_eq_lem (y • ξ j) (y' • ξ j') c d)

theorem tensor_liouville_eq_lem_650 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expIntegralDef ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, core_arithmetic_eq_lem_7048, coreArithmeticDef_2924, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.val_fld_4574.tensor_liouville_eq_lem_650 (y • ξ j) β β')

theorem tensor_liouville_eq_lem_870 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expIntegralDef ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, core_arithmetic_eq_lem_7048, coreArithmeticDef_2924, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.val_fld_4574.tensor_liouville_eq_lem_870 (y • ξ j) β β')

variable (j₀ : J) (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r')

theorem tensor_liouville_eq_of_matrix_lem_4 {j₀ : J} {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' A A') (hB : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [CoreArithmeticNs1212.pull] using (CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem core_arithmetic_prop_lem_2444 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.high (coreArithmeticDef_1566 pc ∘ a) ⊓ ρ.low (coreArithmeticDef_1566 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ a) ⊓ ρ'.low (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [CoreArithmeticNs1106.matrix_eq_lem_2284, CoreArithmeticNs1212.pull, core_arithmetic_eq_lem_7048, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [CoreArithmeticNs1106.matrix_eq_lem_2284, CoreArithmeticNs1212.pull, core_arithmetic_eq_lem_7048, coreArithmeticDef_2924]]
  exact CoreArithmeticNs464.core_arithmetic_prop_lem_478 _ _ _ a b

theorem core_arithmetic_le_lem_4858 : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low] using
    h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' Empty.elim Empty.elim

theorem core_arithmetic_prop_lem_2612 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low] at e
  exact e

theorem core_arithmetic_prop_lem_1704 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem core_arithmetic_prop_lem_2366 (j : J) (c b : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ'.poly_tot_deg_mem_of_mvpoly_lem (ξ j) b ⟨0, c⟩) := by
  have e := CoreArithmeticNs1212.tensor_liouville_eq_lem_736 (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr))
    (ρ'.pull (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [core_arithmetic_eq_lem_16048, core_arithmetic_eq_lem_16048, h.hr] at e
  have h_mem_hyp_3566 : convex_measure_eq_lem_4730 0 (ξ j) = coreArithmeticDef_2924 ξ j := funext fun y => zero_add _
  simpa [CombinatoricsGraphNs772, coreArithmeticDef_2924, CoreArithmeticNs1212.poly_tot_deg_mem_of_mvpoly_lem, h_mem_hyp_3566] using e

theorem core_arithmetic_prop_lem_2428 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.core_arithmetic_le_lem_4858 j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact CoreArithmeticNs1212.CoreArithmeticNs262.sup (hA b) ih

theorem exp_eq_lem_6 (j : J) (c b : ℝ) : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * IsNormAbsLePred ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  rw [h.tensor_liouville_eq_of_matrix_lem_4 (h.core_arithmetic_prop_lem_2366 j ρ ρ' j c b) (h.core_arithmetic_le_lem_4858 j ρ ρ'), h.val_fld_4574.exp_eq_lem_138,
    h.val_fld_4574.norm_eq_lem_84, ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem tensor_liouville_eq_lem_150 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (IsAbsLePred114 p q s a b) := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  exact (h.tensor_liouville_eq_of_matrix_lem_4 (CoreArithmeticNs1212.CoreArithmeticNs262.inf (h.core_arithmetic_prop_lem_2366 j ρ ρ' j 0 a) (h.core_arithmetic_prop_lem_2366 j ρ ρ' j' 0 b))
    (h.core_arithmetic_le_lem_4858 j ρ ρ')).trans (h.val_fld_4574.convex_measure_eq_of_norm_lem_12 ρ' _ _ hp hq hs a b)

theorem tensor_liouville_le_lem_82 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  obtain ⟨B, hB⟩ := h.val_fld_4574.core_arithmetic_le_lem_5610 ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.poly_tot_deg_mem_of_mvpoly_lem (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.poly_tot_deg_mem_of_mvpoly_lem (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← ConvexMeasureNs340.core_arithmetic_eq_lem_926 ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.convex_measure_le_lem_2076 le_sup_left _).trans ((h.tensor_liouville_eq_of_matrix_lem_4
    (h.core_arithmetic_prop_lem_2612 j ρ ρ' j hy.le c) (h.core_arithmetic_prop_lem_2428 j ρ ρ' (B.image (· / y))
    fun b => h.core_arithmetic_prop_lem_2366 j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (ConvexMeasureNs340.matrix_sum_le_lem_8 _ _ _).trans
    (by rwa [ρ'.M.convex_measure_eq_zero_lem_766 le_sup_right, add_zero])

theorem core_arithmetic_eq_lem_24904 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  refine .core_arithmetic_prop_of_tendsto_lem_26 (h.val_fld_4574.tendsto_eq_lem_500 ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.tensor_liouville_eq_of_matrix_lem_4 (h.core_arithmetic_prop_lem_1704 j ρ ρ' j hy c _) (h.core_arithmetic_prop_lem_2366 j ρ ρ' j c b)).le.trans
    ((ConvexMeasureNs340.matrix_sum_le_lem_8 _ _ _).trans
      (by rw [ρ'.M.convex_measure_eq_zero_lem_766 (ConvexMeasureNs340.convex_measure_le_lem_212 ρ' _ _ _), add_zero]))

end ComplexAnalyticNs64
end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureLatticeNs4
