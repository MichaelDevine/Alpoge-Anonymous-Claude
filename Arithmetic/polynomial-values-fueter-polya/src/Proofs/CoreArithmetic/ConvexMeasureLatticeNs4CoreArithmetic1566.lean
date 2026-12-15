module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiExpIntegral
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmetic2538
import Proofs.ConvexMeasure.ConvexMeasureNs340LenCoreArithmeticEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureLatticeNs4

variable {C R J : Type}

def coreArithmeticDef_1566 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem core_arithmetic_eq_lem_7048 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : coreArithmeticDef_1566 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem matrix_eq_lem_2284 [Preorder C] [Preorder R] {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [CoreArithmeticNs1212.low]

theorem core_arithmetic_eq_lem_16048 {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)).core_arithmetic_prop_lem_2 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.core_arithmetic_prop_lem_2 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have core_arithmetic_eq_lem_17024 : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have cont_mem_lem_26 := ρ.abs_exists_lem_32 ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [core_arithmetic_eq_lem_17024] at cont_mem_lem_26
  exact (CoreArithmeticNs1212.abs_exists_lem_32 _ _ _ _ _).unique cont_mem_lem_26

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coreArithmeticDef_2924 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure ComplexAnalyticNs64 (r : PolynomialRingsNs2058 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : PolynomialRingsNs2058 E E) (ξ : J → E) :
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
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.val_fld_4574.exp_norm_eq_lem _ _ c d)

theorem tensor_liouville_eq_lem_650 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expIntegralDef ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (coreArithmeticDef_1566 _), core_arithmetic_eq_lem_7048, coreArithmeticDef_2924, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.val_fld_4574.tensor_liouville_eq_lem_650 _ β β')

theorem tensor_liouville_eq_lem_870 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.IsCardExistsPred (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expIntegralDef ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (coreArithmeticDef_1566 _), core_arithmetic_eq_lem_7048, coreArithmeticDef_2924, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.val_fld_4574.tensor_liouville_eq_lem_870 _ β β')

variable (j₀ : J) (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r')

theorem tensor_liouville_eq_of_matrix_lem_4 {j₀ : J} {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' A A') (hB : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem core_arithmetic_prop_lem_2444 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.high (coreArithmeticDef_1566 pc ∘ a) ⊓ ρ.low (coreArithmeticDef_1566 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ a) ⊓ ρ'.low (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := CoreArithmeticNs464.core_arithmetic_prop_lem_478 (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)) (ρ'.pull (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [matrix_eq_lem_2284, matrix_eq_lem_2284] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem core_arithmetic_le_lem_4858 : CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [CoreArithmeticNs1212.high] using h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem core_arithmetic_prop_lem_2612 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low, core_arithmetic_eq_lem_7048, coreArithmeticDef_2924] using
    h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem core_arithmetic_prop_lem_1704 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low, core_arithmetic_eq_lem_7048, coreArithmeticDef_2924, h.hc] using
    h.core_arithmetic_prop_lem_2444 j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem core_arithmetic_prop_lem_2366 (j : J) (c b : ℝ) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ'.poly_tot_deg_mem_of_mvpoly_lem (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (coreArithmeticDef_1566 pc) (coreArithmeticDef_1566 pr)).tensor_liouville_eq_lem_736 (ρ'.pull (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)) (coreArithmeticDef_1566 (coreArithmeticDef_2924 ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : coreArithmeticDef_2924 ξ j = convex_measure_eq_lem_4730 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [core_arithmetic_eq_lem_16048, core_arithmetic_eq_lem_16048, h.hr, e, coreArithmeticDef_2924, zero_smul] at cut

theorem core_arithmetic_prop_lem_2428 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    CombinatoricsGraphNs772 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.core_arithmetic_le_lem_4858 j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact CoreArithmeticNs1212.CoreArithmeticNs262.sup (hA b) ih

theorem exp_eq_lem_6 (j : J) (c b : ℝ) : ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * IsNormAbsLePred ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  rw [h.tensor_liouville_eq_of_matrix_lem_4 (h.core_arithmetic_prop_lem_2366 j ρ ρ' j c b) (h.core_arithmetic_le_lem_4858 j ρ ρ'), h.val_fld_4574.exp_eq_lem_138, h.val_fld_4574.norm_eq_lem_84,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem tensor_liouville_eq_lem_150 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (IsAbsLePred114 p q s a b) := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  exact (h.tensor_liouville_eq_of_matrix_lem_4 (CoreArithmeticNs1212.CoreArithmeticNs262.inf (h.core_arithmetic_prop_lem_2366 j ρ ρ' j 0 a) (h.core_arithmetic_prop_lem_2366 j ρ ρ' j' 0 b)) (h.core_arithmetic_le_lem_4858 j ρ ρ')).trans
    (h.val_fld_4574.convex_measure_eq_of_norm_lem_12 ρ' _ _ hp hq hs a b)

theorem tensor_liouville_le_lem_82 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  obtain ⟨B, hB⟩ := h.val_fld_4574.core_arithmetic_le_lem_5610 ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.convex_measure_le_lem_2076 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.tensor_liouville_eq_of_matrix_lem_4 (h.core_arithmetic_prop_lem_2612 j ρ ρ' j hy.le c) (h.core_arithmetic_prop_lem_2428 j ρ ρ' _ fun b => h.core_arithmetic_prop_lem_2366 j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (ConvexMeasureNs340.matrix_sum_le_lem_8 _ _ _).trans ?_
  rw [ρ'.M.convex_measure_eq_zero_lem_766 le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← ConvexMeasureNs340.core_arithmetic_eq_lem_926 ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem core_arithmetic_eq_lem_24904 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.core_arithmetic_eq_lem_7472
  have sum_ne_zero_of_abs_lem := CoreArithmeticNs3730.MatrixLinearExpansionNs.matrix_card_le_lem_2 (h.val_fld_4574.tendsto_eq_lem_500 ρ' (ξ j) c hb)
    (.core_arithmetic_le_lem_78 (.of_forall fun _ => ConvexMeasureNs340.convex_measure_le_lem_212 ρ' (ξ j) b ⟨0, c⟩))
  refine sum_ne_zero_of_abs_lem.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.tensor_liouville_eq_of_matrix_lem_4 (h.core_arithmetic_prop_lem_1704 j ρ ρ' j hy c _) (h.core_arithmetic_prop_lem_2366 j ρ ρ' j c b)).symm

end ComplexAnalyticNs64
end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureLatticeNs4
