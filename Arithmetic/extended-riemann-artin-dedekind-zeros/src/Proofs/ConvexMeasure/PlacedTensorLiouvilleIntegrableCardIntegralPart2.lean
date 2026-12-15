module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMem52Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsEqPart2
import Proofs.MatrixLinear.ConvexMeasureNs1222MatrixMem52
import Proofs.ConvexMeasure.ConvexMeasureNs266ContIntegrableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs2146TendstoEqMeasurablePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N}

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f)
variable (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f) {x : ConvexMeasureNs406 N}
include hQ hf hp
theorem integrable_card_integral_le_lem_2 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (hs : s.CoreArithmeticModelNs Q) :
    Integrable (fun b => R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.tensorLiouvilleDef_6 ξ) ∧
      f (s.tensorLiouvilleDef_6 ξ) ≤ ξ * ∫ b, (R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (R.primePrimeDef_28 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_card_lt_lem hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have h_ne_zero_hyp_1376 : (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.card_integral_le_lem_2 hQ hf hp h_ne_zero_hyp_1376 hφ
  have up := R.card_integral_le_lem hQ hf hp h_ne_zero_hyp_1376
  simp only [R.integrable_card_le_lem hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.integrable_card_lt_lem_2 hQ hf hp hs hφ, lo, up⟩
end ConvexMeasureNs1674

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} {x : ConvexMeasureNs406 N}
include hQ h
variable (r : R.T.CoreArithmeticNs2216 ℚ)

private theorem convex_measure_eq_lem_1742 (hs : s.CoreArithmeticModelNs Q) (b : ℝ) : R.T.ConvexMeasureNs26 (R.primePrimeDef_28 s b) := by
  have hf := h.witt_subspace_eq_of_mvpoly_poly_lem_350
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) (c * φ) = c * R.T.coeffAbsSumDef (R.primePrimeDef_28 s b) φ :=
    fun c hc φ hφ => by
    have e := R.convex_measure_prop_of_matrix_lem hQ hf hp (fun o => o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 s.x)
      (fun o => (o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 s.x).tensorLiouvilleDef_6 c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, ConvexMeasureNs406.convex_measure_lt_lem_300 hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ core_arithmetic_eq_lem_15176
        rw [← h.scale ⟨v, fun i => (a i).elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 s.x |>.tensorLiouvilleDef_6 (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), core_arithmetic_eq_lem_15176⟩]
        simp only [WittSubspaceNs1120.tensorLiouvilleDef_6, ConvexMeasureNs406.core_arithmetic_eq_lem_11424, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.log_eq_lem_204 hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (Closed2.convex_measure_iff_lem_190 (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem card_integral_lt_lem (hs : s.CoreArithmeticModelNs Q) :
    J s = ∫ b, (R.T.artinGaloisDef_56 (R.primePrimeDef_28 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.integrable_card_integral_le_lem_2 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair s hs).2 1
  refine le_antisymm ?_ (ConvexMeasureNs266.convex_measure_le_lem_3022 (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => ConvexMeasureNs1222.convex_measure_le_lem_226 (R.convex_measure_eq_lem_1742 hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, Closed2.coeffAbsSumDef, Closed2.artinGaloisDef_56] using (hb ξ one_pos hξ).2.1

private theorem measurable_eq_lem_204 (hx : Q x) : ConvexMeasureRingNs (L := r.M.Sub Unit) fun b => r.ρ (R.convex_measure_eq_lem_4730 x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine ConvexMeasureNs2146.convex_measure_prop_of_integrable_lem_2 (fun a b hab => r.ρ.monotone (R.exp_lt_lem_10 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.convex_measure_eq_lem_5324 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.prop_fld_1532 _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end ConvexMeasureNs1674

theorem ConvexMeasureNs1674.core_arithmetic_exists_of_abs_lem (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    ∃ (M : ConvexMeasureNs826.{0} ℚ) (F : ConvexMeasureNs406 N → M.F), CoreArithmeticNs42 Q J M F := by
  classical
  have hf := h.witt_subspace_eq_of_mvpoly_poly_lem_350
  have hp := h.pair
  obtain ⟨r⟩ := Closed2.prime_zmod_eq_lem_2 R.T (R.coreArithmeticDef_1008 hQ h)
  let F : ConvexMeasureNs406 N → r.M.F := fun x => if hx : Q x then FilteredRingGrading.convexMeasureDef_16 _ (R.measurable_eq_lem_204 hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, FilteredRingGrading.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.convex_measure_le_lem_3222 hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.convex_measure_eq_lem_3778.ge.trans (r.ρ.monotone fun y hy => CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hy ()))
    · exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((r.prop_fld_1532 _ Closed2.convex_measure_eq_zero_lem_876.1.1 Closed2.convex_measure_eq_zero_lem_876.1.2.1).trans Closed2.convex_measure_eq_zero_lem_876.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.card_integral_lt_lem hQ h hs]
    simp only [convexMeasureDef_412, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.prop_fld_1532 _ (R.convex_measure_le_lem_1854 hQ hf hp hs b) (R.convex_measure_le_lem_1110 hQ hf hp hs b), ConvexMeasureNs1674.primePrimeDef_28,
      r.convex_measure_eq_of_matrix_lem_112 s.v fun i => (R.convex_measure_eq_lem_5324 hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, matrixDef_148, CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem IsModel.core_arithmetic_exists_of_abs_lem (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    ∃ (M : ConvexMeasureNs826.{0} ℚ) (F : ConvexMeasureNs406 N → M.F), CoreArithmeticNs42 Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F) ι = Set.univ := by
  obtain ⟨R⟩ := convex_measure_mem_lem_392 hQ h h.sum_eq_lem_44
  obtain ⟨M, F, hR⟩ := R.core_arithmetic_exists_of_abs_lem hQ h
  exact CoreArithmeticNs42.prod_eq_zero_of_coeff_lem hR hQ h

end PlacedTensorLiouville
