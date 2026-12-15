module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMem52
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsEq
import Proofs.ConvexMeasure.ConvexMeasureNs1222MatrixMem52
import Proofs.ConvexMeasure.ConvexMeasureNs266ContIntegrableEq
import Proofs.ConvexMeasure.ConvexMeasureNs2146TendstoEqMeasurable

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
  refine ⟨R.integrable_card_lt_lem hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_card_lt_lem_2 hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.primePrimeDef_28 (s.tensorLiouvilleDef_6 ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.primePrimeDef_28 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.primePrimeDef_28 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.integrable_card_le_lem hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.coeffAbsSumDef S φ / φ) ▸ R.card_integral_le_lem_2 hQ hf hp hs' hφ,
    rescale (fun S => R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 S)) ▸ R.card_integral_le_lem hQ hf hp hs'⟩
end ConvexMeasureNs1674

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} {x : ConvexMeasureNs406 N}
include hQ h

private theorem convex_measure_eq_lem_1742 (hs : s.CoreArithmeticModelNs Q) (b : ℝ) : R.T.ConvexMeasureNs26 (R.primePrimeDef_28 s b) := by
  have ho := R.convex_measure_le_lem_1110 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hs b
  refine (Closed2.convex_measure_iff_lem_190 (R.convex_measure_le_lem_1854 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [Closed2.coeffAbsSumDef, Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_le_lem_3976, R.T.convex_measure_eq_zero_lem_766 ho, ENNReal.toReal_zero, zero_mul]
  have e := R.convex_measure_prop_of_matrix_lem hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.tensorLiouvilleDef_6 c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, ConvexMeasureNs406.convex_measure_lt_lem_300 hc⟩ c hc
    (fun v a ξ β hξ core_arithmetic_eq_lem_15176 => by
      rw [← h.scale ⟨v, fun i => (a i).1.tensorLiouvilleDef_6 (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), core_arithmetic_eq_lem_15176⟩]
      simp only [WittSubspaceNs1120.tensorLiouvilleDef_6, ConvexMeasureNs406.core_arithmetic_eq_lem_11424, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.log_eq_lem_204 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem card_integral_lt_lem (hs : s.CoreArithmeticModelNs Q) :
    J s = ∫ b, (R.T.artinGaloisDef_56 (R.primePrimeDef_28 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have polynomial_rings_prop_of_finrank_lem := fun ξ hξ => ((R.integrable_card_integral_le_lem_2 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [ConvexMeasureNs1222.convex_measure_le_lem_226 (R.convex_measure_eq_lem_1742 hQ h hs _), div_one] at polynomial_rings_prop_of_finrank_lem
  refine le_antisymm ?_ (ConvexMeasureNs266.convex_measure_le_lem_3022 fun ξ hξ => (polynomial_rings_prop_of_finrank_lem ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (polynomial_rings_prop_of_finrank_lem 1 one_pos).2

variable (r : R.T.CoreArithmeticNs2216 ℚ)

private theorem measurable_eq_lem_204 (hx : Q x) : ConvexMeasureRingNs (L := r.M.Sub Unit) fun b => r.ρ (R.convex_measure_eq_lem_4730 x b) := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine ConvexMeasureNs2146.convex_measure_prop_of_integrable_lem_2 (fun _ _ le => r.ρ.mono (R.exp_lt_lem_10 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) measurable_exp_eq_of_cont_lem_2.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.convex_measure_eq_lem_5324 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hx b
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, r.prop_fld_1532 _ pure.1 pure.2.1, rk, map_measureReal_apply measurable_exp_eq_of_cont_lem_2 measurableSet_Ici]
    rfl
  · rw [ConvexMeasureNs826.sum_mem_lem_2074, r.mass, map_measureReal_apply measurable_exp_eq_of_cont_lem_2 .univ, Set.preimage_univ, probReal_univ]

end ConvexMeasureNs1674

theorem ConvexMeasureNs1674.core_arithmetic_exists_of_abs_lem (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    ∃ (M : ConvexMeasureNs826.{0} ℚ) (F : ConvexMeasureNs406 N → M.F), CoreArithmeticNs42 Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.prime_zmod_eq_lem_2 (R.coreArithmeticDef_1008 hQ h)
  let F : ConvexMeasureNs406 N → r.M.F := fun x => if hx : Q x then FilteredRingGrading.convexMeasureDef_16 _ (R.measurable_eq_lem_204 hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.convex_measure_eq_lem_4730 x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, FilteredRingGrading.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.convex_measure_le_lem_3222 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    · rw [← CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.T.o, r.convex_measure_eq_lem_3778]
    · exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((r.prop_fld_1532 _ Closed2.convex_measure_eq_zero_lem_876.1.1 bot_le).trans Closed2.convex_measure_eq_zero_lem_876.2).le
  · have pure := fun i b => (R.convex_measure_eq_lem_5324 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair (hs.1 i) b).1
    rw [convex_measure_eq_lem_5310, diff_matrix_det_eq_lem, R.card_integral_lt_lem hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [IsMatrixCardMatrixLtPred, convex_measure_eq_of_matrix_lem_132, step (hs.1 _)]
    rw [← r.convex_measure_eq_of_matrix_lem_112 _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.prop_fld_1532 _ (R.convex_measure_le_lem_1854 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hs b) (R.convex_measure_le_lem_1110 hQ h.witt_subspace_eq_of_mvpoly_poly_lem_350 h.pair hs b)]
    rfl
theorem IsModel.core_arithmetic_exists_of_abs_lem (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    ∃ (M : ConvexMeasureNs826.{0} ℚ) (F : ConvexMeasureNs406 N → M.F), CoreArithmeticNs42 Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (convex_measure_le_lem_1932 Q F) ι = Set.univ :=
  let ⟨R⟩ := convex_measure_mem_lem_392 hQ h h.sum_eq_lem_44
  let ⟨_, _, r⟩ := R.core_arithmetic_exists_of_abs_lem hQ h
  r.prod_eq_zero_of_coeff_lem hQ h

end PlacedTensorLiouville
