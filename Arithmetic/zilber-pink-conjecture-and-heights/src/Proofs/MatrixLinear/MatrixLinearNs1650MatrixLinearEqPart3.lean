module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearLe
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellsSumIntegralEqPart2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F}
  {A A' N N' : CoreArithmeticNs3798 p m}

namespace MatrixLinearNs722
variable (h : MatrixLinearNs722 m κ ζ)
include h

theorem matrix_linear_eq_lem_3368 (hA : MatrixLinearNs1468 A) (hA' : MatrixLinearNs1468 A') (c : IsCompl A A') : FilteredRingGrading.ConvexMeasureShiftNs (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, convex_measure_eq_lem_2852])

theorem polynomial_rings_prop_lem_2038 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine ((h.matrix_linear_eq_lem_3368 (.inl hA) (.inr hA') c).polynomial_rings_iff_lem_330 _).2 ?_
  obtain ⟨h_step_hyp_4184, h_step_hyp_21128⟩ := matrix_linear_eq_lem_9770 c e
  rcases hN with fg | cof
  · rw [h.prop_fld_856 N A fg hA, h.matrix_linear_eq_lem_1706 N A' fg hA', h_step_hyp_4184, add_neg_cancel]
  · rw [convex_measure_eq_lem_500, h.matrix_linear_eq_lem_1706 A N hA cof, h.matrix_linear_eq_lem_12364 N A' cof hA', h_step_hyp_21128, neg_add_cancel]

theorem matrix_linear_prop_lem_2440 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N)
    (e : N ≤ A ∨ N ≤ A') : FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine h.polynomial_rings_prop_lem_2038 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem matrix_linear_prop_lem_216 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N)
    (e : A ≤ N ∨ A' ≤ N) : FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine h.polynomial_rings_prop_lem_2038 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem matrix_linear_eq_of_disjoint_lem_4 (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_7054 (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, convex_measure_eq_lem_2438]

theorem matrix_linear_eq_lem_11436 (hN : N.FG) : norm_integral_eq_of_measurable_lem (ζ N) ^ 2 = κ * logDef_34 N ⊥ := by
  rw [← convex_measure_eq_zero_lem_266, h.prop_fld_856 N N hN hN, inf_idem]

theorem matrix_linear_eq_lem_2234 (g : MatrixLinearNs806 p m) :
    FilteredRingGrading.ConvexMeasureNs1104 (fun l => ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (MatrixLinearNs370.matrix_linear_exists_lem g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {MatrixLinearNs370.matrix_linear_exists_lem g j} : CoreArithmeticNs3798 p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.matrix_linear_eq_lem_3368 (.inl (fg l)) (.inr (submodule_eq_lem_464 g l)) (matrix_linear_eq_lem_7954 g l), fun i j => ⟨
    h.matrix_linear_prop_lem_2440 (fg i) (submodule_eq_lem_464 g i) (matrix_linear_eq_lem_7954 g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.matrix_linear_prop_lem_216 (fg i) (submodule_eq_lem_464 g i) (matrix_linear_eq_lem_7954 g i) (.inr (submodule_eq_lem_464 g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end MatrixLinearNs722

namespace MatrixLinearNs2222
variable (h : MatrixLinearNs2222 m κ ζ)
include h

theorem matrix_linear_eq_lem_9248 (hN : MatrixLinearNs1468 N) : PolynomialRingsNs74 (ζ N) := by
  obtain ⟨g, split⟩ := hN.supp_abs_exists_lem
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem coreArithmeticDef_56 (hN : MatrixLinearNs1468 N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).schemes_curves_eq_lem_2 {a} = 0 :=
  (h.matrix_linear_eq_lem_9248 hN).coreArithmeticDef_56 h0 a

end MatrixLinearNs2222

end PlacedTensorLiouville.MatrixLinearNs1650
