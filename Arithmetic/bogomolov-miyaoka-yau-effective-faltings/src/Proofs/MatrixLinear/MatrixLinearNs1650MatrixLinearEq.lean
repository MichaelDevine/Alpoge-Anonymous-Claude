module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellsSumIntegralEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} {A A' N N' : CoreArithmeticNs3798 p m}

namespace MatrixLinearNs722
variable (h : MatrixLinearNs722 m κ ζ)
include h

theorem matrix_linear_eq_lem_3368 (hA : MatrixLinearNs1468 A) (hA' : MatrixLinearNs1468 A') (c : IsCompl A A') : FilteredRingGrading.ConvexMeasureShiftNs (ζ A) (ζ A') := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, convex_measure_eq_lem_2852]

theorem polynomial_rings_prop_lem_2038 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine ((h.matrix_linear_eq_lem_3368 (.inl hA) (.inr hA') c).polynomial_rings_iff_lem_330 _).2 ?_
  obtain ⟨e₁, e₂⟩ := matrix_linear_eq_lem_9770 c e
  rcases hN with hN | hN
  · rw [h.prop_fld_856 N A hN hA, h.matrix_linear_eq_lem_1706 N A' hN hA', e₁, add_neg_cancel]
  · rw [convex_measure_eq_lem_500, h.matrix_linear_eq_lem_1706 A N hA hN, h.matrix_linear_eq_lem_12364 N A' hN hA', e₂, neg_add_cancel]

theorem matrix_linear_prop_lem_2440 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N) (e : N ≤ A ∨ N ≤ A') :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine h.polynomial_rings_prop_lem_2038 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem matrix_linear_prop_lem_216 (hA : A.FG) (hA' : MatrixLinearNs1254 A') (c : IsCompl A A') (hN : MatrixLinearNs1468 N) (e : A ≤ N ∨ A' ≤ N) :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ A) (ζ A') (ζ N) := by
  refine h.polynomial_rings_prop_lem_2038 hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem matrix_linear_eq_of_disjoint_lem_4 (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_7054 (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_11436 (hN : N.FG) : norm_integral_eq_of_measurable_lem (ζ N) ^ 2 = κ * logDef_34 N ⊥ := by
  rw [← convex_measure_eq_zero_lem_266, h.prop_fld_856 N N hN hN, inf_idem]

theorem matrix_linear_eq_lem_2234 (g : MatrixLinearNs806 p m) : FilteredRingGrading.ConvexMeasureNs1104 (fun l => ζ (.span _ {MatrixLinearNs370.matrix_linear_exists_lem g l})) fun l => ζ (hyp g l) where
  matrix_linear_eq_lem_3368 l := h.matrix_linear_eq_lem_3368 (.inl (Submodule.fg_span_singleton _)) (.inr (submodule_eq_lem_464 g l)) (matrix_linear_eq_lem_7954 g l)
  polynomial_rings_prop_lem_2038 l l' := by
    have k := fun {N} => h.matrix_linear_prop_lem_2440 (N := N) (Submodule.fg_span_singleton _) (submodule_eq_lem_464 g l) (matrix_linear_eq_lem_7954 g l)
    have k' := fun {N} => h.matrix_linear_prop_lem_216 (N := N) (Submodule.fg_span_singleton _) (submodule_eq_lem_464 g l) (matrix_linear_eq_lem_7954 g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (submodule_eq_lem_464 g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (submodule_eq_lem_464 g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end MatrixLinearNs722

namespace MatrixLinearNs2222
variable (h : MatrixLinearNs2222 m κ ζ)
include h

theorem matrix_linear_eq_lem_9248 (hN : MatrixLinearNs1468 N) : PolynomialRingsNs74 (ζ N) :=
  let ⟨g, hg⟩ := hN.supp_abs_exists_lem
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem coreArithmeticDef_56 (hN : MatrixLinearNs1468 N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).schemes_curves_eq_lem_2 {a} = 0 := (h.matrix_linear_eq_lem_9248 hN).coreArithmeticDef_56 h0 a
end MatrixLinearNs2222

end PlacedTensorLiouville.MatrixLinearNs1650
