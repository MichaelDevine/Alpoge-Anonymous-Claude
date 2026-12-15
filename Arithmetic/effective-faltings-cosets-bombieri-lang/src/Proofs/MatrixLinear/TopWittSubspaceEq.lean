module

public import Proofs.MatrixLinear.TopConeAbsEq1118

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {Q : MatrixLinearNs2836 a}

def witt_subspace_eq_lem_40 (Q : MatrixLinearNs2836 a) (B : IsMultiplicativeSpectrumPoint p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (SchemesCurvesNs758 Q B)

variable {B B' C : IsMultiplicativeSpectrumPoint p} {ξ : M.F} {d : ArtinGaloisStruct14 p}
theorem matrix_linear_eq_zero_of_zmod_lem_12 (Q : MatrixLinearNs2836 a) (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : SchemesCurvesNs758 Q B (witt_subspace_eq_lem_40 Q B) :=
  Classical.epsilon_spec (submodule_card_exists_of_mvpoly_poly_lem Q B)

variable (hQ : Q.CoreArithmeticNs2236)
include hQ
theorem zmod_eq_zero_lem_76 : witt_subspace_eq_lem_40 Q ⊥ = 0 := (matrix_linear_eq_zero_of_zmod_lem_12 Q ⊥).convex_measure_mem_lem_14 hQ .bot
theorem matrix_linear_ne_zero_of_zmod_lem_18 [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : witt_subspace_eq_lem_40 Q (poly_eq_lem_2 d ⊔ B) = Q.F d ⊞₂ witt_subspace_eq_lem_40 Q B :=
  (matrix_linear_eq_zero_of_zmod_lem_12 Q _).convex_measure_mem_lem_14 hQ ((matrix_linear_eq_zero_of_zmod_lem_12 Q B).step hd)
theorem matrix_linear_eq_lem_8068 (hd : d ≠ 0) : witt_subspace_eq_lem_40 Q (poly_eq_lem_2 d) = Q.F d := by
  simpa [zmod_eq_zero_lem_76 hQ] using matrix_linear_ne_zero_of_zmod_lem_18 hQ (B := ⊥) (d := d) (by simpa using hd)
theorem matrix_linear_eq_of_zmod_lem_18 (g : MatrixLinearNs2728 p) (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] :
    a.convexMeasureDef_370 g (witt_subspace_eq_lem_40 Q B) = witt_subspace_eq_lem_40 Q (B.map g.1.toLinearMap) := ((matrix_linear_eq_zero_of_zmod_lem_12 Q B).map g).convex_measure_mem_lem_14 hQ (matrix_linear_eq_zero_of_zmod_lem_12 Q _)
theorem finrank_zmod_ne_zero_lem (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : norm_integral_eq_of_measurable_lem (witt_subspace_eq_lem_40 Q B) ^ 2 = cont_measurable_norm_eq_lem Q * finrank (ZMod p) B :=
  (matrix_linear_eq_zero_of_zmod_lem_12 Q B).finrank_abs_zmod_eq_lem hQ
theorem finrank_zmod_le_lem_6 [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ tensorLiouvilleDef_126 ξ (Q.F u)) :
    tensorLiouvilleDef_126 ξ (witt_subspace_eq_lem_40 Q C) - t * finrank (ZMod p) C ≤ tensorLiouvilleDef_126 ξ (witt_subspace_eq_lem_40 Q B) - t * finrank (ZMod p) B := by
  refine matrix_linear_prop_of_zmod_lem_4 (P := fun D => _ ≤ tensorLiouvilleDef_126 ξ (witt_subspace_eq_lem_40 Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [matrix_linear_ne_zero_of_zmod_lem_18 hQ hd', finrank_zmod_eq_lem_4 hd']
  linarith [convex_measure_le_lem_3684 ξ (Q.F d) (witt_subspace_eq_lem_40 Q D), ht d hd (zmod_exists_lem_38 hd')]
theorem finrank_zmod_eq_lem [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    tensorLiouvilleDef_126 (witt_subspace_eq_lem_40 Q C) (witt_subspace_eq_lem_40 Q B) = cont_measurable_norm_eq_lem Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (matrix_linear_eq_zero_of_zmod_lem_12 Q B).finrank_abs_zmod_ne_zero_lem_2 hQ
  have up := finrank_zmod_le_lem_6 hQ le lines
  rw [convex_measure_eq_zero_lem_266, finrank_zmod_ne_zero_lem hQ] at up
  rw [convex_measure_eq_lem_500]
  exact le_antisymm (by linarith) ((matrix_linear_eq_zero_of_zmod_lem_12 Q C).finrank_zmod_le_lem_2 fun u hu => lines u (le hu))
theorem finrank_zmod_le_lem_4 [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    cont_measurable_norm_eq_lem Q * finrank (ZMod p) C ≤ tensorLiouvilleDef_126 (witt_subspace_eq_lem_40 Q B) (witt_subspace_eq_lem_40 Q B') := by
  have up := finrank_zmod_le_lem_6 hQ le' (t := 0) fun u _ hu => convex_measure_eq_lem_500 (Q.F u) _ ▸ (matrix_linear_eq_zero_of_zmod_lem_12 Q B).matrix_linear_eq_zero_lem_1374 hu
  rw [convex_measure_eq_lem_500, finrank_zmod_eq_lem hQ le] at up
  linarith
theorem matrix_linear_prop_lem_1918 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 n n' (Q.F (e p i))) (s : Finset ℕ) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (witt_subspace_eq_lem_40 Q (artinGaloisDef_50 p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [matrix_linear_eq_lem_12368, zmod_eq_zero_lem_76 hQ]; exact h.convex_measure_iff_lem_44.2 (convex_measure_eq_zero_lem_1000 _ _)
  | insert i s hi ih =>
    rw [supp_iff_lem_44, matrix_linear_ne_zero_of_zmod_lem_18 hQ (mt matrix_linear_iff_lem_382.1 hi)]
    exact h.convex_measure_eq_lem_6714 (hk i) ih

omit hQ in
theorem abs_eq_lem_670 {G : ConvexMeasureNs34 a} (h : Q.ConvexMeasureNs1696 G) (i : ℕ) : G.IsMatrixLinearEqPred1266 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have IsSumEqZeroPred6 := (convex_measure_prop_lem_716 (a.hom (primeDef_232 p 1 i)) (a.matrixLinearDef_900 _ Unit)).2 h.2
  rw [← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, G.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), G.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0),
    Q.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 1)] at IsSumEqZeroPred6
  have form : IsAbsZmodEqPred2 (primeDef_232 p 1 i) (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p 0 := by rw [primeDef_232, zmod_eq_lem_754, fix]
  rw [IsAbsZmodEqPred2] at form
  rwa [form, primeDef_232, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_7648, fix, Equiv.swap_apply_left] at IsSumEqZeroPred6

end PlacedTensorLiouville.MatrixLinearNs370.Top
