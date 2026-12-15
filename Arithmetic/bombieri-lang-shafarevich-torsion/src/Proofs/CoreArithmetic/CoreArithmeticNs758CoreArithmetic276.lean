module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem core_arithmetic_prop_lem_276 {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (matrixLinearDef_4 K h)] (hle : A ≤ matrixLinearDef_4 K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (matrixLinearDef_4 K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ r : R, algebraMap A (matrixLinearDef_4 K h) (algebraMap R A r) = algebraMap R (matrixLinearDef_4 K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [mvpoly_poly_coeff_eq_lem_106]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [mvpoly_poly_coeff_eq_lem_106] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem core_arithmetic_eq_lem_10952 : IsMatrixLinearEqPred904 := by
  intro hloc h_eq_hyp_9320 R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : matrixLinearDef_4 K (F.den i) ≤ matrixLinearDef_4 K h := hmono _ hd
  let : Algebra (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (matrixLinearDef_4 K (F.den i)) L :=
    ((algebraMap (matrixLinearDef_4 K h) L).comp (algebraMap (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h))).toAlgebra
  have : IsScalarTower (matrixLinearDef_4 K (F.den i)) (matrixLinearDef_4 K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := core_arithmetic_prop_lem_276 hle
  exact (h_eq_hyp_9320 _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
