import Proofs.MatrixLinear.WCoreArithmeticNs134
set_option autoImplicit false

namespace ProjectiveVarieties.W
open MvPolynomial SmoothHypersurfaces.EffectiveForm

theorem matrix_linear_le_lem_1992 : CoreArithmeticNs14 → IsComputableEqPred14 → CoreArithmeticNs134 → IsSubmoduleIffPred44 → CutOutInWeight → AbelianHeightsNs20 → IsIdealLePred := by
  rintro o - witt_subspace_eq_of_mvpoly_poly_lem_350 ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have core_arithmetic_lt_lem_528 : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b m).2.2 _ core_arithmetic_lt_lem_528, fun O val_iff_lem_160 ⟨g, matrix_linear_le_lem_2338⟩ => ⟨g, ?_⟩⟩
  have m' : IsModel n d a b (move g I) := (o.val_fld_2112 N n a b K I g).2 d m
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst matrix_eq_zero_lem_168
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' matrix_linear_le_lem_2338 q G val_iff_lem_160 e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ val_iff_lem_160 m' matrix_linear_le_lem_2338 q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, matrix_linear_le_lem_2338.integral, ge N n (c σ) a b K O _ val_iff_lem_160 (((witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).1 d a b m').2.2 _ core_arithmetic_lt_lem_528) matrix_linear_le_lem_2338 q G (fun j => (g1 j).2)
    (((witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end ProjectiveVarieties.W
