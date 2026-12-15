import Proofs.PolynomialRings.PolynomialRingsNs32MatrixLinearLin
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearNs2278
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittSubspaceNs46 p}

omit [Fintype ι] in
theorem matrix_linear_le_lem_682 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    x.eval (submoduleAbsDef_4 p dep N y) ≤ (submoduleAbsDef_22 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊔ x'.eval (submoduleAbsDef_4 p dep N y) ≤
      (submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleAbsDef_4 p dep N y) ⊓ x'.eval (submoduleAbsDef_4 p dep N y) ≤
      (submoduleAbsDef_22 p dep N y x ⊔ submoduleAbsDef_22 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem matrix_linear_le_lem_492 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    (submoduleAbsDef_22 p dep N y x).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype ≤
      matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x.eval (submoduleAbsDef_4 p dep N y)) := by
  have h := submodule_iff_lem_162.1 (matrix_linear_le_lem_682 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleAbsDef_22 p dep N y x).dualAnnihilator =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N ((submoduleAbsDef_22 p dep N y x).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) := by
    rw [poly_deriv_ne_zero_of_inf_place_finrank_lem, Submodule.comap_map_eq_of_injective (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).injective_subtype]
  rw [e, submodule_eq_lem_38]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem matrix_linear_eq_lem_7126 (v : V) (θ : ℝ) :
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t v Finset.univ θ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)).eval (submoduleAbsDef_4 p dep N y) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (y v) (wittSubspaceDef_564 Finset.univ) (θ * N)) :=
  rfl

end MatrixLinearNs2278

open MatrixLinearNs2278 in
theorem matrix_linear_mem_lem_778 : MatrixLinearNs2278 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N),
      F * Q ∈ matrix_linear_prop_lem_1924 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N (x'.eval (submoduleAbsDef_4 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype) hA
    exact matrix_linear_le_lem_492 x' hm
  have key := finrank_le_of_submodule_lem_42 (N := N) (b := x'.eval (submoduleAbsDef_4 p dep N y)) (θ := θ * N) hF hb
  rw [← matrix_linear_eq_lem_7126 (N := N) (y := y) v θ] at key
  rw [finrankDef_26]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
