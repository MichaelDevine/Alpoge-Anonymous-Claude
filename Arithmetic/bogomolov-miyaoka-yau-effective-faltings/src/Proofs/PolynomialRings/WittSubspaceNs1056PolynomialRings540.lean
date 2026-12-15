module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202
public import Proofs.WittSubspace.CoreArithmeticNs1322InverseSumMem314

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs1116

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def polynomialRingsDef_540 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (IsSubmoduleAbsLePred p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := abs_mem_lem_232 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := witt_subspace_mem_lem_190 (p := p) ha hb
    show a * b ∈ IsSubmoduleAbsLePred p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def polynomialRingsDef_1208 (u : ConvexMeasureNs106 dep) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end PolynomialRingsNs1116

theorem polynomial_rings_eq_lem_120 : PolynomialRingsNs1116 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.wittTeichmullerCoeffDef_6 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_teichmuller_coeff_eq_lem_34]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittJetPolynomials.LinearRecurrenceNs54 (PolynomialRingsNs1116.polynomialRingsDef_540 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_witt_lem_76 (m + 1) hI j hj
    change _ ∈ IsSubmoduleAbsLePred p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_witt_lem_76 (Φ := PolynomialRingsNs1116.polynomialRingsDef_1208 K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
