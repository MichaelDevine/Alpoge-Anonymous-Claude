import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrime
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple

namespace WittSubspaceNs736
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem witt_prop_of_mvpoly_lem_6 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) γ m (u i))
    {P : MvPolynomial σ (WittSubspaceNs46 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hc : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _
  refine (hc.mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono (WittSubspaceNs372.mono_mem_lem_16 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem witt_subspace_mem_of_mvpoly_poly_lem_94 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l) := fun l => by
    have h := witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (mvpolyPolyDef_534 p (m + 1) ρ c) := fun c => by
    have h := witt_prop_of_mvpoly_lem_6 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : MatrixLinearNs370.AlgClosureLoc6 p)) ∈ IsSubmoduleAbsLePred p (fun _ : κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (deg_ne_lem p 1 B) := by
    refine supp_iff_lem_50.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz hA

end WittSubspaceNs736

theorem mvpoly_poly_tot_deg_le_lem_58 : WittSubspaceNs736 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact matrix_linear_prop_lem_1040 (matrix_linear_mem_of_mvpoly_poly_lem_50 hn _ h1)
  · intro B
    exact matrix_linear_prop_lem_1040 (WittSubspaceNs736.witt_subspace_mem_of_mvpoly_poly_lem_94 ρ hρ hn B)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
