module
public import Foundations.WittJets.WittJetPolynomialsCoeffEqWittPart2
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1248Part2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace WittSubspaceNs974
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def zmodZmodDef_172 (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wittSubspaceDef_1018 p i0 v : ℤ) - ∑ i, (e i : ℤ) * (polynomial_rings_lt_lem_158 i v : ℤ)

theorem sum_eq_lem_1326 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (zmodZmodDef_172 p e i0) a =
      (Finsupp.weight (wittSubspaceDef_1018 p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (polynomial_rings_lt_lem_158 i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, zmodZmodDef_172, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem witt_subspace_ne_zero_lem_174 (e : Fin n → ℕ) (i0 i : Fin n) : zmodZmodDef_172 p e i0 (i, 0) = -(e i : ℤ) := by
  simp [zmodZmodDef_172, wittSubspaceDef_1018, polynomial_rings_lt_lem_158, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem witt_subspace_eq_lem_2038 (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (core_arithmetic_eq_lem_15176 : v.2 ≠ 0) :
    zmodZmodDef_172 p e i0 v = (wittSubspaceDef_1018 p i0 v : ℤ) := by
  have h : ∀ i : Fin n, polynomial_rings_lt_lem_158 i v = 0 := fun i => if_neg fun h => core_arithmetic_eq_lem_15176 (by rw [h])
  simp [zmodZmodDef_172, h]
theorem sum_eq_lem_20 {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : FilteredRingGrading K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : IsValidWittAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (IsConvexMeasureExistsPred82 : LinearRecurrenceNs54 Φ 0 m Z) (h_diff_hyp : Z.coeff 0 = τ) (hS : ∀ i, LinearRecurrenceNs54 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, LinearRecurrenceNs54 Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arithmeticAction (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, h_step_hyp_59288, polynomial_rings_le_lem_1006⟩ := complex_analytic_exists_lem_44 hΦ he hE IsConvexMeasureExistsPred82 h_diff_hyp hS hS0 hη
  have hsupp := supp_abs_le_of_witt_mvpoly_lem (fun i => mvpoly_poly_supp_le_lem_114 m e i0 i) (B' b) hP.supp
  rw [combinatorics_graph_eq_of_supp_zmod_lem_2 hP.supp (fun i => witt_eq_of_matrix_lem (B' b) polynomial_rings_le_lem_1006 i)]
  have hy : aeval y (ev k (arithmeticAction (B' b) (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (arithmeticAction (B' b) (artin_galois_eq_lem_7100 p e i0 y)) P := by
    rw [witt_eq_lem_238]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [matrix_linear_eq_lem_50]
    refine congrArg (fun z => arithmeticAction (B' b) z i) (funext fun i' => ?_)
    rw [witt_eq_lem_38]
    simp
  rw [← hy]
  refine FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Φ hΦ.mono hk (zmodZmodDef_172 p e i0) y _ _ ?_ ?_
  · intro v core_arithmetic_eq_lem_15176
    have matrix_linear_eq_lem_4296 : v.2 ≤ m := (mem_supported.1 hsupp) core_arithmetic_eq_lem_15176
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [witt_subspace_ne_zero_lem_174]; exact hy0 i
    · rw [witt_subspace_eq_lem_2038 e i0 (i, j) hj.ne']; exact h_step_hyp_59288 i j hj matrix_linear_eq_lem_4296
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (wittSubspaceDef_1018 p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (polynomial_rings_lt_lem_158 i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [sum_eq_lem_1326]
    push_cast [Nat.cast_sub hM]
    linarith
end WittSubspaceNs974

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittJetPolynomials
