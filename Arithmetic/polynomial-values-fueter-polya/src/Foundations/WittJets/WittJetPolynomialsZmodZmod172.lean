module
public import Foundations.WittJets.WittJetPolynomialsCoeffEqWitt
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1248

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
  simp only [Finsupp.weight_apply, Finsupp.sum, zmodZmodDef_172, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem witt_subspace_ne_zero_lem_174 (e : Fin n → ℕ) (i0 i : Fin n) : zmodZmodDef_172 p e i0 (i, 0) = -(e i : ℤ) := by
  simp [zmodZmodDef_172, wittSubspaceDef_1018, polynomial_rings_lt_lem_158]

theorem witt_subspace_eq_lem_2038 (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (core_arithmetic_eq_lem_15176 : v.2 ≠ 0) :
    zmodZmodDef_172 p e i0 v = (wittSubspaceDef_1018 p i0 v : ℤ) := by
  have : ∀ i : Fin n, polynomial_rings_lt_lem_158 i v = 0 := fun i => by
    simp only [polynomial_rings_lt_lem_158]; rw [if_neg]; rintro rfl; exact core_arithmetic_eq_lem_15176 rfl
  simp [zmodZmodDef_172, this]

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
  obtain ⟨y, hy0, h_step_hyp_59288, matrix_linear_mem_lem_1702⟩ := complex_analytic_exists_lem_44 hΦ he hE IsConvexMeasureExistsPred82 h_diff_hyp hS hS0 hη
  rw [combinatorics_graph_eq_of_supp_zmod_lem_2 hP.supp (z' := arithmeticAction (B' b) (artin_galois_eq_lem_7100 p e i0 y))
    (fun i => witt_eq_of_matrix_lem (B' b) (z := fun i => Z ^ e i * S i + η i) matrix_linear_mem_lem_1702 i)]
  set Q := ev k (arithmeticAction (B' b) (artin_galois_eq_lem_7100 p e i0 (X : V n → MvPolynomial (V n) k))) P with h_step_hyp_55996
  have h1 : ev k (arithmeticAction (B' b) (artin_galois_eq_lem_7100 p e i0 y)) P = aeval y Q := by
    rw [h_step_hyp_55996, witt_eq_lem_238]
    congr 2
    funext i
    rw [matrix_linear_eq_lem_50]
    congr 2
    funext i'
    rw [witt_eq_lem_38]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    supp_abs_le_of_witt_mvpoly_lem (fun i => mvpoly_poly_supp_le_lem_114 m e i0 i) (B' b) hP.supp
  refine FilteredRingGrading.mvpoly_poly_supp_le_lem_80 Φ hΦ.mono hk (zmodZmodDef_172 p e i0) y _ Q ?_ ?_
  · intro v core_arithmetic_eq_lem_15176
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) core_arithmetic_eq_lem_15176
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [witt_subspace_ne_zero_lem_174]; exact hy0 i
    · rw [witt_subspace_eq_lem_2038 e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact h_step_hyp_59288 i j hj hvm
  · intro a ha
    rw [sum_eq_lem_1326]
    have h_step_hyp_59630 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (polynomial_rings_lt_lem_158 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have h_step_hyp_56588 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (polynomial_rings_lt_lem_158 i) a : ℤ) := by
      exact_mod_cast hlo
    have h_sum_le_hyp_134 : (Finsupp.weight (wittSubspaceDef_1018 p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast h_step_hyp_59630
    rw [Nat.cast_sub hM]
    linarith

end WittSubspaceNs974

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittJetPolynomials
