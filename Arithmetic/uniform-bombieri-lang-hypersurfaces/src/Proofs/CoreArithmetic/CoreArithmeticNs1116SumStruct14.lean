module
public import Proofs.CoreArithmetic.CoreArithmeticNs1116CoreArithmeticEq

@[expose] public section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1116
open SchemesCurvesPointsNs Arithmetic2.V.SchemeSetting

theorem SumStruct14 (hL : WittSubspaceNs188) (hB : PolynomialRingsStruct262) {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesPointsNs k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : MvpolyPolyIdealStruct80 U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, PolynomialRingsNs314 y (g a)) (hc : ∀ a, ∀ y ∈ U.1, PolynomialRingsNs314 y (c a))
    (matrix_linear_mem_lem_2216 : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.value_2 (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, PolynomialRingsNs314 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP supp_coeff_le_of_mvpoly_poly_lem_80
  have hcg : ∀ a, PolynomialRingsNs314 P.pt (c a * g a) := fun a => (localRing P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.value_2 (c a) * P.value_2 (g a) = 1 := by
    have h1 : P.value_2 (∑ a, c a * g a) = 1 := by
      rw [matrix_linear_mem_lem_2216, ← map_one (algebraMap k V.K), P.polynomial_rings_eq_zero_lem_12, map_one]
    rw [sum_eq_lem_2572 P _ hcg] at h1
    simpa only [P.core_arithmetic_ne_zero_lem_250 (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := core_arithmetic_exists_of_sum_lem_4 hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.value_2 (c a)) (P.value_2 (g a))
  have hg0 : 0 ≤ w.norm (P.value_2 (g a)) := ((hL F).1 w (P.value_2 (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.value_2 (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) supp_coeff_le_of_mvpoly_poly_lem_80).2).trans (prod_le_lem_92 hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.value_2 (c a)) * w.norm (P.value_2 (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.value_2 (g a))) := by
      gcongr

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1116
