module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem Cone.core_arithmetic_eq_of_prime_zmod_lem_4 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, ConvexMeasureNs1910 n (a k)) {F : towerBound → κ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.ideal_mem_of_mvpoly_poly_lem S n a F := by
  have hU := (convex_measure_iff_lem_316 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hU.2 (x := fun k => primeZmodDef_20 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.convex_measure_eq_lem_180 S (ha k)).coreArithmeticDef_824 _ (hU.1 k), (Cone.convex_measure_eq_lem_180 S (ha k)).eqv.polynomial_rings_exists_lem (hU.1 k)⟩
  have h := h_step_hyp_13302.core_arithmetic_eq_lem_5520 e.toEmbedding (t := Finset.univ) (u := fun k => primeZmodDef_20 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, ConvexMeasureNs1910 n (a k))
    {E : κ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω k => E k ω) :
    w.ideal_mem_of_mvpoly_poly_lem P n (fun i => a (e i)) (fun i => E (e i)) = w.ideal_mem_of_mvpoly_poly_lem P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem CombinatoricsGraphNs232.cone_2
    simp only [dif_pos hP]
    rw [← convex_measure_eq_lem_4208, ← convex_measure_eq_lem_4208]
    congr 1
    exact Cone.core_arithmetic_eq_of_prime_zmod_lem_4 (w.sys P hP) e ha hE
  · unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem CombinatoricsGraphNs232.cone_2
    simp only [dif_neg hP]
    rw [ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (fun _ _ => rfl), ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (fun _ _ => rfl)]

theorem CombinatoricsGraphNs232.ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → towerBound → ℤ} {x : w.A.M.F}
    (ha : ∀ k, ConvexMeasureNs1910 sc.n (a k)) (h : w.ArtinGaloisNs2986 sc a V x) :
    w.ArtinGaloisNs2986 sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE h_sum_hyp_8
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω k => E (e.symm k) ω := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have h_step_hyp_30420 : ∀ k, card_abs_prod_le_lem (fun ω => E (e.symm k) ω ≠ matrixLinearDef_666 _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using h_sum_hyp_8 (e.symm k)
  have key := hQ (fun k => E (e.symm k)) h_exp_le_hyp_114 h_step_hyp_30420
  have core_arithmetic_eq_of_has_deriv_lem_2 := w.core_arithmetic_eq_of_prime_zmod_lem_4 P sc.n e ha (E := fun k => E (e.symm k)) h_exp_le_hyp_114
  simp only [Equiv.symm_apply_apply] at core_arithmetic_eq_of_has_deriv_lem_2
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem at core_arithmetic_eq_of_has_deriv_lem_2
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  exact key

end AnalyticZeroFree
