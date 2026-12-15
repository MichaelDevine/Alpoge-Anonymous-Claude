module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.ArtinGalois.CoreArithmeticNs2054WittSubspaceMvpoly
public import Proofs.PolynomialRings.CoreArithmeticNs2054SumProdEq
public import Proofs.MatrixLinear.CoreArithmeticNs2054ArtinGalois3028

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784

namespace CoreArithmeticNs2054

theorem val_le_lem_56 (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = IsMvpolyPolySuppLePred18 P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.matrixDetDef_90 (u ∘ J)) ≤ O.valuation (P.matrixDetDef_90 (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_lem_94 P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.matrixDetDef_90 (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (polynomialRingsDef_274 P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (polynomialRingsDef_274 P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, polynomial_rings_eq_lem_1768]
  rw [hu, Pair.matrixDetDef_90] at h₁
  have h₂ : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end CoreArithmeticNs2054

theorem matrix_linear_eq_lem_12944 : IsPolynomialRingsEqPred1596 := by
  intro _ _ G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := CoreArithmeticNs2054.computable_dvd_lem_4 hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := CoreArithmeticNs2054.polynomial_rings_ne_zero_of_val_lem P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := CoreArithmeticNs2054.val_le_lem_56 P u ι hι O b
  obtain ⟨q, hq⟩ := polynomial_rings_exists_lem_780 P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, AlgOfSize (G (G (G g))) (P.x ∘ T) a →
      CoreArithmeticNs2054.sumDef_398 P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := CoreArithmeticNs2054.matrix_linear_eq_lem_9852 P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, CoreArithmeticNs2054.sum_prod_eq_lem_136]
  refine sum_mem fun a _ =>
    mul_mem (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact CoreArithmeticNs2054.matrix_linear_prop_of_ideal_prime_lem_4 hL.1 witt_subspace_eq_of_mvpoly_poly_lem_350 alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end Arithmetic2.PolynomialRingsNs858
