import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.MatrixLinear.CombinatoricsGraphNs6MvpolyPolyMvpoly
import Proofs.MatrixLinear.MatrixLinearNs90PolynomialRingsNs64

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveForm
open MvPolynomial SmoothHypersurfaces.CombinatoricsGraphNs6

theorem computable_eq_lem_228 : IsComputableEqPred14 → IsMvpolyPolyIdealExistsPred150 → IsCoeffNormExistsPred := by
  intro matrix_linear_eq_lem_7804 ncard_eq_lem_16
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((matrix_linear_eq_lem_7804 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((matrix_linear_eq_lem_7804 _ _).2 a b).2.1
  have tensorPower : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((matrix_linear_eq_lem_7804 _ _).2 a b).2.2.1
  have fa : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => (f σ).factorial := fun a => ((matrix_linear_eq_lem_7804 _ _).2 a a).2.2.2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have o : Computable fun _ : ℕ => 1 := Computable.const 1
  obtain ⟨N, cN, hN⟩ : ∃ N : ℕ → ℕ, Computable N ∧ ∀ σ, N σ = σ * (σ * σ + 1) ^ σ + σ := ⟨_, ad (mu i (tensorPower (ad (mu i i) o) i)) i, fun _ => rfl⟩
  obtain ⟨M, matrixDef_390, hM⟩ : ∃ M : ℕ → ℕ, Computable M ∧ ∀ σ, M σ = (N σ + 1) ^ σ := ⟨_, tensorPower (ad cN o) i, fun _ => rfl⟩
  refine ⟨fun σ => N σ + (M σ + (M σ + 1) * (M σ).factorial * σ ^ M σ), ad cN (ad matrixDef_390 (mu (mu (ad matrixDef_390 o) (fa matrixDef_390)) (tensorPower i matrixDef_390))), fun σ n ln d ld d2 => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (ConvexMeasureNs88 n) ℤ), U = ∑ α : mvpolyPolyMatrixDef_40 n d, monomial α.1 (X α.1) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by
    rw [hU]
    exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (convex_measure_mem_lem_12.1 α.2)
  have e₀ : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), map (val F) U = ∑ α : mvpolyPolyMatrixDef_40 n d, monomial α.1 (F.coeff α.1) := fun A _ F => by
    rw [hU, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, val, eval₂Hom_X']
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map (val F) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, e₀]
    exact congrArg _ ((poly_tot_deg_mem_of_mvpoly_lem (e := d) hF).trans (if_pos rfl))
  have h_step_hyp_62784 : n * (n * (d - 1) + 1) ^ n ≤ σ * (σ * σ + 1) ^ σ := Nat.mul_le_mul ln ((Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.mul_le_mul ln ((Nat.sub_le d 1).trans ld))) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ln))
  have q := hN σ
  obtain ⟨s, φ, G, h1, h2, h3, h4⟩ := MatrixLinearNs90.mvpoly_poly_sum_exists_lem_2 (U := fun j => pderiv j U) (m := d - 1) (N := N σ) (fun j => hom.pderiv) (by omega)
  refine ⟨⟨s, N σ, φ, G, fun A _ F hF l i => ?_, fun L _ F h0 hF matrix_linear_le_lem_2338 => h3 L (val F) ((n * (d - 1) + 1) ^ n) (by omega) ?_⟩, Nat.le_add_right _ _, show d ≤ N σ by omega, h2,
    fun F H H1 hF l => ?_⟩
  · have := congrArg (map (val F)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    exact this.symm
  · simp only [e L F hF]
    exact ncard_eq_lem_16 n (d - 1) L _ (by omega) (fun j => hF.pderiv) fun i =>
      sum_mem_of_ideal_lem_10 h0 hF i fun k _ ψ a b => congrFun (matrix_linear_le_lem_2338 k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i
  have H0 : 0 ≤ H := zero_le_one.trans H1
  obtain ⟨a, b⟩ := h4 (val F) (d * H) (M σ) (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) H1)
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ln).trans_eq (hM σ).symm) (MatrixLinearNs90.deriv_sum_eq_of_coeff_lem hom _ H0 fun α => by
      rw [← coeff_map, e₀, Finset.sum_coe_sort _ fun α => monomial α (F.coeff α)]
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs
      exacts [hF α, by rwa [norm_zero]]) l
  exact ⟨MatrixLinearNs90.fin H1 ld (Nat.le_add_left _ _) (k := 1) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (a.trans_eq (one_mul _).symm),
    fun i j β => MatrixLinearNs90.fin H1 ld (Nat.le_add_left _ _) (le_add_of_nonneg_right zero_le_one) (b i j β)⟩
end SmoothHypersurfaces.EffectiveForm
