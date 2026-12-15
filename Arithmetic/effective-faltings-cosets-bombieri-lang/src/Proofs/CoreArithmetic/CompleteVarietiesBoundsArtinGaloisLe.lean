module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.SchemesCurves.SchemesCurvesNs950SchemesCurves952
public import Proofs.CoreArithmetic.SchemesCurvesNs950CombinatoricsGraphLe
public import Proofs.PolynomialRings.SchemesCurvesNs950MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties.SchemesCurvesNs950 SchemesCurvesPointsNs

section Bounds
variable {G : ℕ → ℕ}

private theorem artin_galois_le_lem_1256 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem abs_le_lem_1254 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := artin_galois_le_lem_1256 hG (G^[i] b)
    omega

private theorem witt_subspace_le_lem_294 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (abs_le_lem_1254 hG m b')))

end Bounds

private theorem artin_galois_prop_lem_278 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : AlgOfSize g y x) (h : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem core_arithmetic_eq_lem_7264 : SchemesCurvesNs950 := by
  intro hDF h_le_hyp_3118 hFE G G' matrix_eq_zero_lem_168 hL g k _ _ V q s 𝒜 deriv_sum_eq_of_coeff_lem K D φ κ h i hsize diff_deriv_eq_lem_12 hU hK hκ hD hh O hO
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨I, d, u, hd, ⟨c, h_mem_hyp_2236, hc⟩, hu, core_arithmetic_eq_lem_15176⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • finrankSubmoduleMatrixDef 𝒜.τ) κ h O hU (𝒜.mvpolyPolyDef_1202 i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have sumDef_264 : κ⁻¹ * φ = c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y :=
    schemes_curves_prop_lem_952 hFE (h_le_hyp_3118 k V) deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hc
  have h_le_hyp_5262 : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_hyp_17692 : c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y ≠ 0 := sumDef_264 ▸ mul_ne_zero (inv_ne_zero h_le_hyp_5262) h_ne_zero_hyp_34
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_step_hyp_17692
  have h_lt_hyp_1466 : matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y ≠ 0 := right_ne_zero_of_mul h_step_hyp_17692
  have h_step_hyp_60808 : κ / φ * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y = c⁻¹ := by
    have hφ : φ = κ * (c * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y) := by
      rw [← sumDef_264, ← mul_assoc, mul_inv_cancel₀ h_le_hyp_5262, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_mem_hyp_2236
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have h_lt_hyp_170 : matrix_linear_eq_lem_128 d' u = matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    matrix_det_eq_lem_306 diff_deriv_eq_lem_12 d' u
  have hjm : matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    matrix_det_eq_lem_172 diff_deriv_eq_lem_12 d' hd'
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 d' u = matrix_linear_eq_lem_128 d u := rfl
  rw [h_step_hyp_5298] at h_lt_hyp_170
  have key : κ / φ * h * (Matrix.of fun a j => deriv_sum_eq_of_coeff_lem j (u a) / u a).det =
      (h * matrix_linear_eq_lem_128 d u / ∏ a, u a) * c⁻¹ := by
    rw [matrix_det_prod_eq_lem_50, ← h_step_hyp_60808]
    linear_combination (-(κ / φ * h * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * matrix_linear_eq_lem_128 (fun j => deriv_sum_eq_of_coeff_lem j) y))) * h_lt_hyp_170
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have h_step_hyp_46212 : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, jump] using matrix_eq_zero_lem_168.2 g
  have h_step_hyp_53004 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (abs_le_lem_1254 hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (witt_subspace_le_lem_294 hG (hm.trans h_step_hyp_53004) le_rfl).trans h_step_hyp_46212
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact artin_galois_prop_lem_278 (hsize.2 i l) ((abs_le_lem_1254 hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have h_sum_hyp_218 : ∀ l j, AlgOfSize (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        core_arithmetic_prop_lem_1166 hG hL 𝒜.independent hdim diff_deriv_eq_lem_12 (fun a => hsize.2 i (I a)) d' hd'
      have log_height_finrank_log_le_lem_8 := polynomial_rings_prop_lem_934 hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (abs_le_lem_1254 hG 6 g))) d' h_sum_hyp_218
        (artin_galois_prop_lem_278 hh.2 ((Nat.le_add_right _ _).trans (abs_le_lem_1254 hG 6 g))) L
      rw [← Function.iterate_add_apply] at log_height_finrank_log_le_lem_8
      exact artin_galois_prop_lem_278 log_height_finrank_log_le_lem_8 (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul core_arithmetic_eq_lem_15176 hvc

end Arithmetic2.CompleteVarieties
