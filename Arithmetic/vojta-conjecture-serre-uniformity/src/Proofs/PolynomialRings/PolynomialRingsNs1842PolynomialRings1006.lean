module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.PolynomialRings.PolynomialRingsNs1842MatrixDetSum
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs2064

theorem polynomial_rings_prop_lem_1006 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : IsPolynomialRingsExistsPred308 a g z) : IsPolynomialRingsExistsPred308 a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => artin_galois_prop_lem_3028 h (hw l), hgen⟩

end PolynomialRingsNs2064

open Arithmetic2.DivisorialModels.PolynomialRingsNs2064 in
theorem polynomial_rings_eq_lem_1324 : PolynomialRingsNs2064 := by
  intro h_mem_hyp_232 h_finite_hyp_38 a G G' h_step_hyp_55878 h_step_hyp_53878 hSA g K _ _ O n z D c h_mem_hyp_2074 hD hz hc hcs h_exp_le_hyp_16 h_eq_hyp_2502
  have hG : ArtinGaloisNs2378 a G := h_step_hyp_55878.1
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_51478, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) g g 0 0
  have h_step_hyp_5112 : Bounded2 g Q.trailingCoeff := hQ ▸ (h_step_hyp_51478 H h_step_hyp_60686).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_ne_zero_hyp_604
  have h_eq_hyp_7818 := val_lt_of_mvpoly_poly_lem_14 hz hc h_exp_le_hyp_16 (hQ ▸ (artin_galois_eq_lem_6734 z c H).symm.trans h_mem_hyp_2294)
  obtain ⟨p, i, hpb, -, h_step_hyp_45388, hpu⟩ := h_mem_hyp_232 K O n g z Q.trailingCoeff hz hc0 h_step_hyp_5112 h_eq_hyp_7818
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 D z' = aeval z (pderiv i p) := by rw [hz', (h_finite_hyp_38 K n D z).1 hD i, deriv_sum_eq_of_mvpoly_poly_lem_2 hD]
  have h_val_hyp_280 : O.valuation (matrix_linear_eq_lem_128 D z') = 1 := h_step_hyp_5298 ▸ hpu
  have h_step_hyp_47934 : matrix_linear_eq_lem_128 D z' ≠ 0 := fun h => by rw [h, map_zero] at h_val_hyp_280; exact zero_ne_one h_val_hyp_280
  obtain ⟨h_step_hyp_9426, D', hD', hchain⟩ := (h_finite_hyp_38 K n D z').2 h_step_hyp_47934
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_le_hyp_8934 : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.abelian_heights_le_lem_614 (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have h_le_hyp_13604 : g₁ ≤ G' g := h_le_hyp_8934.trans (show G^[1] g ≤ G' g from h_step_hyp_55878.le (by norm_num) le_rfl)
  have h_eq_hyp_6070 : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono h_le_hyp_8934))).trans (show G^[4] g ≤ G' g from h_step_hyp_55878.le (by norm_num) le_rfl)
  have hpz : AlgOfSize g₁ z (aeval z p) := artin_galois_prop_lem_3028 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_354 z hpb)
  have h_norm_lt_hyp_44 : AlgOfSize g₁ z (aeval z (pderiv i p)) := artin_galois_prop_lem_3028 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_354 z (hpd hpb i))
  have h_step_hyp_46074 : ∀ l, AlgOfSize g₁ z (z l) := fun l => artin_galois_prop_lem_3028 (by omega) (polynomial_rings_eq_lem_1938 z l)
  have h_step_hyp_46570 : ∀ l, AlgOfSize g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using h_step_hyp_46074 l
  have h_mem_hyp_1706 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using artin_galois_mem_of_mvpoly_poly_lem_90 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_eq_hyp_4730, core_arithmetic_eq_of_has_deriv_lem_2⟩ := h_step_hyp_53878 g₁ K n z z' (PolynomialRingsNs2064.polynomial_rings_prop_lem_1006 (by omega) h_mem_hyp_2074) h_step_hyp_9426 h_step_hyp_46570
  have h_step_hyp_31522 : ∀ x ∈ O, AlgOfSize (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize (G (G (G g₁))) z x := (core_arithmetic_eq_of_has_deriv_lem_2 (G (G g₁)) (hG.core_arithmetic_le_lem_262 2 g₁) x).2 hxs
    have h_step_hyp_1538 : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, artin_galois_prop_lem_3028 h_eq_hyp_6070 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨h_mem_hyp_1706 l, artin_galois_prop_lem_3028 h_le_hyp_13604 (h_step_hyp_46570 l)⟩
    have hmem : matrix_linear_eq_lem_128 D (Function.update z' j x) ∈ O := matrix_linear_mem_lem_1742 D fun l k => h_eq_hyp_2502 _ (h_step_hyp_1538 l).1 (h_step_hyp_1538 l).2 k
    have hinv : (matrix_linear_eq_lem_128 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_val_hyp_280, inv_one])
    have h3 : D' j x = matrix_linear_eq_lem_128 D (Function.update z' j x) * (matrix_linear_eq_lem_128 D z')⁻¹ := by
      rw [← (h_finite_hyp_38 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_step_hyp_47934]
    rw [h3]
    exact mul_mem hmem hinv
  have h_val_hyp_222 : O.valuation (z' i) < 1 := by simpa [hz'] using h_step_hyp_45388
  obtain ⟨O', log_height_le_lem_26, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_eq_hyp_4730 hD' ⟨hz.1, h_mem_hyp_1706⟩ h_val_hyp_222 h_step_hyp_31522
  have hto : ∀ x, AlgOfSize g₁ z x → AlgOfSize (G g₁) z' x := fun x hx => (core_arithmetic_eq_of_has_deriv_lem_2 g₁ le_rfl x).1 hx
  refine ⟨O', log_height_le_lem_26, fun j x hx => ?_, fun x hx => hdom x (hto x (artin_galois_prop_lem_3028 (by omega) hx))⟩
  have h_mem_hyp_1124 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (h_step_hyp_46074 l))).1 (hz.2 l)
  have h_step_hyp_1538 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_mem_hyp_1124 l
  have hmem : matrix_linear_eq_lem_128 D' (Function.update z j x) ∈ O' := matrix_linear_mem_lem_1742 D' fun l k => hstab k _ (h_step_hyp_1538 l)
  have h_mem_hyp_152 : matrix_linear_eq_lem_128 D z' ∈ O' := by rw [h_step_hyp_5298]; exact (hdom _ (hto _ h_norm_lt_hyp_44)).1 (artin_galois_mem_of_mvpoly_poly_lem_90 hz _)
  rw [← (h_finite_hyp_38 K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_mem_hyp_152

end Arithmetic2.PolynomialRingsNs1842
