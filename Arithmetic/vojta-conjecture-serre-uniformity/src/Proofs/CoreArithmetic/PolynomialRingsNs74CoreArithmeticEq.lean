module
public import Proofs.PolynomialRings.PolynomialRingsNs74MvpolyPolySupp
public import Proofs.MatrixLinear.PolynomialRingsNs74MatrixDetProd
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsLe
public import Proofs.PolynomialRings.WittSubspaceNs66AbelianHeightsEq
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart3

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs792

theorem core_arithmetic_eq_lem_5606 (hn : IsPolynomialRingsEqPred46) (hs : IsPolynomialRingsEqPred426) : IsMvpolyPolyEqZeroPred2 := by
  intro a G G' core_arithmetic_exists_lem_630 hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T h_step_hyp_49074 t ϑ H ha log_height_finrank_log_le_lem_8 hH hc hT hW artin_galois_exists_of_submodule_matrix_lem hreg E _ _ z t₀ h_step_hyp_47282 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := polynomial_rings_le_lem_862 core_arithmetic_exists_lem_630.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h_eq_hyp_8490 : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G core_arithmetic_exists_lem_630.1 (hn a G core_arithmetic_exists_lem_630.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T h_step_hyp_49074 ha log_height_finrank_log_le_lem_8 (by nlinarith) hc
    hreg hT hW artin_galois_exists_of_submodule_matrix_lem E z t₀ h_step_hyp_47282 h hz hr0 hs0 with ⟨P, h0, hd, hh, core_arithmetic_eq_lem_15176⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (core_arithmetic_exists_lem_630.2 g))
      simp [Function.iterate_succ_apply']
    have polynomial_rings_le_lem_1128 : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, core_arithmetic_eq_lem_15176⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have mvpoly_poly_eq_lem_1986 : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem core_arithmetic_eq_lem_9834 : PolynomialRingsNs2264 :=
  polynomial_rings_eq_lem_2588 PolynomialRingsNs992.polynomial_rings_mem_lem_172 polynomial_rings_eq_lem_5998
    (core_arithmetic_eq_lem_5606 polynomial_rings_eq_lem_280 matrix_linear_eq_lem_972)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
