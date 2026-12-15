import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.PolynomialRings.WittSubspaceNs1034PolynomialRingsMvpolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.EffectiveForm (Bounded2)

theorem polynomial_rings_le_of_mvpoly_poly_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) (cancel : WittSubspaceStruct234) {G : ℕ → ℕ}
    (bound : EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : Bounded2 g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : MvpolyPolyStruct200 den num g B ρ J c z τ M) (h_lt_hyp_894 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ logHeightFinrankDef_2 (abelianHeightsDef_36 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, logHeightFinrankDef_2 a ≤ J + 2 ∧ J ≤ logNorm (1 + a * abelianHeightsDef_36 c (z ∘ Sum.inl) den) ∧
        logHeightFinrankDef_2 (1 + a * abelianHeightsDef_36 c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, val_fld_5846⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have hl := Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F
  have h_le_hyp_8306 : 1 ≤ finrankLogDef_14 F := hfE ▸ (val_fld_5846 1).1
  have h_le_hyp_7156 : finrankLogDef_14 F ≤ ρ * J := by rw [← hfE]; exact ((val_fld_5846 1).2.2 B hB).trans hP.IsLogPrimeEqPred
  have h_lt_hyp_1466 : 0 < J := pos_of_mul_pos_right (by linarith) h_lt_hyp_894.le
  have h_le_hyp_5436 : ρ * J ≤ J / 2 := by nlinarith
  have h_le_hyp_4394 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_hyp_9586 : J ≤ (g + 1) * J := by nlinarith
  have h_step_hyp_36114 : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have h_prod_le_hyp_10 : logHeightFinrankDef_2 (abelianHeightsDef_36 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans h_le_hyp_9586)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 h_lt_hyp_1466.le)).trans h_step_hyp_36114
  refine ⟨hJ1, h_le_hyp_4394, h_prod_le_hyp_10, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (abelianHeightsDef_36 c (z ∘ Sum.inl) den) (J + 1) hP.artin_galois_ne_zero_of_matrix_det_lem (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * abelianHeightsDef_36 c (z ∘ Sum.inl) den)).2.1
  rw [Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034.CombinatoricsGraphNs1074.combinatorics_graph_eq_zero_lem_362 Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (abelianHeightsDef_36 c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end Arithmetic2.FixedDegree
