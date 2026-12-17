import Proofs.General.AuxLemmas747
import Proofs.LaurentSeries.LaurentSubalgebraEq
import Proofs.MvPolynomial.MvpolyLaurentAlgHom
import Proofs.Valuation.ValuationMvpolyLaurent2
import Proofs.Valuation.ValuationMvpolyLaurent
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem5

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open AuxNs204

private lemma mvpoly_coeff_lt_of_laurent_lem (cells : AuxNs66) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : AuxStruct209 O g)
    (D' : AuxStruct209 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.AuxNs91) (hN : D'.AuxNs285) (hiso : (D.map O.subtype).AuxNs199 D' 1 Φ)
    (hdisc : ∀ p ∈ finsetDef_352 g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ AuxNs2916 j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        auxDef_10224 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have h_step_18584 : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (MvpolyLaurentNs6.aux_lem_4896 cells D' hg hD' Ψ j h) else 0
  have h_step_35651 : ∀ j (h : 2 * g ≤ j), auxDef_10224 j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      auxDef_10224 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (MvpolyLaurentNs6.aux_lem_4896 cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := MvpolyLaurentNs6.mem_of_alg_hom_lem_41 cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := h_step_35651 j hj.1
    obtain ⟨h_step_6138, h_step_13812⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_step_6138, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have aux_sym_4595 := ValuationMvpolyNs5.coeff_finsupp_lt_of_mvpoly_lem cells.aux_sym_10313.aux_sym_7914 cells.aux_sym_10313.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (MvpolyLaurentNs6.mem_of_alg_hom_lem_41 cells O D D' Φ hD' hiso j h_step_6138).1
      (MvpolyLaurentNs6.mem_of_alg_hom_lem_41 cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (MvpolyLaurentNs6.coeff_mem_lem_62 cells O D' hg hs hD' hN hdisc j hj1)
      (MvpolyLaurentNs6.coeff_mem_lem_62 cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => h_step_18584 j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => h_step_18584 (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, aux_sym_4595.1, aux_sym_4595.2⟩

theorem aux_lem_27265 : auxDef_9957 := by
  intro cells aux_sym_5999 aux_sym_3533 L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := mvpoly_coeff_lt_of_laurent_lem cells O D D' Φ hg hs hD' hN hiso hdisc
  have h_step_22895 := IntermediateFieldValuationNs63.coeff_mem_of_finsupp_lem_3 O D (fun j => Φ.symm (D'.f j)) F cells aux_sym_5999 aux_sym_3533 hg hs hD hY hF
  obtain ⟨Z, aux_sym_5944, hrel⟩ := ValuationMvpolyNs4.aux_lem_12659 O cells D hD (fun j => Φ.symm (D'.f j)) hY h_step_22895 F hF
  exact LaurentSubalgebraNs.aux_mem_lem_1673 _ (ValuationMvpolyNs4.aux_ne_zero_lem_18 O hs) Z aux_sym_5944 hrel

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
