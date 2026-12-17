module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.MvPolynomial.MvpolyFinsetCoeff16
public import Proofs.MvPolynomial.MvpolyMem2
public import Proofs.Derivation.DerivationMatrixDetEq6
public import Proofs.Derivation.DerivationMatrixDetEq7

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 aux_sym_5167.AuxNs890.AuxNs5351

private theorem sum_prod_eq_lem_33 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem aux_eq_lem_7362 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (auxDef_7799 P (auxDef_2871 P.M (e, b, i))) = 1 ∧
      ∀ j, P.aux_sym_1508 j (auxDef_7799 P (auxDef_2871 P.M (e, b, i))) = P.aux_sym_1508 j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [aux_eq_lem_4193]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [aux_eq_lem_8110]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem aux_lem_32288 : AuxNs5351 := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, aux_sym_5417⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, auxDef_7799 P, aux_lem_27746 P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := aux_lem_30106 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrix_det_ne_zero_lem_44 P b
  obtain ⟨σ₀, h_step_36334⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_step_36334 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => aux_eq_lem_7362 P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => auxDef_2871 P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((auxDef_7799 P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aux_sym_1508 j ((auxDef_7799 P ∘ I) i) = P.aux_sym_1508 j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, ne_zero_of_matrix_det_lem_13 P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := aux_sym_5417 i b q
  rw [← div_div, heq, sum_prod_eq_lem_33]
  refine sum_mem fun a _ =>
    mul_mem (aux_mem_lem_1338 P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => aux_eq_lem_10954 P O b hQ hx q hq hj (hw a l i)
  exact mem_of_matrix_det_lem_15 P O b hQ hx σ₀ h_step_36334 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end aux_sym_5167.AuxNs890
