module
public import Proofs.NumberField.NumberFieldPolyLe2
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

private theorem AuxNs5508.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : AuxNs5508 F K n B) (hB : B ≤ B') : AuxNs5508 F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem aux_sym_2482.AuxStruct.aux_lem_6360 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K} (he : X.AuxStruct J e) :
    AuxNs5508 X.F X.K (8 * g - 8) ((aux_sym_1727^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := aux_sym_2482.aux_lem_18817 (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have h_step_21241 : 8 ≤ G^[2] b := hG.aux_le_lem_107 (i := 0) (by norm_num)
  have h_step_14832 : 8 * g ≤ G^[3] b := hG.aux_sym_351 h_step_21241 (hG.aux_sym_224 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.aux_lem_490 h_step_14832
  have h4 : 4 ≤ G^[3] b := hG.aux_le_lem_107 (i := 1) (by norm_num)
  have h_step_29335 : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.aux_sym_32 hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.aux_sym_351 (hG.up h_step_21241 (by omega)) h_step_29335
  have aux_sym_4735 := aux_sym_2482.AuxNs6201.aux_le_lem_3743 hG hg (hG.aux_sym_224 5 hgb) (hG.aux_sym_224 5 hd) hc he hE
  have aux_sym_8282 : ∀ i j, aux_sym_4157.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    aux_iff_lem_399.1 ((auxDef_6454 X.F J).aux_le_lem_10105 hG ((auxDef_6454 X.F J).aux_decl_80.aux_le_lem_10105 hG aux_sym_4735 j) i)
  have aux_sym_6094 := of_number_field_poly_lem_2 hE.aux_lem_11925 (hE.aux_sym_7283 hg) aux_sym_8282
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.aux_le_lem_105 hn
  have aux_sym_4074 : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.aux_sym_32 hs (hG.aux_le_lem_107 (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.aux_sym_351 (hG.up aux_sym_4074 (by omega)) le_rfl
  have aux_sym_5952 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ aux_sym_1727^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ aux_sym_1727^[1] G b := hG.aux_le_lem_498 (by norm_num) hN
    exact hG.aux_le_lem_8421 h1 (by norm_num)
  refine aux_sym_6094.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast aux_sym_5952

end aux_sym_5167.aux_sym_3096
