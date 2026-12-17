module
public import Proofs.NumberField.NumberFieldPolyRingHom5
public import Proofs.NumberField.NumberFieldPlaceMatrixLe21

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem matrix_le_of_lin_indep_lem_2 (hG : aux_sym_8606 G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (auxDef_6454 F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (auxDef_6454 F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := det_ne_zero_lem_39 A hA
  set B := A.submatrix I id
  have aux_sym_6395 : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.card_le_lem_283 hm
  have hB : ∀ k l, (auxDef_6454 F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul aux_sym_6395, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (aux_le_lem_1397 _ _).trans (hG.up (hG.aux_sym_266 ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (auxDef_6454 F J).matrix_le_of_card_lem_3 hG hcard hB a c
  · exact (auxDef_6454 F J).aux_le_lem_104 hG hcard hB

theorem place_log_le_of_finrank_lem (hG : aux_sym_8606 G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (auxDef_6454 F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, aux_sym_5417, aux_sym_1515, hinf⟩ :=
    place_finrank_le_of_number_field_lem_6 y hH fun a => aux_iff_lem_399.mp (hy a)
  refine ⟨N, hN, aux_sym_5417.trans ?_, aux_sym_1515, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.aux_le_lem_105 (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.aux_sym_351 (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.aux_sym_351 h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.aux_le_lem_105 h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end aux_sym_5167.aux_sym_3096
