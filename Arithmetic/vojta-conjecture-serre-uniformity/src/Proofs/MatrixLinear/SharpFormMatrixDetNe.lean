import Proofs.WittSubspace.SharpFormWittSubspacePred8
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Fintype (card)

namespace MatrixLinearNs1190

theorem matrix_det_ne_zero_of_sum_lem_12 {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, h_mem_hyp_2074, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem matrix_linear_le_lem_236 (a β : ℕ) : a + 2 ^ β ≤ wittSubspaceDef_326 a β := by
  unfold wittSubspaceDef_326
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem abelian_heights_le_lem_714 (hM : IsMatrixLinearLePred154) (a β : ℕ) : wittSubspaceDef_326 a β ≤ absDef_278 a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem matrix_linear_le_lem_186 (hM : IsMatrixLinearLePred154) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 2 + sumDef_256 (absDef_278 a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < sumDef_10 (a ^ 2 + 1) (absDef_278 a β) :=
    (hM.1 _ _ (absDef_278 a β) (absDef_278 a β) le_rfl le_rfl).2.2.2.2.1
  have h_eq_hyp_32 : sumDef_256 (absDef_278 a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize absDef_278 a β = A at h_eq_hyp_32 ⊢
  have h1 : 1000 ≤ sumDef_256 A 1 := by simp [sumDef_256]
  have h12 : sumDef_256 A 1 ≤ sumDef_256 A 4 := abelian_heights_le_lem_308 A (by norm_num)
  have h_le_hyp_12202 : sumDef_256 A 2 ≤ sumDef_256 A 4 := abelian_heights_le_lem_308 A (by norm_num)
  have h_norm_lt_hyp_10 : sumDef_256 A 1 ≤ sumDef_256 A 5 := abelian_heights_le_lem_308 A (by norm_num)
  have h_lt_hyp_1430 : sumDef_256 A 9 = sumDef_256 A 4 * sumDef_256 A 5 := by rw [← polynomial_rings_le_lem_1240]
  have hc : 2 * sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4 + 4 ≤ sumDef_256 A 9 := by
    rw [h_lt_hyp_1430]; nlinarith [Nat.mul_le_mul_left (sumDef_256 A 4) (h1.trans h_norm_lt_hyp_10)]
  calc L + 2 * sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4 + 3
      ≤ (2 * sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4) hL]
    _ ≤ sumDef_256 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_eq_hyp_32

theorem matrix_linear_le_lem_318 {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := polynomial_rings_le_lem_734 L₃
  have haS : a ≤ size L₃ := ha.trans (abelian_heights_le_lem_18 L₃)
  have h_eq_hyp_2298 : β ≤ size L₃ := hβ.trans (abelian_heights_le_lem_18 L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have val_fld_1558 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have h_dvd_hyp_98 : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (val_fld_1558 ▸ polynomial_rings_le_lem_1326 hD)
  have matrix_linear_eq_lem_2406 : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left matrix_linear_eq_lem_2406 2)
          (Nat.pow_le_pow_right (by norm_num) h_eq_hyp_2298)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem abelian_heights_le_of_log_lem_6 {a n d β : ℕ} {J idealNormIdealDiscrDef_2 Λ' Λ : ℝ} (hnd : n + d ≤ a) (matrix_eq_zero_lem_168 : 0 ≤ J) (h_ne_zero_hyp_96 : 0 ≤ idealNormIdealDiscrDef_2)
    (h_log_ne_zero_hyp : idealNormIdealDiscrDef_2 ≤ J / (2 ^ (β + 3) * a ^ 2)) (h_eq_hyp_8132 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (h_eq_hyp_322 : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (idealNormIdealDiscrDef_2 + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg matrix_eq_zero_lem_168 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := div_nonneg matrix_eq_zero_lem_168 hP.le
  have witt_subspace_eq_lem_2668 : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := h_eq_hyp_322
  have hsum : idealNormIdealDiscrDef_2 + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [h_eq_hyp_8132, e2]; rw [witt_subspace_eq_lem_2668] at h_log_ne_zero_hyp; linarith
  have h_step_hyp_1454 : 0 ≤ idealNormIdealDiscrDef_2 + Λ' + 2 * Λ + n := by
    rw [h_eq_hyp_8132, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (idealNormIdealDiscrDef_2 + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum h_step_hyp_1454 (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg matrix_eq_zero_lem_168 (by positivity); linarith

theorem matrix_linear_le_lem_1786 {a β : ℕ} {T Q val_fld_4726 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * val_fld_4726 ≤ J) (hl : 1 / 2 ≤ val_fld_4726) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * val_fld_4726) + a) * 4 ≤ J := by
  have h1 : 2 * (T * val_fld_4726) + a ≤ (2 * T + 2 * a) * val_fld_4726 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * val_fld_4726 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * val_fld_4726) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * val_fld_4726) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * val_fld_4726) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * val_fld_4726 := by ring
    _ ≤ Q * val_fld_4726 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end MatrixLinearNs1190

open MatrixLinearNs1190 in
theorem matrix_linear_lt_lem_234 : MatrixLinearNs1190 := by
  intro hB hR hM hRA hRoot h_le_hyp_15198 h_step_hyp_26126 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD h_mem_hyp_1064 hc
  have h_le_hyp_4022 : 0 < L := hD.2.2.1
  have h_le_hyp_3174 := abelian_heights_le_lem_714 hM a β
  have h_step_hyp_41164 := matrix_linear_le_lem_236 a β
  have h_lt_hyp_2066 : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := matrix_linear_le_lem_186 (a := a) (β := β) hM h_le_hyp_4022
  set A := absDef_278 a β with h_step_hyp_60346
  set D := depth a β * L with h_step_hyp_8568
  have hsA : 𝒢.s ≤ A := hD.1
  have h_le_hyp_11758 : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_step_hyp_31414 : card σ ≤ A := by have := hT.1; omega
  obtain ⟨h_eq_hyp_2196, h_le_hyp_13234⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, zmodDef_48, witt_subspace_eq_zero_lem_174, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT h_le_hyp_3174 hsA h_le_hyp_11758 hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, h_step_hyp_18986, hE⟩ := h_le_hyp_15198 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD h_mem_hyp_1064
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst zmodDef_48
  have hR1 : 𝒢'.SchemesCurvesNs180 A X (L + sumDef_256 A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((h_le_hyp_13234 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := abelian_heights_le_lem_308 A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, MatrixLinearNs298, MatrixLinearNs1586, hind, hrows, hrank, h_step_hyp_1986, hA1, hP⟩ :=
    h_step_hyp_26126 F σ (Fin r) 𝒢' A X (L + sumDef_256 A 1) (contradiction_of_plaquette_and_expander_routing R) ξ V hR1 h_step_hyp_31414 (fun l => (hU.2 l).1) witt_subspace_eq_zero_lem_174
      hT.2.2.2.2
  have hbound : ∀ i, Bounded2 (size (L + sumDef_256 A 1 + sumDef_256 A 2)) (contradiction_of_plaquette_and_expander_routing R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (contradiction_of_plaquette_and_expander_routing R i) 0).1
      (by have := abelian_heights_le_lem_18 (L + sumDef_256 A 1 + sumDef_256 A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + sumDef_256 A 1 + sumDef_256 A 2) r s e (contradiction_of_plaquette_and_expander_routing R) P (𝒢'.z.val ∘ ξ) V MatrixLinearNs298 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 h_step_hyp_1986 hA1 hP with
    h_step_hyp_41356 | ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_24646⟩ | hcomp
  · left
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_step_hyp_41356
    exact ⟨H, h_ne_zero_hyp_280, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_1326 (by omega))) h_step_hyp_60686, h_step_hyp_24646⟩
  ·
    exfalso
    set L₃ := L + sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4 with h_step_hyp_4766
    set IsCoreArithmeticLePred434 := X ^ 2 ^ size (L₃ + sumDef_256 A 1) with hXB
    have h_le_hyp_13598 : X ^ 2 ^ size L₃ ≤ IsCoreArithmeticLePred434 :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_1326 (by omega)))
    have h_val_hyp_146 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have h_le_hyp_14154 : X ≤ IsCoreArithmeticLePred434 := (Nat.le_self_pow (by positivity) X).trans h_le_hyp_13598
    have hy : ∀ i, 𝒢'.MatrixLinearNs2330 IsCoreArithmeticLePred434 L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.polynomial_rings_le_lem_1544 hX1 h_le_hyp_14154 (by omega) (hU.2 _).1
    have h_step_hyp_36098 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A IsCoreArithmeticLePred434 L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact matrix_linear_le_lem_138 (by omega)) hy (core_arithmetic_le_lem_6308 h_val_hyp_146 h_le_hyp_13598 le_rfl hHs)
    have h_step_hyp_33862 : 𝒢'.SchemesCurvesNs180 A IsCoreArithmeticLePred434 (L₃ + sumDef_256 A 1) 0 :=
      hRA F 𝒢 𝒢' ε A IsCoreArithmeticLePred434 _ 0 hsurj
        ((h_le_hyp_13234 A (L₃ + sumDef_256 A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [polynomial_rings_eq_lem_1754]; omega))
    have abs_sum_le_lem_246 : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(mvpoly_poly_mem_lem_304 𝒢'.z _ (fun i => (hy i).1) H).2]; exact h_step_hyp_24646
    exact ((hR F 𝒢' A IsCoreArithmeticLePred434 (L₃ + sumDef_256 A 1)).2.2.2.2.1 _ h_step_hyp_33862 hf).1 (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind h_ne_zero_hyp_280) abs_sum_le_lem_246
  ·
    right
    have h_le_hyp_8370 : (E * MatrixLinearNs1586).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E MatrixLinearNs1586 (isUnit_iff_ne_zero.mpr h_step_hyp_18986), hrank]
    obtain ⟨I, hI⟩ := matrix_det_ne_zero_of_sum_lem_12 (E * MatrixLinearNs1586) h_le_hyp_8370
    obtain ⟨N, val_fld_4070, h_step_hyp_28600, h_step_hyp_59630⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.polynomial_rings_eq_lem_4394 𝒢'.D ξ = (E * MatrixLinearNs1586).submatrix I id * MatrixLinearNs298 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at h_step_hyp_59630
    have h_log_le_hyp_998 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have h_log_le_hyp_386 : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) h_eq_hyp_2196
    have log_height_abs_le_lem := matrix_linear_le_lem_318 (a := a) (β := β) (L₃ := L + sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast log_height_abs_le_lem
    have h_eq_hyp_322 := matrix_linear_le_lem_1786 (a := a) (β := β) hcast h_eq_hyp_2196 h_log_le_hyp_386
    unfold IsWittSubspacePropPred8
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + sumDef_256 A 1 + sumDef_256 A 2 + sumDef_256 A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V MatrixLinearNs298 ((E * MatrixLinearNs1586).submatrix I id) val_fld_4070
      (mul_nonneg (pow_nonneg zero_le_two _) h_log_le_hyp_998)
      (div_nonneg h_lt_hyp_1466 (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) h_step_hyp_1986 hI hcomp h_step_hyp_59630
      a' b' ha' hb').trans ?_
    gcongr
    exact abelian_heights_le_of_log_lem_6 (by have := hT.1; omega) h_lt_hyp_1466 (Real.log_natCast_nonneg N) h_step_hyp_28600 rfl
      (mul_nonneg (pow_nonneg zero_le_two _) h_log_le_hyp_998) h_eq_hyp_322

end Arithmetic2.V.SharpForm
