import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1540

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}

theorem artin_galois_eq_zero_lem_354 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs2878 b M) {γ : S.CoreArithmeticNs3758}
    (hR : ∀ f, f ∈ IsArtinGaloisIffPred16 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.suppSumProdDef 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ IsArtinGaloisIffPred16 M γ) (hu' : u⁻¹ ∈ IsArtinGaloisIffPred16 M γ) :
    M.v γ.1 u = 1 ∧ γ.2.nat_deg_exists_lem (M.red γ.1 u) = 0 := by
  obtain ⟨h1, h_eq_hyp_8490⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have core_arithmetic_eq_lem_15176 : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 h1).mp core_arithmetic_eq_lem_15176
  refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
  rw [hM.toCoreArithmeticNs1792.core_arithmetic_ne_zero_lem_542 core_arithmetic_eq_lem_15176] at h2'
  have a1 := (γ.2.matrix_linear_iff_lem_570 hr).mp h_eq_hyp_8490
  have a2 := (γ.2.matrix_linear_iff_lem_570 (inv_ne_zero hr)).mp h2'
  rw [γ.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hr] at a2
  omega

theorem artin_galois_eq_of_val_lem_6 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs2878 b M) {γ : S.CoreArithmeticNs3758}
    (hR : ∀ f, f ∈ IsArtinGaloisIffPred16 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.suppSumProdDef 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (zmodDef_48 : (IsArtinGaloisIffPred16 M γ).valuation q = (IsArtinGaloisIffPred16 M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.nat_deg_exists_lem (M.red γ.1 (q / g)) = k := by
  obtain ⟨h_step_hyp_11210, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, Place.artin_galois_eq_zero_lem_4] at hpo
    exact zero_ne_one hpo
  have h_step_hyp_45388 : M.v γ.1 (M.par γ) = 1 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 h_step_hyp_11210.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at h_step_hyp_45388
    exact zero_ne_one h_step_hyp_45388
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ IsArtinGaloisIffPred16 M γ := (val_le_lem_4 _ hgp).mp zmodDef_48.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ IsArtinGaloisIffPred16 M γ := by
    rw [inv_div]
    exact (val_le_lem_4 _ hq).mp zmodDef_48.ge
  obtain ⟨huv, huo⟩ := artin_galois_eq_zero_lem_354 hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, h_step_hyp_45388, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.toCoreArithmeticNs1792.zmod_le_lem_74 γ.1 _ _ hpk.le huv.le, hM.toCoreArithmeticNs1792.abs_sum_le_lem_66 h_step_hyp_11210.2.1,
    hC.val_eq_lem_308 _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 huv.le).mp huv),
    γ.2.artin_galois_eq_lem_18 hC.val_eq_lem_308 hpr, hpo, huo]
  ring

end ArtinGaloisNs1540

open ArtinGaloisNs1540 in
theorem artin_galois_eq_lem_4066 : IsMatrixLinearEqPred1534 := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ polynomial_rings_eq_lem_1442 hG
  have hC := hK.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_le_hyp_1140 := hLK.rings L Ω F t hB X b S M hM
  set D : SchemesCurvesNs8 Ω F := core_arithmetic_eq_lem_300 Ω q + n • X.K with hD
  have card_le_of_mvpoly_poly_lem_20 : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.nat_deg_exists_lem (q / G β) = 2 * k := by
    intro β hβ
    have h_mem_hyp_2248 : S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P := Or.inr (by rwa [S.prop_fld_1118])
    obtain ⟨h_ne_zero_hyp_1506, h_eq_hyp_7290, -, zmodDef_48⟩ := hG β (Or.inl hβ)
    obtain ⟨h_step_hyp_51940, h_step_hyp_37294, -, h_mvpoly_poly_hyp_94⟩ := hG (S.matrix_linear_eq_lem_3368 β) h_mem_hyp_2248
    obtain ⟨hv1, h_le_hyp_1830⟩ := artin_galois_eq_of_val_lem_6 hC hM (h_le_hyp_1140.2 β).1 polynomial_rings_eq_lem_1442 h_ne_zero_hyp_1506 zmodDef_48
    obtain ⟨matrix_linear_eq_lem_4296, h_step_hyp_43854⟩ := artin_galois_eq_of_val_lem_6 hC hM (h_le_hyp_1140.2 (S.matrix_linear_eq_lem_3368 β)).1 polynomial_rings_eq_lem_1442 h_step_hyp_51940 h_mvpoly_poly_hyp_94
    have hw : G (S.matrix_linear_eq_lem_3368 β) / G β ∈ IsArtinGaloisIffPred16 M (S.matrix_linear_eq_lem_3368 β) :=
      ((h_le_hyp_1140.2 (S.matrix_linear_eq_lem_3368 β)).2.2.2 _ (by rw [M.artin_galois_iff_lem_772]; exact h_eq_hyp_7290)).1
    have hw' : (G (S.matrix_linear_eq_lem_3368 β) / G β)⁻¹ ∈ IsArtinGaloisIffPred16 M (S.matrix_linear_eq_lem_3368 β) := by
      rw [inv_div]
      have := h_step_hyp_37294
      rw [S.prop_fld_1118] at this
      exact ((h_le_hyp_1140.2 (S.matrix_linear_eq_lem_3368 β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := artin_galois_eq_zero_lem_354 hC hM (h_le_hyp_1140.2 (S.matrix_linear_eq_lem_3368 β)).1 (div_ne_zero h_step_hyp_51940 h_ne_zero_hyp_1506) hw hw'
    have e : q / G β = q / G (S.matrix_linear_eq_lem_3368 β) * (G (S.matrix_linear_eq_lem_3368 β) / G β) := by
      field_simp
    have h_log_le_hyp_782 : M.v (S.matrix_linear_eq_lem_3368 β).1 (q / G β) = 1 := by rw [e, map_mul, matrix_linear_eq_lem_4296, hwv, mul_one]
    have polynomial_rings_eq_lem_5442 := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact h_log_le_hyp_782)
    rw [one_smul, h_le_hyp_1830] at polynomial_rings_eq_lem_5442
    simp only [hP hβ, ↓reduceIte] at polynomial_rings_eq_lem_5442
    unfold ComplexAnalyticNs64.Over at polynomial_rings_eq_lem_5442 ⊢
    rw [polynomial_rings_eq_lem_5442, e, hM.toCoreArithmeticNs1792.zmod_le_lem_74 _ _ _ matrix_linear_eq_lem_4296.le hwv.le,
      hC.val_eq_lem_308 _ _ _ _ _ ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 matrix_linear_eq_lem_4296.le).mp matrix_linear_eq_lem_4296) ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 hwv.le).mp hwv),
      h_step_hyp_43854, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨h_ne_zero_hyp_1506, -, h_step_hyp_30152, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← card_le_of_mvpoly_poly_lem_20 β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, supp_eq_lem hC.val_fld_6160 polynomial_rings_eq_lem_1442,
          y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 polynomial_rings_eq_lem_1442 h_ne_zero_hyp_1506, h_step_hyp_30152 y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold matrixLinearDef_392
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.mvpolyPolySuppDef β / 2
      = ∑ β ∈ P, M.mvpolyPolySuppDef β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.mvpolyPolySuppDef β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.mvpolyPolySuppDef β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end Arithmetic2.Parshin.ArtinGaloisNs2
