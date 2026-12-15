import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ConvexMeasureNs

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem tensor_liouville_eq_zero_lem_14 (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) {t : Ω} (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t)
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {P : Finset S.CoreArithmeticNs3758} (hP : CoreArithmeticStruct400 X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨h_ne_zero_hyp_1506, hK0, hds⟩, -⟩ := abs_exists_lem_148.val_fld_6154 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := abs_exists_lem_148.mul L Ω F t hB X b S M hpre
  obtain ⟨val_fld_4290, h_step_hyp_2608, h_log_le_hyp_782⟩ := (hmul _ h_ne_zero_hyp_1506).1 3
  obtain ⟨-, matrix_linear_le_lem_796, coeff_ne_zero_of_val_lem, h_step_hyp_7254, -⟩ := abs_exists_lem_148.one L Ω F t hB X b S M hpre _ val_fld_4290
  obtain ⟨-, -, IsPolyCoeffNatDegLePred6⟩ := abs_exists_lem_148.deg L Ω F t hB X b S M hpre _ val_fld_4290
  obtain ⟨P₀⟩ := (@k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i) _ _ _ _).nonempty
  set β : S.CoreArithmeticNs3758 := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, core_arithmetic_mem_lem_832, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hP.gen β
  have h_le_hyp_5290 := (k.form.IsAbsExistsPred188 L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have h_mvpoly_poly_eq_hyp_2 : log_height_le_lem_26 M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [h_step_hyp_2608, hK0]
  have hmem : s ∈ IsAbsMemPred10 M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (h_step_hyp_7254 s).2 ⟨?_, ?_⟩
    · rw [h_mvpoly_poly_eq_hyp_2]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.val_le_lem_110 X 3 j s ≤ 1 := by
        rw [h_le_hyp_5290] at core_arithmetic_mem_lem_832
        exact (Finset.le_sup (f := fun i => M.val_le_lem_110 X 3 i s) (Finset.mem_univ j)).trans core_arithmetic_mem_lem_832
      rw [(h_log_le_hyp_782 j).2.2, (hds j).2]
      simpa [ComplexAnalyticNs64.val_le_lem_110, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.CoreArithmeticNs16 β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((abs_exists_lem_148.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have h_step_hyp_38134 : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨ha0, h_val_hyp_160⟩ := hR.2.2.2.mp h_step_hyp_38134
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := h_val_hyp_160.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have h_ne_zero_hyp_1872 : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := val_fld_4290.ne β
  have hvs : M.v β.1 s = artinGaloisDef_732 M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(matrix_linear_le_lem_796 β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr h_ne_zero_hyp_1872)).mp hv1
  have h0 := IsPolyCoeffNatDegLePred6 s hmem β.1 hvs
  rw [(h_log_le_hyp_782 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end ConvexMeasureNs

theorem artin_galois_eq_lem_156 : IsArtinGaloisEqPred478 := by
  intro k abs_exists_lem_148 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := ConvexMeasureNs.tensor_liouville_eq_zero_lem_14 k abs_exists_lem_148 hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨h_ne_zero_hyp_1506, hK0, hds⟩, -⟩ := abs_exists_lem_148.val_fld_6154 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := abs_exists_lem_148.mul L Ω F t hB X b S M hpre
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, AbsStruct16 M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ log_height_le_lem_26 M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, artinGaloisDef_464 M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ h_ne_zero_hyp_1506).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have coeff_ne_zero_of_val_lem : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, ArtinGaloisNs516, h_step_hyp_25874, h_step_hyp_42908, hle⟩ := (abs_exists_lem_148.integrableMeasurableIntegralDef L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) coeff_ne_zero_of_val_lem
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * ArtinGaloisNs516, ?_⟩⟩
    obtain ⟨h_step_hyp_55716, h_ideal_norm_ideal_ne_zero_hyp_6, hdn⟩ := deriv_coeff_nat_deg_le_lem_6 n
    obtain ⟨hG, hK, core_arithmetic_eq_lem_15176⟩ := (hmul _ h_step_hyp_55716).2.1 ArtinGaloisNs516 h_step_hyp_25874
    refine ⟨hG, by rw [hK, h_ideal_norm_ideal_ne_zero_hyp_6, h_step_hyp_42908, add_zero], fun i => ?_⟩
    rw [(core_arithmetic_eq_lem_15176 i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro h_eq_hyp_5920 n hn3
    have zmodDef_48 : ∀ i, S.val i = 0 := fun i => by simp [MatrixLinearNs2202.val, h_eq_hyp_5920]
    have h_eq_hyp_3362 : ∀ β : S.CoreArithmeticNs3758, S.matrix_linear_eq_lem_3368 β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.convexMeasureDef_14 := by simpa [MatrixLinearNs2202.convexMeasureDef_14] using h
      simp [h_eq_hyp_5920] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have matrix_linear_le_lem_796 : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [h_eq_hyp_3362]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (deriv_coeff_nat_deg_le_lem_6 n).1, (deriv_coeff_nat_deg_le_lem_6 n).2.1, fun i => ?_⟩
    rw [(deriv_coeff_nat_deg_le_lem_6 n).2.2 i, zmodDef_48 i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (matrix_linear_le_lem_796 j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end Arithmetic2.Parshin.ArtinGaloisNs2
