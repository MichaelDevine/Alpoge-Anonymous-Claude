import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.PointBounds

open Module CoreArithmeticNs3662
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω}

theorem matrix_linear_prop_lem_1894 (hK : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.CoreArithmeticNs3758} {x : Place Ω F}
    (hx : M.Over x β) : x.suppSumProdDef 0 (q * M.gen X β ^ 2) := by
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · subst polynomial_rings_eq_lem_1442
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.val_fld_4822 L Ω F t hB X b S M hM β 2 q).2.2.1 polynomial_rings_eq_lem_1442 x hx
  have hL := (hK.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 polynomial_rings_eq_lem_1442
  · simp at h1
    omega

theorem card_sum_mem_lem_64 {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (s : Finset (Place k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 k K).deg_ne_lem = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [SchemesCurvesNs8.deg_ne_lem]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, SchemesCurvesNs8.witt_subspace_le_lem_1044, ih, Finset.card_insert_of_notMem hP]
    simp [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index]
    ring

theorem matrix_linear_le_of_card_lem_8 (hK : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t)
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : IsModel X b.1 M) (T : ∀ i, Finset (Place L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.CoreArithmeticNs3758) ∉ S.convexMeasureDef_14) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.CoreArithmeticNs3758 → Place Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    IsAbsExistsPred188 X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have core_arithmetic_mem_lem_832 := (hK.form.IsAbsExistsPred188 L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, core_arithmetic_mem_lem_832] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.val_le_lem_110 X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have h_eq_hyp_7176 : M.val_le_lem_110 X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [h_eq_hyp_7176, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with h_step_hyp_4258
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.val_le_lem_110 X 2 j q' = (b.1 c)⁻¹ * M.val_le_lem_110 X 2 j q := by
    intro j
    simp only [ComplexAnalyticNs64.val_le_lem_110, h_step_hyp_4258, smul_div_assoc]
    rw [hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, map_inv₀]
  have hle : ∀ j, M.val_le_lem_110 X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.val_le_lem_110 X 2 i q) (Finset.mem_univ j)
    rw [hi, h_eq_hyp_7176] at hj
    calc (b.1 c)⁻¹ * M.val_le_lem_110 X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have matrix_linear_le_lem_796 : M.val_le_lem_110 X 2 i q' = 1 := by rw [hvf, h_eq_hyp_7176, inv_mul_cancel₀ hbc]
  have h_step_hyp_7254 := ((hK.form.forms L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.norm_le_lem_972 X 2 q')
    (fun β _ => by rw [M.core_arithmetic_eq_zero_lem_270]; rfl)).mp h_step_hyp_7254).1 i
  rw [M.core_arithmetic_eq_zero_lem_270, add_zero] at hmem
  have core_arithmetic_eq_zero_lem_46 : M.norm_le_lem_972 X 2 q' i ≠ 0 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 (hle i)).mp matrix_linear_le_lem_796
  have witt_subspace_eq_zero_lem_174 : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.nat_deg_exists_lem (M.norm_le_lem_972 X 2 q' i) := by
    intro P hP
    have h_le_hyp_13302 : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have h_le_hyp_8284 := hT i P hP
    have h_eq_hyp_3362 : S.matrix_linear_eq_lem_3368 ⟨i, P⟩ = ⟨i, P⟩ := S.core_arithmetic_iff_lem_156.mp h_le_hyp_8284
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ h_le_hyp_13302)
    obtain ⟨hv1, -, -, u, hu0, hu, -, h_step_hyp_26672⟩ := hK.form.val_fld_4822 L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have matrix_linear_eq_lem_2406 : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have h_mem_hyp_1278 : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.CoreArithmeticNs16 ⟨i, P⟩ := by
      refine ⟨fun x' hx' => matrix_linear_prop_lem_1894 hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [matrix_linear_eq_lem_2406, hv1]
        exact hle _
      · rw [h_eq_hyp_3362, matrix_linear_eq_lem_2406, hv1]
        exact hle _
    obtain ⟨IsSumExistsPred28, h_step_hyp_47996⟩ := hM.value ⟨i, P⟩ _ h_mem_hyp_1278
    have h_step_hyp_47216 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := matrix_linear_prop_lem_1894 hK hB X b hpre hq hx
      rw [h_step_hyp_4258, smul_mul_assoc, (y ⟨i, P⟩).val_eq_of_prime_spectrum_ideal_lem hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) h_le_hyp_13302
      rw [h_eq_hyp_7176] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have h_step_hyp_8582 : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have h1 := h_step_hyp_47996 _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.core_arithmetic_le_lem_50 coeff_ne_zero_of_val_lem
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt h_step_hyp_47216 h1))
    have h_deg_eq_hyp := h_step_hyp_26672 (hle i)
    rw [← matrix_linear_eq_lem_2406] at h_deg_eq_hyp
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.norm_le_lem_972 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at h_deg_eq_hyp
    rw [h_deg_eq_hyp] at h_step_hyp_8582 IsSumExistsPred28
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.matrixLinearDef_696 i P = 0 := by simp [hsk.2.1 i P, h_le_hyp_8284]
    have hg0 : M.norm_le_lem_972 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.matrix_linear_iff_lem_4 hC IsSumExistsPred28).mp h_step_hyp_8582
    rw [P.matrix_linear_iff_lem_570 hg0] at h1
    have hM' := hC.val_eq_lem_308 L (S.K i)
    rw [hM' P _ _ (mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ hgen.1),
      P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hgen.1] at h1
    change P.nat_deg_exists_lem u = 0 at hu
    have h_step_hyp_16422 : P.nat_deg_exists_lem (S.gen ⟨i, P⟩) = (S.X i).K P + S.matrixLinearDef_696 i P := hgen.2
    rw [h_step_hyp_16422, hcusp, hu] at h1
    omega
  have h_finrank_le_hyp_46 : M.norm_le_lem_972 X 2 q' i ∈ matrixDef_200 L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.matrixLinearDef_696 i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.val_fld_2362 L (S.K i)]
    intro P
    have hP0 := (hC.val_fld_2362 L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := witt_subspace_eq_zero_lem_174 P hP
      have hcusp : S.matrixLinearDef_696 i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h core_arithmetic_eq_zero_lem_46
      · simp at h
        omega
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.matrixLinearDef_696 i - ∑ P ∈ T i, Finsupp.single P 1).deg_ne_lem < 0 := by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708, card_sum_mem_lem_64]
    have hd : S.d i = ((S.X i).K + S.matrixLinearDef_696 i).deg_ne_lem := rfl
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044] at hd
    have := hcard i
    omega
  rw [hC.val_fld_1184 L (S.K i) _ IsPolyCoeffNatDegLePred6] at h_finrank_le_hyp_46
  exact core_arithmetic_eq_zero_lem_46 ((Submodule.mem_bot L).mp h_finrank_le_hyp_46)

end Arithmetic2.Parshin.ArtinGaloisNs2.PointBounds
