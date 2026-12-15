import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1614

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem artin_galois_eq_lem_5222 {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (φ : Place k K → ℤ)
    (D : SchemesCurvesNs8 k K) (h : ∀ P, φ P = D P) : SchemesCurvesNs8.wittCoeffWittDef φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin]

theorem sum_prod_mem_lem_34 (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have h_step_hyp_11266 : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, deriv_coeff_nat_deg_le_lem_6 a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), deriv_coeff_nat_deg_le_lem_6 a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      h_step_hyp_11266 _ hj0, ih hs]

variable {S : MatrixLinearNs2202 L}

def computable_abs_exists_lem (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) (x : Place Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def IsSuppProdMemPred (M : ComplexAnalyticNs64 Ω F S) (E : SchemesCurvesNs8 Ω F) (β : S.CoreArithmeticNs3758) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), computable_abs_exists_lem M β x ^ (-E x)

variable [MatrixLinearNs232 Ω F] {t : Ω} {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S}

theorem finrank_card_le_lem_54 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (hM : CoreArithmeticNs2878 b.1 M) :
    AbsStruct16 M (M.gen X)⁻¹ ∧ log_height_le_lem_26 M (M.gen X)⁻¹ = X.K ∧
      ∀ i, artinGaloisDef_464 M (M.gen X)⁻¹ i = S.d i ∧ artinGaloisDef_732 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hG := k.loc.complex_analytic_eq_lem_98 L Ω F t hB X b S M hM
  have hO := k.loc.val_fld_974 L Ω F t hB X b S M hM
  have h_mem_hyp_4330 := k.loc.skel L S
  have hK := k.artin_galois_prop_lem_12 hB hM
  have hV := hM.toCoreArithmeticNs1792
  have h_norm_lt_hyp_44 : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have coeff_ne_zero_of_val_lem : ∀ i, Nonempty (Place L (S.K i)) := fun i => by
    have := hC.val_fld_5518 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold ComplexAnalyticNs64.val_le_lem_110 at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have h_step_hyp_7080 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have h_ideal_mem_hyp_38 : AbsStruct16 M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (h_step_hyp_7080 ⟨i, P⟩).trans (h_step_hyp_7080 ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.convexMeasureDef_14
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.core_arithmetic_mem_lem_1034 hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.core_arithmetic_iff_lem_156.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.core_arithmetic_mem_lem_1034 hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (hg0 _), (hG (M.sp x)).1 x (M.core_arithmetic_iff_lem_880 x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨h_ideal_mem_hyp_38, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold log_height_le_lem_26
    refine artin_galois_eq_lem_5222 _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (hg0 _), (hG (M.sp x)).1 x (M.core_arithmetic_iff_lem_880 x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (h_norm_lt_hyp_44 i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 hc.le).mp hc
    have e : artinGaloisDef_404 M (M.gen X)⁻¹ i =
        (S.X i).K + S.matrixLinearDef_696 i - core_arithmetic_eq_lem_300 L (M.red i (c • X.D (M.z i))) := by
      unfold artinGaloisDef_404
      refine artin_galois_eq_lem_5222 _ _ fun P => ?_
      have h1 := hK.matrix_eq_lem_2122 (⟨i, P⟩ : S.CoreArithmeticNs3758) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.combinatorics_graph_lt_lem_382 _ 1 one_ne_zero] at h1
      have h2 := hK.matrix_eq_lem_2122 (⟨i, P⟩ : S.CoreArithmeticNs3758) _ _ (hg0 ⟨i, P⟩) (h_norm_lt_hyp_44 i)
      have h3 := hK.matrix_linear_eq_of_ideal_lem_72 (⟨i, P⟩ : S.CoreArithmeticNs3758) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.matrix_linear_eq_of_ideal_lem_72 (⟨i, P⟩ : S.CoreArithmeticNs3758) _ c hc
      have hrf : M.norm_le_lem_972 X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold ComplexAnalyticNs64.norm_le_lem_972
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.core_arithmetic_iff_lem_1046 (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := h_mem_hyp_4330.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.nat_deg_exists_lem (M.norm_le_lem_972 X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hn1 hsk.1] at h5
      have h_step_hyp_58204 : P.nat_deg_exists_lem (S.gen ⟨i, P⟩) = (S.X i).K P + S.matrixLinearDef_696 i P := hsk.2
      change M.idealIdealDef Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.nat_deg_exists_lem (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.idealIdealDef Ω ⟨i, P⟩ (X.D (M.z i)) = P.nat_deg_exists_lem (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        supp_eq_lem hC.val_fld_6160 hr0]
      omega
    unfold artinGaloisDef_464 MatrixLinearNs2202.d
    rw [e, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hC.val_fld_6542 L (S.K i) _ hr0, sub_zero]
  · have := coeff_ne_zero_of_val_lem i
    have e : (fun P : Place L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => h_step_hyp_7080 ⟨i, P⟩
    unfold artinGaloisDef_732
    rw [e]
    exact ciSup_const

theorem matrix_linear_exists_lem_400 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (hM : CoreArithmeticNs2878 b.1 M) (E : SchemesCurvesNs8 Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14) : ∃ G, AbsStruct16 M G ∧ log_height_le_lem_26 M G = E ∧
      artinGaloisDef_404 M G = M.push E ∧ (∀ i, artinGaloisDef_732 M G i = 1) ∧ ∀ β ∈ S.convexMeasureDef_14, G β = 1 := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hK := k.artin_galois_prop_lem_12 hB hM
  have hV := hM.toCoreArithmeticNs1792
  have matrix_linear_eq_lem_10524 := k.loc.coord L Ω F t hB X b S M hM
  have coeff_ne_zero_of_val_lem : ∀ i, Nonempty (Place L (S.K i)) := fun i => by
    have := hC.val_fld_5518 L (S.K i)
    infer_instance
  have h_lt_hyp_68 : ∀ β x, M.Over x β → x.nat_deg_exists_lem (computable_abs_exists_lem M β x) = 1 := fun β x hx => ((matrix_linear_eq_lem_10524 β).1 x hx).2
  have core_arithmetic_eq_zero_lem_46 : ∀ β x, M.Over x β → computable_abs_exists_lem M β x ≠ 0 := fun β x hx h => by
    have := h_lt_hyp_68 β x hx
    rw [h, Place.artin_galois_eq_zero_lem_4] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (computable_abs_exists_lem M β x) = 1 := fun β x hx => by
    unfold computable_abs_exists_lem
    rw [Valuation.map_sub_eq_of_lt_left, (matrix_linear_eq_lem_10524 β).2.2.1]
    rw [hV.ext, (matrix_linear_eq_lem_10524 β).2.2.1]
    exact ((matrix_linear_eq_lem_10524 β).1 x hx).1.1
  have h_step_hyp_39320 : ∀ β x, M.Over x β → M.idealIdealDef Ω β (computable_abs_exists_lem M β x) = 1 := fun β x hx => by
    rw [hK.matrix_linear_eq_of_ideal_lem_72 β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (matrix_linear_eq_lem_10524 β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((matrix_linear_eq_lem_10524 β).1 x hx).1.1
    unfold computable_abs_exists_lem
    rw [hV.core_arithmetic_eq_lem_7778 hp.le hc.le, (hV.core_arithmetic_eq_zero_lem_196 _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have h_ne_hyp_170 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.nat_deg_exists_lem (computable_abs_exists_lem M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((matrix_linear_eq_lem_10524 β).2.1 _ ((matrix_linear_eq_lem_10524 β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have h_step_hyp_30254 : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : computable_abs_exists_lem M β x = computable_abs_exists_lem M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold computable_abs_exists_lem
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr h_step_hyp_30254
    have hc0 := hC.val_fld_270 Ω F y _ h_step_hyp_30254
    rw [e, y.core_arithmetic_eq_lem_3168 hC (core_arithmetic_eq_zero_lem_46 β y hy) hc (by rw [h_lt_hyp_68 β y hy, hc0]; norm_num),
      h_lt_hyp_68 β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have polynomial_rings_eq_lem_496 : ∀ β, IsSuppProdMemPred M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (core_arithmetic_eq_zero_lem_46 β x (hmem β x hx))
  have hbv : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (IsSuppProdMemPred M E β) = 1 := fun β => by
    unfold IsSuppProdMemPred
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have h_mem_hyp_94 : ∀ β ∈ S.convexMeasureDef_14, IsSuppProdMemPred M E β = 1 := fun β hβ => by
    unfold IsSuppProdMemPred
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have h_step_hyp_17482 : ∀ β, IsSuppProdMemPred M E (S.matrix_linear_eq_lem_3368 β) = IsSuppProdMemPred M E β := fun β => by
    by_cases hn : β ∈ S.convexMeasureDef_14
    · rw [h_mem_hyp_94 β hn, h_mem_hyp_94 _ (S.artin_galois_ne_zero_lem_92.mpr hn)]
    · rw [S.core_arithmetic_iff_lem_156.mp hn]
  have h_step_hyp_30400 : ∀ y : Place Ω F, y.nat_deg_exists_lem (IsSuppProdMemPred M E (M.sp y)) = -E y := fun y => by
    unfold IsSuppProdMemPred
    rw [sum_prod_mem_lem_34 y.nat_deg_exists_lem (fun a a' ha ha' => hC.val_eq_lem_308 Ω F y a a' ha ha') (y.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308)
      _ _ _ fun x hx => core_arithmetic_eq_zero_lem_46 _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [h_lt_hyp_68 _ y (M.core_arithmetic_iff_lem_880 y), mul_one]
    · intro x hx hxy
      rw [h_ne_hyp_170 _ x y (hmem _ x hx) (M.core_arithmetic_iff_lem_880 y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have h_step_hyp_39734 : ∀ β : S.CoreArithmeticNs3758, M.idealIdealDef Ω β (IsSuppProdMemPred M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.idealIdealDef Ω β 1 = 0 := by simpa using hK.combinatorics_graph_lt_lem_382 β 1 one_ne_zero
    unfold IsSuppProdMemPred
    rw [sum_prod_mem_lem_34 (M.idealIdealDef Ω β) (hK.matrix_eq_lem_2122 β) h1 _ _ _ fun x hx => core_arithmetic_eq_zero_lem_46 _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [h_step_hyp_39320 β x (hmem β x hx), mul_one]
  refine ⟨IsSuppProdMemPred M E, ⟨polynomial_rings_eq_lem_496, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, h_mem_hyp_94⟩
  · rw [h_step_hyp_17482, div_self (polynomial_rings_eq_lem_496 β)]
    have := M.core_arithmetic_mem_lem_1034 hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [h_step_hyp_30400, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold log_height_le_lem_26
    exact artin_galois_eq_lem_5222 _ _ fun x => by rw [h_step_hyp_30400, neg_neg]
  · funext i
    unfold artinGaloisDef_404 ComplexAnalyticNs64.push
    congr 1
    funext P
    rw [h_step_hyp_39734, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := coeff_ne_zero_of_val_lem i
    unfold artinGaloisDef_732
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (IsSuppProdMemPred M E ⟨i, P⟩) = 1)).trans ciSup_const

end ArtinGaloisNs1614

theorem ArtinGaloisNs1614 : IsMatrixLinearEqPred1364 := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨ArtinGaloisNs1614.finrank_card_le_lem_54 k hB X hM, fun E hE => ArtinGaloisNs1614.matrix_linear_exists_lem_400 k hB X hM E hE⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
