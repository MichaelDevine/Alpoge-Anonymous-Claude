import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs68

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem artin_galois_eq_lem_9830 {i : S.ι} {β : S.CoreArithmeticNs3758} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem artin_galois_eq_lem_1976 (hV : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) {i : S.ι} {β : S.CoreArithmeticNs3758}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.zmod_le_lem_74 i _ _ ((artin_galois_eq_lem_9830 h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [MatrixLinearNs232 Ω F]

theorem comp (hC : LinearRecurrenceNs64) (hsk : CoreArithmeticStruct422) (hM : IsModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.matrix_linear_eq_lem_3368 β).1 (M.gen X β * X.D (M.z (S.matrix_linear_eq_lem_3368 β).1)) = 1 ∧
      β.2.nat_deg_exists_lem (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.CoreArithmeticNs3758, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.suppSumProdDef 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : Place L (S.K i), (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 →
      M.v (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 (g * X.D (M.z (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1)) = 1 := by
  have hV := hM.toCoreArithmeticNs1792
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.matrixLinearDef_696 i).deg_ne_lem := rfl
  have loc : ∀ P : Place L (S.K i), ∃ a ∈ M.CoreArithmeticNs16 ⟨i, P⟩,
      M.v (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.suppSumProdDef 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (artin_galois_eq_lem_9830 e1 g).trans_le (hg1 i)
    have h_ne_zero_hyp_298 : M.v (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (artin_galois_eq_lem_9830 e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.CoreArithmeticNs16 ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le h_ne_zero_hyp_298 h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have h_step_hyp_26672 : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.zmod_iff_lem_40 ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [h_step_hyp_26672]
      exact artin_galois_eq_lem_1976 hV e1 (hg1 i)
  have hρ : ∀ P : Place L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.nat_deg_exists_lem (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.matrixLinearDef_696 i) P := by
    intro P
    obtain ⟨e1, -, matrix_linear_eq_lem_9940⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 e1.le).1 e1
    refine ⟨h0, ?_⟩
    have h_sum_hyp_146 : P.nat_deg_exists_lem (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := matrix_linear_eq_lem_9940
    have s1' : P.nat_deg_exists_lem (S.gen ⟨i, P⟩) = (S.X i).K P + S.matrixLinearDef_696 i P := s1
    rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 h0 s0] at h_sum_hyp_146
    rw [Finsupp.add_apply]
    omega
  have h_step_hyp_30152 : ∀ P : Place L (S.K i), ((S.X i).K + S.matrixLinearDef_696 i) P ≤ P.nat_deg_exists_lem (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, IsSumExistsPred28, hm⟩ := loc P
    obtain ⟨h0, h_step_hyp_1722⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.val_eq_lem_308 L (S.K i) P _ _ ha0 h0, h_step_hyp_1722]
    have := (P.matrix_linear_iff_lem_570 ha0).1 IsSumExistsPred28
    omega
  have h_finrank_le_hyp_46 : ∀ D : SchemesCurvesNs8 L (S.K i), (∀ P, -(D P) ≤ P.nat_deg_exists_lem (M.red i (g * X.D (M.z i)))) → 0 ≤ D.deg_ne_lem := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ matrixDef_200 L D :=
      (hC.val_fld_2362 L (S.K i) D _).2 fun P => (P.matrix_linear_iff_lem_570 hr0).2 (hD P)
    rw [hC.val_fld_1184 L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := h_finrank_le_hyp_46 (-((S.X i).K + S.matrixLinearDef_696 i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact h_step_hyp_30152 P
    rw [SchemesCurvesNs8.matrix_linear_eq_lem_5160, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, IsSumExistsPred28, hm⟩ := loc P
    obtain ⟨h0, h_step_hyp_1722⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.nat_deg_exists_lem (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.matrixLinearDef_696 i) P := by
      refine le_antisymm ?_ (h_step_hyp_30152 P)
      by_contra hgt
      have h := h_finrank_le_hyp_46 (-((S.X i).K + S.matrixLinearDef_696 i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := h_step_hyp_30152 Q
          omega
      have h1 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 L (S.K i)) = 1 := by
        simp [SchemesCurvesNs8.deg_ne_lem]
      rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.matrix_linear_eq_lem_5160, ← hdi, h1] at h
      have := hd i
      omega
    have h_abs_le_hyp_136 : P.nat_deg_exists_lem (M.red i a) = 0 := by
      rw [← hm, hC.val_eq_lem_308 L (S.K i) P _ _ ha0 h0, h_step_hyp_1722] at hex
      omega
    have zmodDef_48 : P.val (M.red i a) ≠ 0 := (P.core_arithmetic_iff_lem_16 hC ha0 IsSumExistsPred28).2 h_abs_le_hyp_136
    have h_eq_hyp_3362 := hM.combinatorics_graph_eq_lem_5750 hb ha
    have hj0 : M.red (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply zmodDef_48
      rw [h] at h_eq_hyp_3362
      exact h_eq_hyp_3362.trans (((S.matrix_linear_eq_lem_3368 ⟨i, P⟩).2.matrix_linear_iff_lem_4 hC (Place.matrix_linear_le_lem_2294 _ 0)).2
        (Place.matrix_linear_le_lem_2294 _ 1))
    have h_eq_zero_hyp_56 : M.v (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 a = 1 := (hV.core_arithmetic_iff_lem_1046 ha.2.2).2 hj0
    rw [← artin_galois_eq_lem_9830 (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_eq_zero_hyp_56]; exact hlt), h_eq_zero_hyp_56]

theorem ideal_exists_of_prime_lem (hC : LinearRecurrenceNs64) (hsk : CoreArithmeticStruct422) (hM : IsModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.matrix_linear_eq_lem_3368 β).1 (M.gen X β * X.D (M.z (S.matrix_linear_eq_lem_3368 β).1)) = 1 ∧
      β.2.nat_deg_exists_lem (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.ComplexAnalyticNs122) (IsPolyCoeffNatDegLePred6 : ∑ i, S.d i = 2 * (genus Ω F : ℤ) - 2)
    (hg : 2 ≤ genus Ω F) {f : F}
    (hf : ∀ β : S.CoreArithmeticNs3758, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.suppSumProdDef 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have h_eq_hyp_6070 : 1 < b c := hc ▸ lt_of_lt_of_le hlt (matrix_linear_eq_zero_lem_1390 i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans h_eq_hyp_6070).ne'
  have h_step_hyp_11082 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [h_step_hyp_11082, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact matrix_linear_eq_zero_lem_1390 j (Finset.mem_univ _)
  have h_norm_le_hyp_164 : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [h_step_hyp_11082, hc, inv_mul_cancel₀ hbc]
  have h_step_hyp_47216 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ h_eq_hyp_6070
  have hH : ∀ β : S.CoreArithmeticNs3758, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.suppSumProdDef 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact h_step_hyp_47216 _ _ h1
    · rw [mul_div_assoc]
      exact h_step_hyp_47216 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (y.artin_galois_eq_lem_1500 hC.val_fld_270 c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, h_norm_le_hyp_164⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.core_arithmetic_iff_lem_156.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end ArtinGaloisNs68

theorem artin_galois_eq_zero_lem_94 : IsCoreArithmeticEqPred48 := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.matrix_linear_eq_lem_3368 β).1 (M.gen X β * X.D (M.z (S.matrix_linear_eq_lem_3368 β).1)) = 1 ∧
      β.2.nat_deg_exists_lem (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := (K.form.forms L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [ComplexAnalyticNs64.val_le_lem_110, ComplexAnalyticNs64.norm_le_lem_972, zpow_neg_one, div_inv_eq_mul] at e1 e2 matrix_linear_eq_lem_9940
    exact ⟨e1, e2, matrix_linear_eq_lem_9940⟩
  have hm := ArtinGaloisNs68.ideal_exists_of_prime_lem K.polynomial_rings_mem_of_has_deriv_deriv_lem K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (ArtinGaloisNs68.artin_galois_eq_lem_9830 (hF β).1 f).trans_le (hm β.1)

end Arithmetic2.Parshin.ArtinGaloisNs2
