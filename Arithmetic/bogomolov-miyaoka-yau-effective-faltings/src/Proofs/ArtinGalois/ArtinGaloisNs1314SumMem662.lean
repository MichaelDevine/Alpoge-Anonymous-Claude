import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.ArtinGalois.ArtinGaloisNs2SubmoduleLe

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs732

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem sum_mem_lem_662 {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → Place Ω F → ℝ) (n : ℤ) (q : F) :
    matrixLinearDef_392 X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, matrixLinearDef_392 X (f β) n q := by
  unfold matrixLinearDef_392
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem artin_galois_eq_lem_2718 (X : Frame Ω F) (c : ℝ) (f : Place Ω F → ℝ) (n : ℤ) (q : F) :
    matrixLinearDef_392 X (fun y => c * f y) n q = c * matrixLinearDef_392 X f n q := by
  unfold matrixLinearDef_392
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end ArtinGaloisNs732

theorem artin_galois_eq_lem_6220 : IsArtinGaloisEqPred1028 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, artin_galois_eq_lem_9628, -⟩ := hd.core_arithmetic_eq_lem_15082
  have hpre := hP.model.pre
  have hR := o.abs_exists_lem_148.rings L Ω F t hB E.X b S M hpre
  have hC := o.val_fld_116 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have matrix_linear_eq_lem_10524 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.val_fld_974 L Ω F t hB E.X b S M hpre
  have matrix_linear_le_lem_796 := o.abs_exists_lem_148.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_step_hyp_15468, -⟩, -⟩ := o.abs_exists_lem_148.val_fld_6154 L Ω F t hB E.X b S M hpre
  have h_step_hyp_30938 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have h_step_hyp_59702 : ∀ y β, M.Over y β → y.nat_deg_exists_lem (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (matrix_linear_le_lem_796 _ hK0).1 y β hy
    rw [h_step_hyp_15468] at this
    simp only [Pi.inv_apply] at this
    linarith
  have h_step_hyp_12042 : ∀ y β, M.Over y β → y.nat_deg_exists_lem (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (matrix_linear_le_lem_796 _ hG.complex_analytic_eq_lem_98).1 y β hy
    rw [hG.matrix_eq_of_mvpoly_poly_lem_14] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have h_mem_hyp_1246 : ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, -a ∈ M.CoreArithmeticNs16 β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have h_step_hyp_21898 : ∀ β, (-1 : F) ∈ M.CoreArithmeticNs16 β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have h_mem_hyp_2184 : ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, a ∈ IsArtinGaloisIffPred16 M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.mvpolyPolySuppDef β := fun β hβ => ((matrix_linear_eq_lem_10524 β).2.2.2 (hP.sub hβ)).1.le
  have coreArithmeticDef_2740 : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → β ∈ S.convexMeasureDef_14 := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.prop_fld_1118] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → matrixDef_400 M P β = M.par β ∧ matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) = M.par (S.matrix_linear_eq_lem_3368 β) := by
    intro β h
    have h' : S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P := by rw [S.prop_fld_1118]; exact h.symm
    exact ⟨by simp [matrixDef_400, h], by simp only [matrixDef_400, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) → matrixDef_400 M P β = 1 := fun β h => by simp [matrixDef_400, h]
  have h_step_hyp_960 : ∀ β (w₀ : Ω), M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F w₀ → M.mvpolyPolySuppDef β = matrixLinearDef_900 (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (matrix_linear_eq_lem_10524 (S.matrix_linear_eq_lem_3368 β)).2.2.1
    have h2 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) * M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [ComplexAnalyticNs64.mvpolyPolySuppDef, h2]
  have coreArithmeticDef_1500 : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P →
      (IsArtinGaloisIffPred16 M β).valuation (M.par (S.matrix_linear_eq_lem_3368 β)) ≤ (IsArtinGaloisIffPred16 M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (coreArithmeticDef_2740 β h)
    have h1 := (matrix_linear_eq_lem_10524 β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [val_le_lem_4 _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.core_arithmetic_eq_zero_lem_196 β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have h_ne_zero_hyp_1448 : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (coreArithmeticDef_2740 β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have h_mem_hyp_1286 : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → ArtinGaloisNs1958 M P β (IsArtinGaloisIffPred16 M β) := by
    intro β h
    refine ⟨h_mem_hyp_2184 β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← val_le_lem_4 _ (h_ne_zero_hyp_1448 β h)]
    exact coreArithmeticDef_1500 β h
  have h_step_hyp_49160 : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) → mvpoly_poly_ideal_mem_lem_34 d V = V.valuation (G β) :=
    fun β V hV => (artin_galois_eq_lem_9628 V).trans (hd₀.size β V hV)
  have h_le_hyp_916 : ∀ β β', β' ∈ ({β} : Finset S.CoreArithmeticNs3758) ∨ S.matrix_linear_eq_lem_3368 β' ∈ ({β} : Finset S.CoreArithmeticNs3758) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.matrix_linear_eq_lem_3368]
  have h_step_hyp_31076 : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.CoreArithmeticNs3758) ∨ S.matrix_linear_eq_lem_3368 β' ∈ ({β} : Finset S.CoreArithmeticNs3758) → β' ∈ P ∨ S.matrix_linear_eq_lem_3368 β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.CoreArithmeticNs3758) ⊆ S.convexMeasureDef_14 := fun β hβ => by
    simpa using hP.sub hβ
  have IsConvexMeasureExistsPred82 := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.CoreArithmeticNs3758 → Place Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.CoreArithmeticNs3758) with M.Over y β', M.mvpolyPolySuppDef β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.mvpolyPolySuppDef β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have h_step_hyp_57016 : ∀ (m : ℤ) (q : F) (a : S.CoreArithmeticNs3758 → ℝ), (∀ β ∈ P, matrixLinearDef_392 E.X (μ₁ β) m q ≤ a β) →
      matrixLinearDef_392 E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.mvpolyPolySuppDef β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, ArtinGaloisNs732.sum_mem_lem_662]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [ArtinGaloisNs732.artin_galois_eq_lem_2718]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → IsArtinGaloisIffPred16 M β ∈ (P ∪ P.image S.matrix_linear_eq_lem_3368).image (IsArtinGaloisIffPred16 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.matrix_linear_eq_lem_3368 β, h, S.prop_fld_1118 β⟩)
  have artin_galois_exists_lem_838 : ∀ β ∈ P, (k β : ℝ) * M.mvpolyPolySuppDef β = N * matrixLinearDef_900 (b.1 ω) := by
    intro β hβ
    have h := congrArg matrixLinearDef_900 (hk.pow β hβ).2
    simp only [matrixLinearDef_900, NNReal.coe_pow, Real.log_pow, ComplexAnalyticNs64.mvpolyPolySuppDef] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.mvpolyPolySuppDef β) = (N : ℝ) ^ 2 * (matrixLinearDef_900 (b.1 ω) ^ 2 / M.mvpolyPolySuppDef β) := by
    intro β hβ
    by_cases hl : M.mvpolyPolySuppDef β = 0
    · have h0 : (N : ℝ) * matrixLinearDef_900 (b.1 ω) = 0 := by rw [← artin_galois_exists_lem_838 β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.mvpolyPolySuppDef β) = ((k β : ℝ) * M.mvpolyPolySuppDef β) ^ 2 / M.mvpolyPolySuppDef β := by field_simp
        _ = _ := by rw [artin_galois_exists_lem_838 β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.mvpolyPolySuppDef β / 2, (P ∪ P.image S.matrix_linear_eq_lem_3368).image (IsArtinGaloisIffPred16 M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_step_hyp_29564
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.CoreArithmeticNs16 β₀, a ∈ V := fun a ha =>
      (h_step_hyp_29564 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have h_eq_hyp_4800 : ∀ a ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β₀), a ∈ V := fun a ha => hO a (M.artin_galois_iff_lem_772 β₀ ▸ ha)
    obtain ⟨β', h_step_hyp_52040, h_le_hyp_8720, h_mem_hyp_1504⟩ : ∃ β', (∀ a ∈ M.CoreArithmeticNs16 β', a ∈ V) ∧ ArtinGaloisNs1958 M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β₀) / matrixDef_400 M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.matrix_linear_eq_lem_3368 β₀, h_eq_hyp_4800, ⟨h_eq_hyp_4800, ?_⟩, Or.inr (S.prop_fld_1118 β₀).symm⟩
        rw [inv_div] at h
        rwa [S.prop_fld_1118]
    have hsuv := h_step_hyp_49160 β' V h_step_hyp_52040
    have h_le_hyp_3326 := hd.top β' V h_le_hyp_8720
    have h_step_hyp_57022 : absDef_436 t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V h_step_hyp_52040).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (h_step_hyp_30938 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ matrixLinearDef_900 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.mvpolyPolySuppDef β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (matrixDef_400 M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, h_le_hyp_3326, h_step_hyp_57022, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (matrixDef_400 M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.matrix_linear_eq_lem_3368 β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (coreArithmeticDef_2740 β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : matrixLinearDef_900 (b.1 w₀) = 2 * matrixLinearDef_900 (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [matrixLinearDef_900, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have h_step_hyp_2814 : matrixLinearDef_900 (b.1 (c₁ ^ k β')) = k β' * matrixLinearDef_900 (b.1 c₁) := by
          simp only [map_pow, matrixLinearDef_900, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, h_step_hyp_38350, hw1, schemes_curves_mem_lem_272⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.matrix_linear_eq_lem_3368 β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, h_mem_hyp_1504, hw, rfl⟩
          · refine ⟨S.matrix_linear_eq_lem_3368 β', h, ?_, by rw [S.prop_fld_1118, mul_comm]; exact hw, hk.matrix_linear_eq_lem_3368 β'⟩
            rcases h_mem_hyp_1504 with e | e
            · exact Or.inr (by rw [S.prop_fld_1118]; exact e)
            · exact Or.inl e
        have hl := h_step_hyp_960 β₁ w₀ hw1
        calc matrixLinearDef_900 (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.mvpolyPolySuppDef β₁ / 2 := by rw [h_step_hyp_2814, hl, hlg, schemes_curves_mem_lem_272]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.mvpolyPolySuppDef  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, h_step_hyp_38350⟩)
      · have hp0 := h_ne_zero_hyp_1448 β' h
        have hle : V.valuation (M.par (S.matrix_linear_eq_lem_3368 β')) ≤ V.valuation (M.par β') := by
          have h2 := h_le_hyp_8720.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (val_le_lem_4 _ hp0).2 h2
        have witt_subspace_prop_of_mvpoly_poly_lem_138 : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [val_le_lem_4 _ hp0]
          apply ArtinGaloisNs1198.schemes_curves_mem_lem_190
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.matrix_linear_eq_lem_3368 β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← val_le_lem_4 _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' witt_subspace_prop_of_mvpoly_poly_lem_138 _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, matrixLinearDef_900, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq polynomial_rings_eq_lem_1442 hqV
    refine (h_step_hyp_57016 ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.mvpolyPolySuppDef β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := IsConvexMeasureExistsPred82 β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) polynomial_rings_eq_lem_1442
      fun β' h => by
        have h' := h_step_hyp_31076 β hβ β' h
        have h_eq_hyp_8004 := (hg1 β' (coreArithmeticDef_2740 β' h')).1
        refine ⟨mul_ne_zero (hG.complex_analytic_eq_lem_98.ne β') (inv_ne_zero (h_step_hyp_30938 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [h_eq_hyp_8004, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_step_hyp_30938 β'))]
          exact h_mem_hyp_1246 β' _ (hG.complex_analytic_eq_lem_98.matrix_linear_eq_lem_3368 β')
        · rw [o.k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 Ω F y _ _ (hG.complex_analytic_eq_lem_98.ne β') (inv_ne_zero (h_step_hyp_30938 β')), h_step_hyp_12042 y β' hy, h_step_hyp_59702 y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (h_mem_hyp_1286 β' h'), (hxx β' h').1, h_le_hyp_916 β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq polynomial_rings_eq_lem_1442 hqV
    refine (h_step_hyp_57016 (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := IsConvexMeasureExistsPred82 β hβ (n : ℤ) 0 q G hq polynomial_rings_eq_lem_1442 fun β' h =>
      have h' := h_step_hyp_31076 β hβ β' h
      ⟨hG.complex_analytic_eq_lem_98.ne β', hG.complex_analytic_eq_lem_98.matrix_linear_eq_lem_3368 β', fun y hy => h_step_hyp_12042 y β' hy, by
        rw [hqV _ (hmem β' h'), h_step_hyp_49160 β' _ (h_mem_hyp_2184 β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq polynomial_rings_eq_lem_1442 hqV
    refine (h_step_hyp_57016 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with h_step_hyp_60652
    have val_fld_2864 : T ≠ 0 := by
      rw [h_step_hyp_60652]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := IsConvexMeasureExistsPred82 β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq polynomial_rings_eq_lem_1442 fun β' h => by
      have h' := h_step_hyp_31076 β hβ β' h
      have h_eq_hyp_8004 := (hg1 β' (coreArithmeticDef_2740 β' h')).1
      have h_log_le_hyp_390 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 val_fld_2864
      refine ⟨mul_ne_zero h_log_le_hyp_390 (pow_ne_zero _ (inv_ne_zero (h_step_hyp_30938 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_eq_hyp_8004, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero h_log_le_hyp_390 (pow_ne_zero _ (inv_ne_zero (h_step_hyp_30938 β'))))]
        exact h_step_hyp_21898 β'
      · have hm := o.k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 Ω F y
        have hi := inv_ne_zero (h_step_hyp_30938 β')
        rw [pow_succ, pow_two, hm _ _ h_log_le_hyp_390 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 Ω F y T val_fld_2864, h_step_hyp_59702 y β' hy]
        ring
      · set V := IsArtinGaloisIffPred16 M β'
        have h_val_lt_hyp_40 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [h_step_hyp_60652]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_val_lt_hyp_40, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_step_hyp_30938 β')))]
        exact hC β' V (h_mem_hyp_2184 β')
    simpa [μ₁] using this

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
