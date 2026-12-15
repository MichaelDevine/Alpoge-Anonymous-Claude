import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_prop_lem_134 (hR : IsCoreArithmeticLePred192) (h_eq_hyp_1778 : IsPrimeAbsZmodEqZeroPred2) (IsConvexMeasureExistsPred82 : IsZmodEqZeroPred4) (val_fld_3716 : IsCoreArithmeticLePred384) (hD : IsCoreArithmeticLePred52)
    (h_step_hyp_17242 : IsPrimeLePred46) (h5 : CoreArithmeticStruct434) (h_mem_hyp_672 : AbsStruct108) (hE : IsAbsLePred102) : IsCoreArithmeticEqPred1470 := by
  intro F hF T s m hT hτ artin_galois_eq_lem_8704 hA hε hN hmN J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have hH : MatrixLinearNs104 T s m := ⟨hT, hτ, artin_galois_eq_lem_8704, hA, hε, hN, hmN⟩
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) matrix_eq_zero_lem_168
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, h_step_hyp_36240⟩ := hF T s m hT hτ artin_galois_eq_lem_8704 hA hε hN hmN J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have h_lt_hyp_600 : 0 < J := h_step_hyp_17242 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_hyp_36240 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, h_step_hyp_26672⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, fun y' hy' => ?_⟩
  have h0 := IsConvexMeasureExistsPred82 T _ J q y e p y' hT hV hy'
  have hrd := h_eq_hyp_1778 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_hyp_26672 y' hy')
  have core_arithmetic_prop_of_abs_lem_6 := hD T _ J q y e hT h_lt_hyp_600 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_eq_hyp_6812 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := val_fld_3716 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨val_fld_5594, hC⟩ := h5 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_le_lem_480⟩ := hrd r hr
  have ht := h_mem_hyp_672 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_le_lem_480 h_eq_hyp_6812
  have he := hE T.k m _ r.γ s.N hk artin_galois_eq_lem_8704 hmN val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  exact ht.trans (add_le_add le_rfl he)

theorem core_arithmetic_prop_lem_2564 (h_step_hyp_62540 : IsCoreArithmeticLePred350) (h1b : IsCoreArithmeticMemPred44) (h_step_hyp_34306 : IsCoreArithmeticEqPred1758) (h2b : IsCoreArithmeticEqPred684) (h_step_hyp_60864 : IsCoreArithmeticEqPred1948) (h_step_hyp_43548 : IsCoreArithmeticLePred336)
    (h_step_hyp_2120 : IsCoreArithmeticLePred138) (h2f : IsCoreArithmeticLePred200) (h3a : IsCoreArithmeticLePred50) (h_step_hyp_14808 : IsCoreArithmeticEqPred1464) (h_step_hyp_50878 : IsCoreArithmeticEqPred2226) (h_step_hyp_2602 : IsCoreArithmeticEqPred2842) (h_step_hyp_45880 : IsCoreArithmeticEqPred2746) (h_step_hyp_2706 : IsPrimeZmodEqZeroPred)
    (h_step_hyp_40356 : IsZmodEqZeroPred4) (h_step_hyp_23150 : IsCoreArithmeticEqPred380) (h_step_hyp_21606 : AbsStruct56) (h_step_hyp_37586 : IsCoreArithmeticEqPred2516) (h_step_hyp_20266 : AbsStruct108) (h_step_hyp_47866 : IsAbsLePred102)
    (val_fld_3716 : IsCoreArithmeticLePred384) (hD : IsCoreArithmeticLePred52) (h_step_hyp_17242 : IsPrimeLePred46) (h5 : CoreArithmeticStruct434) : IsCoreArithmeticEqPred1470 :=
  have h_eq_hyp_1614 := h_step_hyp_14808 h3a
  have h_eq_hyp_4186 := h_step_hyp_50878 h_eq_hyp_1614 h_step_hyp_34306 h_step_hyp_60864 h2b h_step_hyp_62540 h1b val_fld_3716
  have hPl := h_step_hyp_2602 h_eq_hyp_1614 h_eq_hyp_4186 h2b h_step_hyp_60864 h_step_hyp_62540 h1b val_fld_3716 h2f
  have h_eq_hyp_8942 := h_step_hyp_23150 h_step_hyp_62540 h2b h_step_hyp_60864 h1b val_fld_3716
  core_arithmetic_prop_lem_134 (h_step_hyp_45880 hPl h3a h2b h_step_hyp_60864 h_step_hyp_62540 h_step_hyp_43548 h_step_hyp_2120 h1b val_fld_3716 h2f) (h_step_hyp_37586 h_step_hyp_2706 h_eq_hyp_8942 h_step_hyp_21606) h_step_hyp_40356 val_fld_3716 hD h_step_hyp_17242 h5 h_step_hyp_20266 h_step_hyp_47866

end Arithmetic2.E.CoreArithmeticNs2322
