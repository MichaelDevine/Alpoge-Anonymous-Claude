import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2104
import Proofs.PolynomialRings.CoreArithmeticNs128CoreArithmeticLt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.MatrixLinearNs1664
open PlacedTensorLiouville PlacedTensorLiouville.Heights MvPolynomial E E.CoreArithmeticNs3364
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

open ConstantFamily in
theorem prime_zmod_le_of_card_lem {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (coeff_ne_zero_of_val_lem : Nonempty ι)
    (h_lin_indep_not_hyp : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : MatrixLinearNs1650.CoreArithmeticNs3364, s.A ≤ comparisonConstant b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
      (E : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) → comparisonConstant b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant b n k * G.zmodDef_352 s ζ E σ ∧ ∀ x x' : MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
        x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → absDef_456 x + absDef_456 x' ≤ k →
        |ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y x) (G.zmodDef_250 s ζ E σ y x') - G.zmodDef_352 s ζ E σ * IsConvexMeasureLePred102 p dep (s.N * σ) y x x'| ≤
          1 / k * G.zmodDef_352 s ζ E σ := by
  have h_step_hyp_26392 : ConvexMeasureStruct126 := convex_measure_prop_lem_764 abs_subset_lem_38 card_exists_lem_76 convex_measure_eq_lem_2478 convex_measure_eq_lem_5518 convex_measure_eq_lem_6050 convex_measure_le_lem_850 convex_measure_eq_lem_7256 convex_measure_eq_lem_5222 convex_measure_le_lem_1952 matrix_linear_eq_lem_13392 matrix_linear_eq_lem_4752 matrix_linear_eq_lem_3888
  have hnum : IsConvexMeasureLePred96 := core_arithmetic_le_lem_494 core_arithmetic_eq_lem_24524
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (h_lin_indep_not_hyp l).1 (h_lin_indep_not_hyp l).2
  haveI : Nonempty (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩
  have hb1 : 1 ≤ absDef dep := Fintype.card_pos
  have h_le_hyp_774 : absDef dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have h_step_hyp_30152 : ∀ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep, MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨hε0, prop_fld_734, h_step_hyp_28202, h_le_hyp_14570⟩ := core_arithmetic_eq_lem_24524.2 (absDef dep) k hk
  obtain ⟨val_fld_5594, -⟩ := core_arithmetic_eq_lem_24524.1 (absDef dep) hb1
  obtain ⟨-, hN, hAF, h_step_hyp_31844, h_le_hyp_18⟩ := hnum (absDef dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) := (hnum (absDef dep) n k hb1 hn1 hk).1
  obtain ⟨hA, core_arithmetic_eq_lem_15176, par⟩ := convex_measure_eq_lem_3410 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) (MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep) n
    (coreArithmeticDef_2348 (absDef dep) k) hε0 h_step_hyp_28202 hn1 h_step_hyp_30152
  have core := convex_measure_eq_lem_5806 G.convex_measure_eq_lem_5864 dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hk (coreArithmeticDef_2894 (absDef dep)) (coreArithmeticDef_2348 (absDef dep) k) hε0 val_fld_5594 (h_step_hyp_26392 dep) prop_fld_734 h_step_hyp_28202 h_le_hyp_14570
    (logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (sqrtDef_12 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (coreArithmeticDef_2326 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) hA core_arithmetic_eq_lem_15176 par
  have hmono : (comparisonConstant (absDef dep) n k : ℝ) ≤ comparisonConstant b n k := by
    exact_mod_cast core_arithmetic_eq_zero_lem_218 _ _ _ _ _ _ h_le_hyp_774 le_rfl le_rfl
  refine ⟨⟨logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k), coreArithmeticDef_2348 (absDef dep) k, hA, hε0⟩, hAF.trans hmono, prop_fld_734, ?_, ?_, ?_⟩
  · show coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant b n k : ℝ) * (coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_le_hyp_18.trans hmono).trans hσ
    obtain ⟨hl, h_sum_hyp_72⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_sum_hyp_72⟩
    calc (1 : ℝ) ≤ comparisonConstant (absDef dep) n k * (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) / 2) := h_step_hyp_31844
      _ ≤ comparisonConstant b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open CoreArithmeticNs2322 in
theorem witt_subspace_le_lem_1042 : IsCoreArithmeticEqPred2650 := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := (core_arithmetic_lt_lem_844 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := prime_zmod_le_of_card_lem T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ := core_arithmetic_lt_lem_844 T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have hJ1 : ((CoreArithmeticNs128.coreArithmeticDef_1198 T.n (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_hyp_27176 : Arithmetic2.artinGaloisDef M ≤ ((2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ := CoreArithmeticNs128.polynomial_rings_prop_lem_1928 ⟨hT, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩ h_lt_hyp_1466
    (CoreArithmeticNs128.polynomial_rings_prop_lem_548 hL ⟨hT, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩ le_rfl hJ1) M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, hR⟩ := hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_diff_on_diff_hyp_34⟩ :=
    core_arithmetic_lt_lem_570 T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, s.N * σ, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, fun y' hy' => ?_⟩
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ σ E y' h_step_hyp_10822 hU h_diff_on_diff_hyp_34 h_le_hyp_3124
  have h_step_hyp_53930 := hR y' hy'
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_eq_lem_2314 T _ J q y e hT h_lt_hyp_600 hV
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_le_lem_3812 T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have h_lt_hyp_936 : 0 < G.zmodDef_352 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℝ) * G.zmodDef_352 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have ht := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19132 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodDef_352 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => ⟨h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.1 (by have := (matrix_linear_eq_lem_8968 f hf).2.2.2.1; rw [h_step_hyp_46938]; omega),
      h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.2.2 (by rw [h_step_hyp_46938]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_hyp_53930 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

end Arithmetic2.MatrixLinearNs1664
