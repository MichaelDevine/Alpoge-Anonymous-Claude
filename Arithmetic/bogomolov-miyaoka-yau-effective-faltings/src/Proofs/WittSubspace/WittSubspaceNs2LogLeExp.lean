import Proofs.WittSubspace.WittSubspaceNs2MvpolyPolyNe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

theorem log_le_of_exp_lem_42 {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have prop_fld_1538 : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' prop_fld_1538.ne', Real.log_exp]; ring

theorem witt_subspace_eq_lem_2680 : IsWittSubspaceEqPred1362 := by
  intro PolynomialRingsStruct220 ConvexMeasureStruct42 IsAbsExistsPred92 d s
  obtain ⟨CoreArithmeticNs2008, h_eq_hyp_7472, hCB⟩ := IsAbsExistsPred92 d s
  refine ⟨CoreArithmeticNs2008 + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, h_log_sum_mem_hyp_26, h_step_hyp_25010⟩ := hCB F hd b hP
  obtain ⟨P⟩ := PolynomialRingsStruct220.IsDisjointAbsPrimeEventuallyPred F
  obtain ⟨h_step_hyp_46982, h_step_hyp_20418⟩ := PolynomialRingsStruct220.sumDef_50 F P
  have h_le_hyp_11030 : 0 ≤ IsSumLtPred F := (PolynomialRingsStruct220.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, IsConvexMeasureExistsPred82⟩ :=
    (PolynomialRingsStruct220.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have h_eq_hyp_6258 : ∀ i, ArtinGaloisNs846 E (b i) := fun i => IsConvexMeasureExistsPred82 _ (by simp)
  have h_mem_hyp_1296 : ∀ i, ArtinGaloisNs846 E (u a i) := fun i => IsConvexMeasureExistsPred82 _ (by simp)
  obtain ⟨T, hT⟩ := PolynomialRingsStruct220.ext E
  obtain ⟨ConvexMeasureCalculusNs2⟩ := PolynomialRingsStruct220.below F E T hFE
  obtain ⟨-, h_step_hyp_40200, h_step_hyp_44638⟩ := PolynomialRingsStruct220.sum E T (Fin s) (u a) h_mem_hyp_1296
  obtain ⟨-, mvpoly_poly_exists_lem_212, h_step_hyp_59110⟩ := PolynomialRingsStruct220.sum E T (Fin s) b h_eq_hyp_6258
  simp only [Ext.matrix_linear_eq_lem_60] at h_step_hyp_44638 h_step_hyp_59110
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.matrix_linear_ne_zero_lem_412 l + (↑S : Set (FinitePlace F)).indicator val_iff_lem_8 l := ⟨_, fun l => rfl⟩
  have h_le_hyp_6830 : ∀ l, 0 ≤ P.matrix_linear_ne_zero_lem_412 l := by
    intro l
    have hp := P.prime l
    have h_step_hyp_43114 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_lt_hyp_1120 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_step_hyp_43114
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ h_lt_hyp_1120, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have h_le_hyp_6130 : ∀ l, 0 ≤ val_iff_lem_8 l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have h_ne_zero_hyp_34 : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (h_le_hyp_6830 l) (Set.indicator_nonneg (fun l _ => h_le_hyp_6130 l) l)
  have h_supp_eq_hyp_24 : (Function.support φ).Finite := by
    apply (h_step_hyp_46982.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have h_step_hyp_46744 : ∑ᶠ l, φ l ≤ IsSumLtPred F + CoreArithmeticNs2008 * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib h_step_hyp_46982
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have h_supp_eq_hyp_60 : (Function.support fun w => ConvexMeasureCalculusNs2.t w * φ (ConvexMeasureCalculusNs2.fin w)).Finite := by
    refine (h_supp_eq_hyp_24.preimage' fun l _ => ConvexMeasureCalculusNs2.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply log_le_of_exp_lem_42 _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + ConvexMeasureCalculusNs2.t w * φ (ConvexMeasureCalculusNs2.fin w) := by
    intro w
    set l := ConvexMeasureCalculusNs2.fin w with hl
    have core_arithmetic_eq_lem_1284 : 1 ≤ ConvexMeasureCalculusNs2.t w := ConvexMeasureCalculusNs2.pos w
    have h_step_hyp_28640 : WittSubspaceWeightNs2 (T.fin w) l := ⟨hT.fin w, ConvexMeasureCalculusNs2.t w, by linarith, ConvexMeasureCalculusNs2.mvpoly_poly_exists_lem_152 w⟩
    have hp := P.prime l
    have h_step_hyp_43114 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_lt_hyp_1120 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_step_hyp_43114
    have h_step_hyp_58058 : l (P.p l) < 1 := P.lt l
    have h_step_hyp_36288 : l (P.π l) = Real.exp (-val_iff_lem_8 l) := P.size l
    have nat_deg_lt_fld_2 : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [h_step_hyp_36288]; exact Real.exp_pos _)
    have h_sum_eq_zero_hyp : P.matrix_linear_ne_zero_lem_412 l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold WittSubspaceNs14.matrix_linear_ne_zero_lem_412
      rw [map_div₀, Real.log_div (by rw [h_step_hyp_36288]; exact (Real.exp_pos _).ne') h_lt_hyp_1120.ne']
    have h_step_hyp_34172 : T.fin w (P.p l : ArtinGaloisStruct462) = l (P.p l) ^ ConvexMeasureCalculusNs2.t w := by
      rw [← ConvexMeasureCalculusNs2.mvpoly_poly_exists_lem_152 w, up, map_natCast (algebraMap F ArtinGaloisStruct462)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have h_step_hyp_49306 : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have h_step_hyp_58354 : φ l = P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [h_step_hyp_58354]
      apply log_le_of_exp_lem_42 _ _ _
        (mul_nonneg (by linarith) (add_nonneg (h_le_hyp_6830 l) (h_le_hyp_6130 l)))
      intro i
      have h_coeff_eq_hyp_48 := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [h_step_hyp_34172]; exact Real.rpow_lt_one h_lt_hyp_1120.le h_step_hyp_58058 (by linarith))
      have hc := h_coeff_eq_hyp_48.coord a i
      rw [AbsoluteValue.map_mul, h_step_hyp_34172] at hc
      have h_eq_hyp_322 : Real.exp (ConvexMeasureCalculusNs2.t w * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l)) * l (P.p l) ^ ConvexMeasureCalculusNs2.t w = 1 := by
        rw [Real.rpow_def_of_pos h_lt_hyp_1120, ← Real.exp_add, h_sum_eq_zero_hyp, h_step_hyp_36288, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (ConvexMeasureCalculusNs2.t w * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l)) * (l (P.p l) ^ ConvexMeasureCalculusNs2.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, h_eq_hyp_322, one_mul]
        _ ≤ Real.exp (ConvexMeasureCalculusNs2.t w * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_step_hyp_49306 i) (Real.exp_pos _).le
    · have h_step_hyp_58354 : φ l = P.matrix_linear_ne_zero_lem_412 l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [h_step_hyp_58354]
      apply log_le_of_exp_lem_42 _ _ _ (mul_nonneg (by linarith) (h_le_hyp_6830 l))
      intro i
      have hU := ConvexMeasureStruct42 F P s r b u η (T.fin w) l hP hM h_step_hyp_28640 (h_step_hyp_25010 l hS (T.fin w) h_step_hyp_28640) a i
      rw [ConvexMeasureCalculusNs2.mvpoly_poly_exists_lem_152 w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero nat_deg_lt_fld_2 h_step_hyp_43114)
      have e2 : l (P.π l / P.p l) ^ ConvexMeasureCalculusNs2.t w = Real.exp (ConvexMeasureCalculusNs2.t w * P.matrix_linear_ne_zero_lem_412 l) := by
        rw [Real.rpow_def_of_pos hpos, WittSubspaceNs14.matrix_linear_ne_zero_lem_412, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (ConvexMeasureCalculusNs2.t w * P.matrix_linear_ne_zero_lem_412 l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have h_step_hyp_6248 : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have h_sum_hyp_260 : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h_step_hyp_6248]; ring
  have h_sum_hyp_158 : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, ConvexMeasureCalculusNs2.t w * φ (ConvexMeasureCalculusNs2.fin w) := by
    rw [← finsum_add_distrib mvpoly_poly_exists_lem_212 h_supp_eq_hyp_60]
    exact finsum_le_finsum h_step_hyp_40200 (Function.HasFiniteSupport.fun_add mvpoly_poly_exists_lem_212 h_supp_eq_hyp_60) hfin
  have hg0 : 0 ≤ ∑ᶠ w, ConvexMeasureCalculusNs2.t w * φ (ConvexMeasureCalculusNs2.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [ConvexMeasureCalculusNs2.pos w]) (h_ne_zero_hyp_34 _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have matrix_eq_lem_1888 := ConvexMeasureCalculusNs2.finrank_sum_eq_of_fin_place_lem φ h_supp_eq_hyp_24
  have h_eq_hyp_8414 := mul_le_mul_of_nonneg_left h_step_hyp_46744 hDE.le
  have hg1 : ∑ᶠ w, ConvexMeasureCalculusNs2.t w * φ (ConvexMeasureCalculusNs2.fin w) ≤ (finrank ℚ E : ℝ) * (IsSumLtPred F + CoreArithmeticNs2008 * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (IsSumLtPred F + CoreArithmeticNs2008 * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg h_eq_hyp_7472 h_le_hyp_11030]

end Arithmetic2.Parshin.WittSubspaceNs2
