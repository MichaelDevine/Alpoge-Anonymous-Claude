module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1012

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem sum_exists_lem_120 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  have e : {o : towerBound | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem card_le_lem_754 (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem convex_measure_le_of_zmod_lem_60 {N N₁ : ℕ} [NeZero N] {ξ : towerBound → ZMod N} (hξ : MatrixLinearNs1134 ξ) :
    card_abs_prod_le_lem (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [convex_measure_eq_lem_1192 hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast card_le_lem_754 N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem core_arithmetic_le_lem_4334 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le val_fld_5822 ha

theorem card_le_lem_908 {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (prop_fld_1586 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_2042 : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact prop_fld_1586) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) h_le_hyp_6660
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem combinatorics_graph_le_lem_30 {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * artinGaloisDef_72 τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_norm_lt_hyp_22 : 16 ≤ T ^ (1 / 4 : ℝ) := core_arithmetic_le_lem_4334 hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (core_arithmetic_le_lem_4334 hT (by norm_num))
  clear hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add val_fld_2864]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul val_fld_2864.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one val_fld_2864.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have core_arithmetic_eq_lem_23628 : artinGaloisDef_72 τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold artinGaloisDef_72
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have matrix_linear_eq_lem_662 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), matrix_linear_eq_lem_662, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul val_fld_2864.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
  have h_dvd_hyp_98 : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem convex_measure_prop_of_zmod_lem_260 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : MatrixLinearNs2330 𝓔 N) (d : MatrixLinearNs1586 κ m → ZMod N₁) (b : MatrixLinearNs796 (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    convexMeasureDef_326 1 b (zmodDef_64 x d) = IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have core_arithmetic_eq_lem_15176 : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, core_arithmetic_eq_lem_15176, Nat.mod_eq_of_lt (by omega)]
  simp only [convexMeasureDef_326, zmodDef_64, IsZmodZmodEqPred20, convexMeasureDef_790, hsum]
  push_cast
  ring

theorem log_abs_le_of_inj_lem_22 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)) (B' : towerBound → MatrixLinearNs796 (κ := κ) Q),
      MatrixLinearNs1134 (fun o => (X₀ o, D o, B' o)) →
      dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
        ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 _ IsMatrixLinearNePred4 _ _ Q _ _ h_step_hyp_55370 J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hc : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by simp [MatrixLinearNs1586]
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact card_le_lem_908 hS.core_arithmetic_le_lem_686 hS.val_fld_5624 hS.prop_fld_800 hS.r_le hS.prop_fld_538
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) with h_step_hyp_43226
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h_step_hyp_55370 α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have h_le_hyp_1952 : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * ((N₁ : ℝ) / N) with h_step_hyp_22742
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h_eq_hyp_7502 : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ val_fld_4070, inv_mul_eq_div, le_div_iff₀ (pow_pos val_fld_2864 10)]
    exact hN₁
  have h_le_hyp_8702 : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have core_arithmetic_eq_lem_2660 : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard h_eq_hyp_7502 (by positivity) matrix_linear_exists_lem_1318
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := core_arithmetic_eq_lem_2660
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos val_fld_2864 2) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  have absDef_164 := ConvexMeasureNs1482.card_eq_of_log_lem_6 hT hcard (Q := fun α : MatrixLinearNs1586 κ m => Q α.2)
    (fun α => by linarith [h_step_hyp_55370 α.2]) J (S := S) le_rfl
  have hξ : ∀ α : MatrixLinearNs1586 κ m, MatrixLinearNs1134 (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ hU
    have h2 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h1
    have h3 := PolynomialRingsNs52.convex_measure_eq_lem_5558
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piSplitAt α fun _ : MatrixLinearNs1586 κ m => ZMod N)) _ h2
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h3
  have h_inj_hyp_16 : Function.Injective fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q =>
      (p.1, p.2.1, convexMeasureDef_326 1 p.2.2 (zmodDef_64 p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [convexMeasureDef_326] using congrFun h3 α
    rw [hb]
  have h_inj_hyp_214 : Function.Injective fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q =>
      (p.1, p.2.1, IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [IsZmodZmodEqPred20, convexMeasureDef_326] using congrFun h3 α
    rw [hb]
  have val_fld_4958 : MatrixLinearNs1134 (fun o => convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o))) := by
    have h1 := PolynomialRingsNs52.convex_measure_eq_lem_5558
      (matrix_linear_eq_of_bij_lem (Finite.injective_iff_bijective.mp h_inj_hyp_16)) _ hU
    have h2 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h1
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h2
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (fun o =>
      IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := PolynomialRingsNs52.convex_measure_eq_lem_5558
      (matrix_linear_eq_of_bij_lem (Finite.injective_iff_bijective.mp h_inj_hyp_214)) _ hU
    have h2 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h1
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ h2
  have himp : ∀ o, convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o)) ≠
      IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o) →
      ∃ α : MatrixLinearNs1586 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (convex_measure_prop_of_zmod_lem_260 (X₀ o) (D o) (B' o) hc)
  have hpr : card_abs_prod_le_lem (fun o => convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o)) ≠
      IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ card_abs_prod_le_lem (fun o => ∃ α : MatrixLinearNs1586 κ m, N ≤ ((X₀ o).2 α).val + N₁) := artin_galois_le_lem_270 himp
      _ ≤ ∑ α : MatrixLinearNs1586 κ m, card_abs_prod_le_lem (fun o => N ≤ ((X₀ o).2 α).val + N₁) := sum_exists_lem_120 _
      _ ≤ ∑ _α : MatrixLinearNs1586 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => convex_measure_le_of_zmod_lem_60 (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := absDef_164 _ _ val_fld_4958 polynomial_rings_le_lem_644 τ h_le_hyp_8702 hτ1 hpr
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (combinatorics_graph_le_lem_30 hT.1 hcard h_le_hyp_8702 hτ2 hS0 hST)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1012
