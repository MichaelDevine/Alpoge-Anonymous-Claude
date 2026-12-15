module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564MvpolyPoly18
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem sum_ne_zero_of_abs_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => v * E.w.artinGaloisDef_1058 1 (X y) o))))
          (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => v * E.w.artinGaloisDef_1058 1 (X y) o))))
          (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨matrixDef_284, hR⟩ := card_ne_lem_26 hH κ
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := inj_card_exists_lem (L := L)
  refine ⟨matrixDef_284 + mvpoly_poly_coeff_le_lem_92 + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1
    hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30 v abs_sum_le_lem_246 hv1 h_step_hyp_46954
  have h_step_hyp_2238 : ∀ c' : ℕ, c' ≤ matrixDef_284 + mvpoly_poly_coeff_le_lem_92 + (k + 1) + 1 → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  have h_le_hyp_9648 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  obtain ⟨C, _, _, c₀, v₁, ul, combinatorics_graph_mem_of_abs_lem_2, h_step_hyp_49774, h_step_hyp_40406, h_step_hyp_23234, hinj, -, hneg, -, h_step_hyp_7268⟩ :=
    hC E (h_step_hyp_2238 mvpoly_poly_coeff_le_lem_92 (by omega)) τ τ rfl
  obtain ⟨C', _, _, h_step_hyp_55408, v₁', h_step_hyp_1582, h_step_hyp_46044, h_step_hyp_618, h_step_hyp_22202, h_sum_mem_hyp_120, h_inj_hyp_128, -, h_eventually_hyp_108, -, h_step_hyp_29524⟩ :=
    hC E (h_step_hyp_2238 mvpoly_poly_coeff_le_lem_92 (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_mem_hyp_2494 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_eq_hyp_5914 : ∀ (f : ArtinGaloisNs950 L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred f) (q z) :=
    fun f z hf => E.artin_galois_prop_lem_2568 f hf hm1 hmn h_mem_hyp_2948 (h_step_hyp_14174 z)
  have h_step_hyp_43136 : E.SchemesCurvesNs40 m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, h_step_hyp_32778, -, -, -, h_step_hyp_20990, hDF, -, -, -, h_step_hyp_24680, -⟩ :=
    hR E (h_step_hyp_2238 matrixDef_284 (by omega)) m i F (fun z => E.IsSubmoduleIffPred (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 h_mem_hyp_2948 hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_step_hyp_46168]) hQ h_ideal_hyp_46 hqz h_step_hyp_43136
      (fun z => h_eq_hyp_5914 _ z (hbF _ (hle z).1)) (by simp only [h_step_hyp_46168]; exact h_eq_hyp_5914 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_eq_hyp_5914 _ y (hbF (i + 1) hi)) matrix_eq_zero_lem_168 (by simp) combinatorics_graph_mem_of_abs_lem_2 h_step_hyp_40406 h_step_hyp_23234 hinj hneg h_step_hyp_7268
  obtain ⟨G, -, -, -, -, -, h_step_hyp_11264, -, -, -, h_step_hyp_12488, h_le_hyp_14450, -, -, -, h_step_hyp_13216, -⟩ :=
    hR E (h_step_hyp_2238 matrixDef_284 (by omega)) m j F' (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y Q q X τ' j₂ C' h_step_hyp_55408 h_step_hyp_1582 {τ' • v} hcard hm1
      h_mem_hyp_2948 hmn hxy hj₂ h_le_hyp_7938 (h_mem_hyp_2494 (j + 1) hj) (by simp only [htx]) (by simp only [h_step_hyp_46168]) hQ h_ideal_hyp_46 hqz h_step_hyp_43136
      (fun z => h_eq_hyp_5914 _ z (h_mem_hyp_2494 _ (hle z).2)) (by simp only [h_step_hyp_46168]; exact h_eq_hyp_5914 _ x (h_mem_hyp_2494 j (by omega)))
      (by simp only [htx]; exact h_eq_hyp_5914 _ y (h_mem_hyp_2494 (j + 1) hj)) matrix_eq_zero_lem_168 (by simp) h_step_hyp_46044 h_step_hyp_22202 h_sum_mem_hyp_120 h_inj_hyp_128 h_eventually_hyp_108 h_step_hyp_29524
  have diff_on_diff_exists_lem_8 : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (CoreArithmeticNs3364.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := le_trans h_le_hyp_9648 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (h_step_hyp_2238 (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have h_le_hyp_9790 : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ val_fld_5822
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_sum_hyp_8 : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_hyp_1880 : E.Z ^ (k + 1) ≤ E.sc.T := (h_step_hyp_2238 (k + 1) (by omega)).2.1
    have h_eq_hyp_32 : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have matrix_linear_eq_lem_8390 : 0 < E.Z ^ k := pow_pos h_diff_hyp k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ matrix_linear_eq_lem_8390]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := h_lt_hyp_1880
      _ ≤ E.sc.T ^ 9 := h_eq_hyp_32
  have h_step_hyp_48892 : D.artinGaloisDef_346 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_ne_zero_hyp_72 : G.artinGaloisDef_346 = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_ne_hyp_392 : ∀ v', D.MatrixLinearNs2022.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.prop_fld_2258 v'
    rw [← h, hDF, h_step_hyp_32778]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, h_step_hyp_42662, hx₁⟩ := h_step_hyp_24680 v h_step_hyp_46954
  have h1 := ArtinGaloisNs66.ArtinGaloisNs750.artin_galois_prop_of_log_lem_6 (D := D) v h_ne_hyp_392 (diff_on_diff_exists_lem_8 v h_step_hyp_46954) c₀
    (by rw [h_step_hyp_32778, h_step_hyp_20990, combinatorics_graph_mem_of_abs_lem_2, _root_.smul_zero, map_zero]; exact abs_sum_le_lem_246) V₁ hV₁ h_step_hyp_42662 _ hx₁
  obtain ⟨V₂, hV₂, h_eq_hyp_6436, hx₂⟩ := h_step_hyp_24680 (ul c₀) (h_step_hyp_7268 c₀)
  have h2 := ArtinGaloisNs66.ArtinGaloisNs750.artin_galois_prop_of_log_lem_6 (D := D) (ul c₀) (by rw [← h_step_hyp_20990]; exact D.off c₀)
    (diff_on_diff_exists_lem_8 _ (h_step_hyp_7268 c₀)) c₀ (by rw [h_step_hyp_20990]) V₂ hV₂ h_eq_hyp_6436 _ hx₂
  rw [combinatorics_graph_mem_of_abs_lem_2, (show (E.w.zmodDef_188 1 (X x) fun o => (0 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o) = X x by
    funext o j; simp [coreArithmeticDef_818, zmodDef_370]), Function.update_eq_self] at h2
  have h_ne_hyp_182 : ∀ v', G.MatrixLinearNs2022.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.prop_fld_2258 v'
    rw [← h, h_le_hyp_14450, h_step_hyp_11264]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, h_step_hyp_57102, hx₃⟩ := h_step_hyp_13216 v h_step_hyp_46954
  have h3 := ArtinGaloisNs66.ArtinGaloisNs750.artin_galois_prop_of_log_lem_6 (D := G) v h_ne_hyp_182 (diff_on_diff_exists_lem_8 v h_step_hyp_46954) v₁'
    (by rw [h_step_hyp_11264, h_step_hyp_12488, h_step_hyp_618, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ h_step_hyp_57102 _ hx₃
  obtain ⟨V₄, h_step_hyp_6500, h_step_hyp_8246, h_dvd_hyp_48⟩ := h_step_hyp_13216 (h_step_hyp_1582 v₁') (h_step_hyp_29524 v₁')
  have h4 := ArtinGaloisNs66.ArtinGaloisNs750.artin_galois_prop_of_log_lem_6 (D := G) (h_step_hyp_1582 v₁') (by rw [← h_step_hyp_12488]; exact G.off v₁')
    (diff_on_diff_exists_lem_8 _ (h_step_hyp_29524 v₁')) v₁' (by rw [h_step_hyp_12488]) V₄ h_step_hyp_6500 h_step_hyp_8246 _ h_dvd_hyp_48
  rw [h_step_hyp_618] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 c₀)) _
      _ ≤ D.artinGaloisDef_346 + D.artinGaloisDef_346 := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_step_hyp_48892]; exact h_sum_hyp_8
  · calc _ ≤ _ := dist_triangle _ (G.polynomialRingsDef_44.convex_measure_eq_lem_120 (G.IsConvexMeasureExistsPred2 v₁')) _
      _ ≤ G.artinGaloisDef_346 + G.artinGaloisDef_346 := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_ne_zero_hyp_72]; exact h_sum_hyp_8

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616

end
