module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2196ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2196ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2196CardLe50

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field
open AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440 ArtinDedekindLSeries.ArtinGaloisNs2196

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev ArtinGaloisStruct138 {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def IsArtinGaloisEqPred1138 {ι : Type} (q : ι → ℕ) (x y : ι) : ArtinGaloisStruct138 x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance h_step_hyp_27170 {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : ArtinGaloisStruct138 x y ⊕ Unit) :
    NeZero (IsArtinGaloisEqPred1138 q x y γ) := by
  cases γ <;> simp only [IsArtinGaloisEqPred1138, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def IsArtinGaloisExistsPred22 {ι : Type} [DecidableEq ι] (a : ι → ConvexMeasureNs884 L) (x y : ι) : ι → ConvexMeasureNs884 L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem card_ne_lem_26 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → ArtinGaloisNs950 L) (a : ι → ConvexMeasureNs884 L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.CoreArithmeticNs2718 →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.IsSubmoduleIffPred (F (i₀ + 1)) → a y = E.IsSubmoduleIffPred (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.SchemesCurvesNs40 m 0 Q →
      (∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) → E.ArtinGaloisNs1154 m (a y) (q x) → E.ArtinGaloisNs1154 m (a x) (q y) → E.IsArtinGaloisPropPred54 X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : ArtinGaloisNs66.ArtinGaloisNs750 E.w (CoreArithmeticNs3364.depth E.sc m) E.g E.matrixDef_284 (ArtinGaloisStruct138 x y) (∀ z : ArtinGaloisStruct138 x y, convexMeasureDef_696 E.w.D (q z.1))
          (convexMeasureDef_696 E.w.D (q y)) (q x) (IsArtinGaloisEqPred1138 q x y) C E.S,
        D.MatrixLinearNs2022.X = X x ∧ D.Y = X y ∧ D.MatrixLinearNs2022.T₀ = (fun o (z : ArtinGaloisStruct138 x y) => X z.1 o) ∧ D.MatrixLinearNs2022.T₁ = X y ∧
        D.MatrixLinearNs2022.MatrixLinearNs298 = E.g.β ∧ D.MatrixLinearNs2022.τ = τ ∧ D.lo = E.expDef_24 j₁ ∧ D.hi = E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.sumDef_244 = sumDef_566 m (E.IsSubmoduleIffPred (F (i₀ + 1))) ∧
        D.sumDef_106 = sumDef_566 m (E.IsSubmoduleIffPred (F i₀)) ∧
        D.mvpolyPolyProdDef_8 = sumDef_566 m (a x) + ∑ z : ArtinGaloisStruct138 x y, sumDef_566 m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.MatrixLinearExpansionNs u (E.artinGaloisDef_332 a q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)))) ∧
        D.IsFinrankCoeffNatDegExistsPred (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, h_lt_hyp_570⟩ := ArtinDedekindLSeries.ArtinGaloisNs66.card_le_lem_882 hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E h_step_hyp_2238 ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 h_mem_hyp_2948 hmn hxy hj hF h_eq_hyp_1120 hax hay h_lt_hyp_2086 h_ideal_hyp_46
    hqz h_step_hyp_57970 h_eq_hyp_5914 h_step_hyp_61760 hfxy matrix_eq_zero_lem_168 hFs combinatorics_graph_mem_of_abs_lem_2 h_step_hyp_40406 h_step_hyp_23234 hinj hneg h_step_hyp_7268
  obtain ⟨hcR, hZc, -⟩ := h_step_hyp_2238
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_card_le_hyp_64 : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ val_fld_588 hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using h_card_le_hyp_64 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (card_le_lem_50 E).trans hZT
  have h_step_hyp_27180 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (h_card_le_hyp_64 κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (card_le_lem_50 E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := h_card_le_hyp_64 _ (by omega)
  have hn' : (CoreArithmeticNs3364.depth E.sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  have h_eq_hyp_5988 : E.w.ArtinGaloisNs1530 E.matrixDef_284 (CoreArithmeticNs3364.depth E.sc m) E.g := E.exp_eventually_lem_18
  have h_eq_hyp_2912 : 2 ≤ E.matrixDef_284 := by omega
  have h_le_hyp_14756 : c₂ ≤ E.matrixDef_284 := by omega
  have h_le_hyp_2972 : 1 ≤ E.g.β := (one_le_pow₀ val_fld_5822).trans E.exp_eventually_lem_18.1.2.2.2.1
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_le_hyp_10894 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := E.exp_eventually_lem_18.1.2.2.2.2.1
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := (one_le_pow₀ h_le_hyp_5008).trans h_le_hyp_10894
  have h_le_hyp_814 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.prop_fld_1228
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold SchemesCurvesNs564.Υ SchemesCurvesNs564.P; push_cast; rfl
    rw [hc]
    nlinarith
  have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := h_le_hyp_3136.trans h_le_hyp_814
  have h_step_hyp_57772 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ (E.Υ : ℝ) ^ 2 := h_le_hyp_10894.trans (h_le_hyp_814.trans (by nlinarith))
  have h_mem_hyp_2608 := artin_galois_le_lem_2418 E
  have h_le_hyp_8602 : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ Q :=
    (mul_le_mul_of_nonneg_left h_step_hyp_57772 (pow_nonneg h_mem_hyp_2608 _)).trans h_step_hyp_57970.1
  have h_step_hyp_4534 : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, h_ideal_hyp_46]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_le_hyp_11730)
    · rw [hqz z hz]
  have log_height_finrank_log_le_lem_8 : ∀ z, (CoreArithmeticNs3364.depth E.sc m).Y ^ (CoreArithmeticNs3364.depth E.sc m).n * (E.g.β * (CoreArithmeticNs3364.depth E.sc m).T) ^ E.matrixDef_284 ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (CoreArithmeticNs3364.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨h_le_hyp_8602.trans (h_step_hyp_4534 z), (h_eq_hyp_5914 z).2.2.2.2.2⟩
  have h_le_hyp_6136 : E.sc.T ^ E.matrixDef_284 ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_hyp_2972) _).trans h_step_hyp_57772
  have hN : (q y : ℝ) * (CoreArithmeticNs3364.depth E.sc m).T ^ E.matrixDef_284 ≤ q x := by
    rw [hqz y hxy.symm, h_ideal_hyp_46]; push_cast
    exact mul_le_mul_of_nonneg_left h_le_hyp_6136 (Nat.cast_nonneg _)
  have h_mem_hyp_1824 : ∀ z, ConvexMeasureNs884.ArtinGaloisNs2186 E.g (CoreArithmeticNs3364.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (h_eq_hyp_5914 z).2.2.2.1
  have h_step_hyp_49542 : ∀ j : ℕ, E.g.β ≤ E.expDef_24 j := artin_galois_le_lem_3608 E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact artin_galois_le_lem_266 E hj hF k μ
  have val_fld_2332 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (CoreArithmeticNs3364.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := artin_galois_mem_lem_282 E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self h_ne_zero_hyp_1696.le (one_le_pow₀ val_fld_5822), (h_step_hyp_49542 j₁).trans (exp_le_lem_632 E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact artin_galois_eq_lem_2786 E hF h
  have h_card_le_hyp_378 : (Fintype.card (ArtinGaloisStruct256 E.w q x y) : ℝ) ≤ Real.exp (CoreArithmeticNs3364.depth E.sc m).T :=
    exp_card_le_lem_12 E h_step_hyp_57970 hqz hι (h_card_le_hyp_64 _ (by omega))
  have h_card_hyp_108 : (Fintype.card (convexMeasureDef_696 E.w.D (q y)) : ℝ) ≤ Real.exp (CoreArithmeticNs3364.depth E.sc m).T :=
    exp_card_le_of_log_lem_4 (h_eq_hyp_5914 y).2.2.2.2.2
  let MatrixLinearNs2022 := cardDef_88 E.w (CoreArithmeticNs3364.depth E.sc m) E.g E.matrixDef_284 q X x y hxy a τ E.g.β h_eq_hyp_5988 h_eq_hyp_2912 hcard h_mem_hyp_1824 le_rfl
    (le_mul_of_one_le_right h_ne_zero_hyp_1696.le (one_le_pow₀ val_fld_5822)) hint val_fld_2332 heq matrix_eq_zero_lem_168 h_card_le_hyp_378 h_card_hyp_108 log_height_finrank_log_le_lem_8 hN
  have h_le_hyp_15048 : 0 < E.expDef_24 j₁ := by linarith [h_step_hyp_49542 j₁]
  have h_exp_hyp_76 : E.expDef_24 j₁ ≤ E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 :=
    le_mul_of_one_le_right h_le_hyp_15048.le (Real.one_le_exp (artin_galois_le_lem_1438 E).1.le)
  have hhi : E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 ≤ E.g.β * (CoreArithmeticNs3364.depth E.sc m).T ^ 2 := sum_le_lem_802 E hj hZT
  have h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 (E.expDef_24 j₁) (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact exp_le_lem_632 E (artin_galois_mem_lem_282 E hj hF h).1
  have val_fld_1540 : (2 : ℝ) ≤ Fintype.card C := by
    have val_fld_5610 : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have h_eq_hyp_4880 : E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 / E.expDef_24 j₁ ≤
      Fintype.card C * (1 - 1 / (CoreArithmeticNs3364.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ h_le_hyp_15048.ne']
    exact exp_le_lem_356 E val_fld_1540
  have h_le_hyp_6894 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have h_le_hyp_11184 : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := by
      have h_le_hyp_404 := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have h_dvd_hyp_98 : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul h_dvd_hyp_98 hb h_ne_zero_hyp_1696.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
    rw [hqz y hxy.symm, h_ideal_hyp_46]; push_cast
    exact mul_le_mul_of_nonneg_left (h_le_hyp_11184.trans h_step_hyp_57772) (Nat.cast_nonneg _)
  obtain ⟨D, h_step_hyp_14716, hDF, h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_25100, h_step_hyp_20990⟩ := h_lt_hyp_570 E.matrixDef_284 h_le_hyp_14756 E.w (CoreArithmeticNs3364.depth E.sc m) E.g h_eq_hyp_5988
    (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 E.w q x y) (convexMeasureDef_696 E.w.D (q y)) (q x) (coreArithmeticDef_1582 q x y) MatrixLinearNs2022 Fs hFs E.cp E.p E.S
    (E.expDef_24 j₁) (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610) (h_step_hyp_49542 j₁) h_exp_hyp_76 hhi h_le_hyp_860 C h_eq_hyp_4880 c₀ ul combinatorics_graph_mem_of_abs_lem_2 h_step_hyp_40406 h_step_hyp_23234 hinj
    hneg h_step_hyp_7268
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_25100, h_step_hyp_20990, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_hyp_14716]; rfl
  · show D.MatrixLinearNs2022.U (.inr ()) = X y
    rw [h_step_hyp_14716]; rfl
  · rw [h_step_hyp_14716]; rfl
  · rw [h_step_hyp_14716]; rfl
  · rw [h_step_hyp_14716]; rfl
  · rw [h_step_hyp_14716]; rfl
  · unfold ArtinGaloisNs66.ArtinGaloisNs750.sumDef_244
    rw [h_step_hyp_14716, hn', ← hax]
    rfl
  · unfold ArtinGaloisNs66.ArtinGaloisNs750.sumDef_106
    rw [h_step_hyp_14716, hn', ← hay]
    rfl
  · unfold ArtinGaloisNs66.ArtinGaloisNs750.mvpolyPolyProdDef_8 ArtinGaloisNs66.ArtinGaloisNs750.sumDef_244
    rw [h_step_hyp_14716, hn']
    rfl
  · intro u hu
    have hU := convex_measure_eq_lem_4406 E matrix_eq_zero_lem_168 hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.artinGaloisDef_1058 1 (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o), hUx.1.comp (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1)), ?_, ?_⟩
    · rw [h_step_hyp_14716]
      exact artin_galois_ne_of_card_lem_2 E matrix_eq_zero_lem_168 hxy u hu hd h_le_hyp_6894
    · have h1 := artin_galois_eq_of_card_lem_4 E a q _ h_step_hyp_27180 h_eq_hyp_5914 hU
      have h2 := artin_galois_eq_lem_9896 E hm1 hmn hxy a (fun z => (h_eq_hyp_5914 z).2.2.2.1) h1
      have hV : (fun α : Option (CoreArithmeticNs706 x y ⊕ Unit) =>
          α.elim (E.w.artinGaloisDef_1058 1 (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)) fun γ => E.w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) =
          fun β => E.w.artinGaloisDef_1058 1 (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o)
            (IsCoreArithmeticExistsPred320 x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [IsCoreArithmeticExistsPred320]
        · simp [IsCoreArithmeticExistsPred320, MatrixLinearNs2022, cardDef_88, IsAbsPropPred16, Function.update_of_ne γ.2.1]
        · cases u'; simp [IsCoreArithmeticExistsPred320, MatrixLinearNs2022, cardDef_88, IsAbsPropPred16, Function.update_of_ne hxy.symm]
      rw [h_step_hyp_14716]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold ArtinGaloisNs66.ArtinGaloisNs750.IsFinrankCoeffNatDegExistsPred
    rw [h_step_hyp_14716]
    have h_step_hyp_10744 : ∀ z, E.ArtinGaloisNs1154 m (IsArtinGaloisExistsPred22 a x y z) (q z) := by
      intro z
      unfold IsArtinGaloisExistsPred22
      split_ifs with hzx hzy
      · rw [hzx]; exact h_step_hyp_61760
      · rw [hzy]; exact hfxy
      · exact h_eq_hyp_5914 z
    have h_det_hyp_82 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_prop_lem_1966 E.w X matrix_eq_zero_lem_168 z
    have h1 := artin_galois_eq_of_card_lem_4 E (IsArtinGaloisExistsPred22 a x y) q X h_step_hyp_27180 h_step_hyp_10744 h_det_hyp_82
    have h2 := artin_galois_eq_lem_9896 E hm1 hmn hxy (IsArtinGaloisExistsPred22 a x y) (fun z => (h_step_hyp_10744 z).2.2.2.1) h1
    have ha : MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, MatrixLinearNs2022.τ) (some (.inr ()), MatrixLinearNs2022.τ) =
        fun i => IsArtinGaloisExistsPred22 a x y (IsCoreArithmeticExistsPred320 x y hxy i.1) i.2 := by
      funext p
      exact artin_galois_eq_lem_4838 a hxy τ heq p
    have hV : MatrixLinearNs2022.V = fun β => E.w.artinGaloisDef_1058 1 (X (IsCoreArithmeticExistsPred320 x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end ArtinDedekindLSeries.SchemesCurvesNs564

end
