module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Abs154
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_35358 h_step_hyp_60250 h_step_hyp_42322 h_step_hyp_43462 h_step_hyp_33124 h_step_hyp_16284 h_step_hyp_18598 h_step_hyp_36820 : ℝ}

theorem abs_le_lem_1936 (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl sumDef_32 e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (sumDef_32 e S))
    simp only [sumDef_32, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem exp_le_lem_14 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ wittSubspaceDef_860 η m f s := by
  unfold wittSubspaceDef_860 AbelianHeightsNs136.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem exp_le_lem_110 (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : wittSubspaceDef_860 η m f s ≤ wittSubspaceDef_860 η m f s' := by
  unfold wittSubspaceDef_860 AbelianHeightsNs136.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem convex_measure_prop_lem_732 {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ h_eq_hyp_7248 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : ConvexMeasureStruct36 w sc h η m f e₀ A₀ D₀ R₀ h_eq_hyp_7248 ε₀)
    (H : ∃ st' : ConvexMeasureStruct36 w sc h η m f e A D R o ε, ∀ δ : ℝ,
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A₀ (convexMeasureDef_310 m f))) st.y lo Uc δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : ConvexMeasureStruct36 w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A₀ (convexMeasureDef_310 m f))) st.y lo Uc δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A' (convexMeasureDef_310 m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := witt_subspace_prop_lem_1006 st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ diff_on_diff_exists_lem_8 J
  exact hst' δ hδ Q hQ (fun α => ⟨(diff_on_diff_exists_lem_8 α).1, (diff_on_diff_exists_lem_8 α).2.trans hU⟩) J

theorem convex_measure_prop_lem_1674 (h_step_hyp_61474 : IsConvexMeasurePropPred32 w sc h η m f θ Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_18598)
    (h_step_hyp_3392 : IsConvexMeasurePropPred16 w sc h η m f h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_35358 h_step_hyp_60250 h_step_hyp_42322 h_step_hyp_43462 h_step_hyp_33124 h_step_hyp_16284 h_step_hyp_36820)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : absDef_198 G e L)
    (h_card_lt_hyp : ∀ α ≤ m, h_step_hyp_42744 + 1 ≤ e α ∧ ((L.foldl sumDef_32 e α : ℕ) : ℝ) + 2 ≤ h_step_hyp_34268) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((L.foldl sumDef_32 e s : ℕ) - e s : ℝ) +
        wittSubspaceDef_860 η m f m) + L.sum * combinatoricsGraphDef_198 + L.length * h_step_hyp_35358 ≤ h_step_hyp_60304)
    (hR : R + L.sum * IsMvpolyPolyTotDegEqZeroPred2 + L.length * h_step_hyp_60250 ≤ h_step_hyp_34208) (h_le_hyp_1724 : 0 ≤ o) (ho : o + L.sum * MatrixLinearNs1982 + L.length * h_step_hyp_42322 ≤ h_step_hyp_53202)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * h_step_hyp_25202 + L.length * h_step_hyp_43462 ≤ h_step_hyp_5682) (h_step_hyp_15468 : 0 ≤ combinatoricsGraphDef_198) (h_le_hyp_4222 : 0 ≤ h_step_hyp_35358)
    (h_step_hyp_8816 : 0 ≤ MatrixLinearNs1982) (h_le_hyp_12542 : 0 ≤ h_step_hyp_42322) (h_step_hyp_48708 : 0 ≤ h_step_hyp_25202) (h_le_hyp_5830 : 0 ≤ h_step_hyp_43462) (hKr : 0 ≤ IsMvpolyPolyTotDegEqZeroPred2) (h_le_hyp_1978 : 0 ≤ h_step_hyp_60250)
    (hUc : Uc ≤ U) (hU : h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 + h_step_hyp_36820 + (L.sum * h_step_hyp_50756 + L.length * h_step_hyp_33124) ≤ Uc) (hKu : 0 ≤ h_step_hyp_50756)
    (h_le_hyp_6884 : 0 ≤ h_step_hyp_33124) (h_le_hyp_10658 : 0 ≤ h_step_hyp_18598) (h_le_hyp_2152 : 0 ≤ h_step_hyp_36820) (st : ConvexMeasureStruct36 w sc h η m f e A D R o ε) :
    ∃ st' : ConvexMeasureStruct36 w sc h η m f (L.foldl sumDef_32 e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((L.foldl sumDef_32 e s : ℕ) - e s : ℝ) +
          L.sum * combinatoricsGraphDef_198 + L.length * h_step_hyp_35358)
        (R + L.sum * IsMvpolyPolyTotDegEqZeroPred2 + L.length * h_step_hyp_60250) (o + L.sum * MatrixLinearNs1982 + L.length * h_step_hyp_42322) (ε + L.sum * h_step_hyp_25202 + L.length * h_step_hyp_43462),
      ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st.y lo Uc δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 (A - 2 * L.sum * θ) (convexMeasureDef_310 m f))) st'.y lo
          (Uc - (L.sum * h_step_hyp_50756 + L.length * h_step_hyp_33124)) (δ + L.sum * h_step_hyp_26622 + L.length * h_step_hyp_16284) := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * wittSubspaceDef_860 η m f s := fun s => mul_nonneg hh (exp_le_lem_14 hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine convex_measure_prop_lem_732 (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have h_le_hyp_12380 : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((sumDef_32 e S s : ℕ) - e s : ℝ) = wittSubspaceDef_860 η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [sumDef_32]
      · intro b _ hb
        simp [sumDef_32, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * (((S :: L).foldl sumDef_32 e s : ℕ) - e s : ℝ) =
        wittSubspaceDef_860 η m f S + ∑ s ∈ Finset.range (m + 1),
          wittSubspaceDef_860 η m f s * ((L.foldl sumDef_32 (sumDef_32 e S) s : ℕ) - sumDef_32 e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        wittSubspaceDef_860 η m f s * ((L.foldl sumDef_32 (sumDef_32 e S) s : ℕ) - sumDef_32 e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (exp_le_lem_14 hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast abs_le_lem_1936 L (sumDef_32 e S) s
    have val_fld_6406 := mul_nonneg (mul_nonneg hh diff_on_diff_exists_lem_8) hT
    have hmono : h * wittSubspaceDef_860 η m f S * Real.log 2 ≤ h * wittSubspaceDef_860 η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_lem_110 hη.le hS.2) hh) diff_on_diff_exists_lem_8
    have h_eq_hyp_1070 := mul_nonneg (mul_nonneg hh diff_on_diff_exists_lem_8) (add_nonneg hT (exp_le_lem_14 (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have h_le_hyp_1048 : (0 : ℝ) ≤ L.sum := by positivity
    have h_le_hyp_606 : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg h_le_hyp_1048 h_step_hyp_15468
    have h2 := mul_nonneg h_le_hyp_606 h_le_hyp_4222
    have h3 := mul_nonneg h_le_hyp_1048 hKr
    have h4 := mul_nonneg h_le_hyp_606 h_le_hyp_1978
    have h5 := mul_nonneg h_le_hyp_1048 h_step_hyp_8816
    have core_arithmetic_eq_lem_23628 := mul_nonneg h_le_hyp_606 h_le_hyp_12542
    have h7 := mul_nonneg h_le_hyp_1048 h_step_hyp_48708
    have h_dvd_hyp_98 := mul_nonneg h_le_hyp_606 h_le_hyp_5830
    have h_eq_hyp_32 := mul_nonneg hS0 h_step_hyp_15468
    have h_step_hyp_48100 := mul_nonneg hS0 h_step_hyp_8816
    have h_le_hyp_4630 := mul_nonneg h_le_hyp_1048 hKu
    have h_step_hyp_41014 := mul_nonneg h_le_hyp_606 h_le_hyp_6884
    have h13 := mul_nonneg (mul_nonneg h_le_hyp_1048 hθ) zero_le_two
    have h_step_hyp_27294 := mul_nonneg hS0 hKr
    have h_norm_lt_hyp_10 := mul_nonneg hS0 h_step_hyp_48708
    have h_norm_lt_hyp_22 := mul_nonneg hS0 hKu
    have h_step_hyp_20798 := hW S
    have h_eq_hyp_3150 := mul_nonneg h_step_hyp_20798 diff_on_diff_exists_lem_8
    have h_step_hyp_146 := mul_nonneg (mul_nonneg A.coe_nonneg h_step_hyp_20798) diff_on_diff_exists_lem_8
    have h_eq_hyp_76 : (A : ℝ) * (h * wittSubspaceDef_860 η m f S * Real.log 2) ≤ 1 * (h * wittSubspaceDef_860 η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) h_eq_hyp_3150
    have val_fld_2332 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have h_le_hyp_11458 : ∀ α ≤ m, h_step_hyp_42744 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_hyp_34268 := by
      intro α hα
      refine ⟨(h_card_lt_hyp α hα).1, le_trans ?_ (h_card_lt_hyp α hα).2⟩
      have : e α ≤ (S :: L).foldl sumDef_32 e α := abs_le_lem_1936 _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl sumDef_32 e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨artin_galois_exists_lem_102, h_step_hyp_32506⟩ := convex_measure_prop_lem_736 h_step_hyp_61474 h_step_hyp_3392 hh hη.le he0 hS.1 hS.2 val_fld_2332 h_le_hyp_11458 hAC hA1 hD0 (by linarith)
      (by linarith) h_le_hyp_1724 (by linarith) hε0 (by linarith) h_step_hyp_8816 h_step_hyp_48708 h_step_hyp_15468 h_le_hyp_4222 hKr h_le_hyp_1978 h_le_hyp_12542 hUc (by linarith) hKu h_le_hyp_6884 h_le_hyp_10658 h_le_hyp_2152 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h_step_hyp_56554 : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨schemes_curves_mem_lem_344, h_step_hyp_13738⟩ := ih (e := sumDef_32 e S) (A := A - 2 * S * θ) (Uc := Uc - S * h_step_hyp_50756 - h_step_hyp_33124) (he0 := le_trans he0 (by exact_mod_cast abs_le_lem_1936 [S] e 0)) (hL := h_le_hyp_12380) (hV := hV')
      (h_card_lt_hyp := fun α hα => ⟨le_trans (h_le_hyp_11458 α hα).1 (by exact_mod_cast abs_le_lem_1936 [S] e α),
        (h_card_lt_hyp α hα).2⟩)
      (hA := by rw [h_step_hyp_56554]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (h_le_hyp_1724 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := artin_galois_exists_lem_102)
    refine convex_measure_prop_lem_732 (g := fun δ => δ + S * h_step_hyp_26622 + h_step_hyp_16284 + L.sum * h_step_hyp_26622 + L.length * h_step_hyp_16284) st
      ⟨schemes_curves_mem_lem_344, fun δ hδ => h_step_hyp_13738 (δ + S * h_step_hyp_26622 + h_step_hyp_16284) (h_step_hyp_32506 δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end ArtinDedekindLSeries.TensorLiouvilleNs168
