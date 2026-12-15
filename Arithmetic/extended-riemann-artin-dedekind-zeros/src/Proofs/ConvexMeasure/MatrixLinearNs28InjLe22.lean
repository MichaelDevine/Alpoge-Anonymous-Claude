module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs792MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs206CardAbsZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

set_option maxHeartbeats 800000 in
theorem inj_le_lem_22 : ∃ C : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {κ m k N CoreArithmeticNs3984 N₁ : ℕ} [NeZero N]
    [NeZero CoreArithmeticNs3984] [NeZero N₁] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl val_fld_1420 : ℕ}
    {δ δ' o e S τ : ℝ}, ConvexMeasureNs1482.IsTendstoEqPred20 sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (convexMeasureDef_790 𝓔 N) → Function.Injective (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984) → h_step_hyp_36032.Nonempty →
    (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (R / ϖ) o) →
    (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)))) (R / ϖ) o) →
    (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) δ') →
    PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * CoreArithmeticNs3984 →
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) 1) (R₀ / ϖ) o →
    PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * k : ℝ≥0) id (matrix_linear_le_lem_562 h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)) o →
    ∀ ζ : ∀ α : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    Le (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)
      (ConvexMeasureNs1988.smul (5 * k : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) δ →
    Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * artinGaloisDef_72 τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N CoreArithmeticNs3984 N₁ _ _ _ 𝓔 h_step_hyp_36032 ϖ R R₀ i₀ kl val_fld_1420 δ δ' o e S τ hT artin_galois_eq_lem_8704 hϖ h_le_hyp_5734 hS hinj h_inj_hyp_134 coeff_ne_zero_of_val_lem h_step_hyp_39842 h_step_hyp_6550
    h_step_hyp_14432 prop_fld_1140 hδ he hle hM h_le_hyp_8702 hτ1 hτ hF h_eq_hyp_9768 ζ hζ hsup
  have h_irred_hyp : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) h_le_hyp_5734
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984)
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N)))
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k (injAbsDef_2 i)) id
        (convexMeasureDef_10 (w := w) k (injAbsDef_2 i) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)))) (4 * δ') := by
    intro i
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (hle _) _) ?_
    have hc : ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mvpolyPolyDef_574, injAbsDef_2] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc prop_fld_1140
  have h1 : Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R)
      (convexMeasureDef_876 ϖ R fun v => PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_1682 (PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) hϖ hL (fun i => h_step_hyp_39842 _) (fun i => h_step_hyp_6550 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → ConvexMeasureNs1988 w (MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) := fun i =>
    ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) k (injAbsDef_2 i) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)) with hz
  have h_lt_hyp_340 : ∀ i, ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k (injAbsDef_2 i)) id
      (convexMeasureDef_10 (w := w) k (injAbsDef_2 i) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) = PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [ConvexMeasureNs1096.convex_measure_eq_lem_7210]
    congr 1
    fin_cases i <;> simp [hρ, mvpolyPolyDef_574, absDef_550, injAbsDef_2]
  have hN1 := ArtinDedekindLSeries.CoreArithmeticNs32.convex_measure_prop_of_inj_lem_24 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) hϖ ρ z (fun i => h_step_hyp_14432 _)
    (fun i => by rw [← h_lt_hyp_340 i]; exact h_step_hyp_6550 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_lt_hyp_2168 : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have h_mem_hyp_2336 : (convexMeasureDef_876 ϖ R fun v => PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) =
      ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ i : ℝ≥0) id (z i)) := by
    show ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k (injAbsDef_2 i)) id (convexMeasureDef_10 (w := w) k (injAbsDef_2 i) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)))) = _
    simp only [h_lt_hyp_340]
  have h_step_hyp_7586 : MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R = ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R z) := rfl
  have h_step_hyp_40776 : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : PolynomialRingsNs52.MatrixLinearExpansionNs (convexMeasureDef_876 ϖ R fun v => PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 ((6 * (m - k) : ℕ) : ℝ≥0) id (MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := PolynomialRingsNs52.MatrixLinearExpansionNs.smul 3 hN1
    rw [ConvexMeasureNs1096.convex_measure_eq_lem_7210, h_step_hyp_40776, ← h_mem_hyp_2336, ← h_step_hyp_7586] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, h_finrank_le_hyp_74⟩ := hd
  have artin_galois_eq_lem_782 : m - k = d := by omega
  have h3 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.convex_measure_prop_lem_130 ((6 * (m - k) : ℕ) : ℝ≥0) id (MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)) o := by
    have := PolynomialRingsNs52.MatrixLinearExpansionNs.convex_measure_prop_lem_130 ((6 * (m - k) : ℕ) : ℝ≥0) id h_eq_hyp_9768
    rw [ConvexMeasureNs1096.convex_measure_eq_lem_4850] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [artin_galois_eq_lem_782, h_finrank_le_hyp_74]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_lt_hyp_908 : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) artin_galois_eq_lem_8704
    positivity
  have h_eq_hyp_4572 := ConvexMeasureNs1096.convex_measure_prop_lem_286 (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) h_lt_hyp_908 le_self_add
    (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)
  rw [add_tsub_cancel_left] at h_eq_hyp_4572
  have h_step_hyp_47996 := ConvexMeasureNs1096.convex_measure_eq_lem_3854
    (PolynomialRingsNs52.MatrixLinearExpansionNs.card_prop_lem_8 (5 * m : ℝ≥0) (ConvexMeasureNs1096.convex_measure_eq_lem_3854 h2 h3)) h_eq_hyp_4572
  have h4 : Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.convex_measure_prop_lem_130 ((m - k : ℕ) : ℝ≥0) id (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    PolynomialRingsNs52.convex_measure_prop_lem_1752 (PolynomialRingsNs52.convex_measure_prop_lem_1688 h1 (5 * m : ℝ≥0)) h_step_hyp_47996
  have hp : Le (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁)) (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0) : ConvexMeasureNs1988 w (MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984))
      (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0) : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ k → ZMod N₁)) 0 := by
    have := PolynomialRingsNs52.convex_measure_prop_of_inj_bij_lem hsup.1 ((m - k : ℕ) : ℝ≥0) (id : MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 → MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984)
      (id : (MatrixLinearNs1586 κ k → ZMod N₁) → (MatrixLinearNs1586 κ k → ZMod N₁)) (fun d a => zmodDef_64 a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← ConvexMeasureNs1096.convex_measure_eq_lem_3066, ← ConvexMeasureNs1096.convex_measure_eq_lem_3066] at this
    exact this
  have h5 : Le (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := N₁)) (PolynomialRingsNs52.convex_measure_prop_lem_130 ((m - k : ℕ) : ℝ≥0) id (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R))
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0))
        (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))) (0 + δ) := by
    have := PolynomialRingsNs52.convex_measure_prop_lem_6 (PolynomialRingsNs52.core_arithmetic_le_lem_86 hp hsup)
      (ConvexMeasureNs1988.smul ((4 * (m - k) : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
    rw [ConvexMeasureNs1096.convex_measure_eq_lem_1274,
      ← ConvexMeasureNs1096.convex_measure_eq_lem_426 ((m - k : ℕ) : ℝ≥0) (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [artin_galois_eq_lem_782, h_finrank_le_hyp_74]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_step_hyp_18700 : ∀ D : MatrixLinearNs1586 κ k → ZMod N₁, Function.Bijective fun a : MatrixLinearNs2330 𝓔 N => matrixZmodMatrixDef_6 (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (IsConvexMeasureLePred46 k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have h_eq_hyp_8490 := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [matrixZmodMatrixDef_6] at h_eq_hyp_8490 h2'
      exact Prod.ext h_eq_hyp_8490 (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [matrixZmodMatrixDef_6]
  haveI : Nonempty (MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) := ⟨(⟨coeff_ne_zero_of_val_lem.choose, coeff_ne_zero_of_val_lem.choose_spec⟩, 0)⟩
  have hw := ConvexMeasureNs206.zmod_eq_lem_316 (N := N) (N₁ := N₁) 𝓔 h_step_hyp_36032 hτ
  have hchain := PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 h4 h5 h_step_hyp_18700 h_le_hyp_8702 hτ1 (by convert hw) hM
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hchain ?_
  have matrix_linear_le_lem_506 : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have mvpoly_poly_eq_lem_1986 : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left h_le_hyp_5734 (by linarith)
  have polynomial_rings_eq_lem_4406 : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right h_lt_hyp_2168 ho.le
  rw [matrix_linear_le_lem_506]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, h_le_hyp_5734, ho, hs0, hδ, prop_fld_1140, he]

end ArtinDedekindLSeries.MatrixLinearNs28
