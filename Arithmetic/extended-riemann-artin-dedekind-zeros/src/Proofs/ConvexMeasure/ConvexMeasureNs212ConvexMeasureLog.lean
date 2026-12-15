module

public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs28LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs946HelpersIdealPrimeEq
public import Proofs.ConvexMeasure.ConvexMeasureNs946ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs946LogLe360
public import Proofs.ConvexMeasure.ConvexMeasureNs946ConvexMeasure318
public import Proofs.ConvexMeasure.ConvexMeasureNs946ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_lem_36 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {κ m k d Q q' i₀ kl val_fld_1420 : ℕ} [NeZero Q]
    [NeZero q'] (abs_exists_lem_270 : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + val_fld_1420 ≤ g.K) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_card_lt_hyp : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_hyp_532 : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q) (hsq : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (absDef_558 g i₀ kl val_fld_1420 m d α.2))
    (ζ₂ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc q' (IsSumZmodLePred g i₀ kl val_fld_1420 β))
    (ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (absDef_558 g i₀ kl val_fld_1420 m (d + 1) α.2))
    (h₁ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) (h₂ : ∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₂ β)) (h : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (zmodZmodDef_92 (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988))
        (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ₂ β).toConvexMeasureNs1988))))
      (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (5 * m * (ConvexMeasureNs1482.tendstoDef sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have artin_galois_eq_lem_8704 : k ≤ m := by omega
  obtain ⟨h_le_hyp_9244, ha, hb⟩ := ConvexMeasureNs946.convex_measure_le_lem_3842 abs_exists_lem_270
  obtain ⟨h_step_hyp_49408, h_ideal_eq_hyp_18, he0⟩ := ConvexMeasureNs946.convex_measure_le_lem_2384 hT
  have key := ConvexMeasureNs946.convex_measure_prop_of_zmod_lem_204 (w := w) (Q := Q) (q' := q') artin_galois_eq_lem_8704 (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (convexMeasureDef_508 m k) (1 - convexMeasureDef_508 m k) ha hb
    (F := fun α => (ζ₁ α).toConvexMeasureNs1988) (H := fun α => (ζ α).toConvexMeasureNs1988) (G := fun β => (ζ₂ β).toConvexMeasureNs1988)
    (e := fun _ => ConvexMeasureNs1482.tendstoDef sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' h_eq_hyp_4346
    have artin_galois_le_lem_3434 : ((ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, det_eq_lem_132, hle, hbase, matrix_linear_le_lem_796⟩ := convex_measure_le_lem_2666 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) abs_exists_lem_270 artin_galois_le_lem_3434
    obtain ⟨h_step_hyp_12654, h_step_hyp_10414, h_step_hyp_23630, h_mem_hyp_2992⟩ := ConvexMeasureNs946.convex_measure_prop_lem_318 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420)
      (n := sc.n) hK hmn abs_exists_lem_270 artin_galois_le_lem_3434
    obtain ⟨h_step_hyp_31852, htS, h_step_hyp_59544⟩ := convex_measure_eq_zero_lem_56 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) hK (n := sc.n) (k := k)
      (row := (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2) (by omega)
    obtain ⟨h_step_hyp_21566, h_le_hyp_4090, h_step_hyp_48882⟩ := convex_measure_eq_zero_lem_56 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) hK (n := sc.n) (k := m)
      (row := (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2) hmn
    obtain ⟨-, -, h_step_hyp_35234⟩ := convex_measure_le_lem_74 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) hK hmn d (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2
    have htop : ∀ j μ, zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 j μ +
        (1 - convexMeasureDef_508 m k) * combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 j μ ≤
        IsSumLePred24 g i₀ kl val_fld_1420 m (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 j μ := fun j μ => by
      have h := h_step_hyp_35234 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have h_step_hyp_808 : ∀ j μ, combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 j μ = 0 ∨
        combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 j μ = 1 := fun j μ => by
      unfold combinatorics_graph_le_lem_2652
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = absDef_558 g i₀ kl val_fld_1420 m d (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 →
        a₀ = absDef_558 g i₀ kl val_fld_1420 m (d + 1) (ConvexMeasureNs946.up artin_galois_eq_lem_8704 β).2 →
        ∀ (z₁ : ZmodLogZmodStruct w sc Q a₁) (z : ZmodLogZmodStruct w sc Q a₀), ConvexMeasureNs1482.AbsZmodStruct2 z₁ → ConvexMeasureNs1482.AbsZmodStruct2 z →
        dist (absDef_484 Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - convexMeasureDef_508 m k) • (ζ₂ β).Y X') ⊞₂
          convexMeasureDef_508 m k • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) (z.Y Z) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [det_eq_lem_132] at h0
      subst h1 h0
      exact MatrixLinearNs28.ConvexMeasureNs1226.convex_measure_prop_of_log_lem_24 h_le_hyp_9244 hT h_card_lt_hyp ⟨h_step_hyp_12654, h_step_hyp_31852, h_step_hyp_10414, h_step_hyp_21566⟩ ⟨h_step_hyp_23630, htS, h_mem_hyp_2992, h_le_hyp_4090⟩ h_step_hyp_59544 h_step_hyp_808
        h_step_hyp_48882 hle hbase matrix_linear_le_lem_796 htop (ConvexMeasureNs946.log_le_lem_360 hmn hK h_le_hyp_532 hsq _) hq hQ hz₁ (h₂ β) hz h_eq_hyp_4346
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) h_step_hyp_49408
  · intro α hα X hX
    exact le_trans (ConvexMeasureNs946.convex_measure_prop_of_log_lem_22 hT h_card_lt_hyp hmn hK h_le_hyp_532 hQ d α.2 rfl
      (convex_measure_eq_lem_4554 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) abs_exists_lem_270 hα) (ζ₁ α) (ζ α) X hX) h_ideal_eq_hyp_18

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
