module

public import Proofs.CoreArithmetic.CoreArithmeticNs2902ZmodPred16
public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs1256CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CombinatoricsGraphNs1080

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem sqrt_card_abs_eq_lem (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrt_card_sum_eq_lem_6 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem combinatorics_graph_prop_of_log_lem {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → AbelianHeightsNs136} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.ConvexMeasureNs1206 sc Q ((P α).convex_measure_eq_lem_2594 h η)))
    (J : ∀ α, w.ConvexMeasureNs1206 sc (2 ^ e) ((P α).convex_measure_eq_lem_2594 h η)) (X : towerBound → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : MatrixLinearNs1134 X) :
    dist ((CoreArithmeticNs2902.IsZmodPropPred8 N s.y).Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have val_fld_2864 : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.artin_galois_le_lem_1846])
  have h_step_hyp_23306 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := MatrixLinearExpansionNs.coreArithmeticDef_34 fun α => (CoreArithmeticNs436.core_arithmetic_prop_of_log_lem_14 hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrt_card_sum_eq_lem_6 τ val_fld_2864] at this
  let V : towerBound → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : MatrixLinearNs1134 V :=
    convex_measure_eq_lem_5558 (inj_eq_lem_28 N (q := fun _ : τ => 2 ^ e)) _
      (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs2902.IsZmodPropPred16 N τ (2 ^ e))) X hX)
  have h1 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    MatrixLinearExpansionNs.coreArithmeticDef_34 (fun _ : Fin N => s.sum_ne_zero_of_abs_lem) V hV
  have h2 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    MatrixLinearExpansionNs.coreArithmeticDef_34 (fun _ : Fin N => h_step_hyp_23306) V hV
  have h3 := CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1256.core_arithmetic_eq_of_zmod_lem_12 (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrt_card_abs_eq_lem N _ hε0] at h1
  rw [sqrt_card_abs_eq_lem N _ val_fld_2864] at h2
  change dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V)
  rw [dist_comm ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CombinatoricsGraphNs1080
