module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ConvexMeasureNs1090SqrtSumEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem convex_measure_eq_lem_5058 {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, ConvexMeasureNs1988 w (Γ p))
    (Z : towerBound → ∀ p, Γ p) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y Z = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun p o => Z o p)).mp IsConvexMeasureExistsPred82
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨convex_measure_mem_lem_406 w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show core_arithmetic_prop_lem_1546 Finset.univ (fun p => (G p).Y fun o => Z o p) =
    core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := convex_measure_mem_lem_464 hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (core_arithmetic_eq_lem_7622 hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrt_sum_eq_lem_2 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem convex_measure_eq_lem_950 {sc : CoreArithmeticNs3364} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U δ) :
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun r : Fin N × σ => p r.2) (convexMeasureDef_450 N y) lo U δ := by
  intro Q _ hQ h_log_le_hyp_894 J
  have h_le_hyp_9248 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J (i, α)).toArtinGaloisNs814.toConvexMeasureNs1988) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => h_log_le_hyp_894 (i, α)) fun α => J (i, α)
  have hpi := ConvexMeasureNs1090.sqrt_sum_eq_lem hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X h_log_hyp_334
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have h_not_hyp_8 : MatrixLinearNs1134 A := convex_measure_eq_lem_6298 (E := A) (E' := X) h_log_hyp_334
  have hact : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (X o) := convex_measure_eq_lem_6298 (E' := X) (convex_measure_eq_lem_4042 h_log_hyp_334 g)
  have h_step_hyp_24042 := ((convex_measure_iff_lem_316 (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (convex_measure_eq_lem_4042 h_log_hyp_334 e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ h_step_hyp_24042)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => matrixLinearDef_244 N (X o)) (convex_measure_eq_lem_4042 h_log_hyp_334 e)
  rw [convex_measure_eq_lem_5058 _ A h_not_hyp_8, convex_measure_eq_lem_5058 _ (fun o => IsZmodZmodEqPred20 (A o) (X o)) hact]
  exact key.trans_eq ((sqrt_sum_eq_lem_2 N _ h0).trans (by rw [h_le_hyp_9248]))

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
