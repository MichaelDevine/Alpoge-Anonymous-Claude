module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.CoreArithmetic.CoreArithmeticNs3578CoreArithmetic1704
public import Proofs.CoreArithmetic.CoreArithmeticNs746CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs2902

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def IsZmodPropPred16 (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def IsZmodPropPred8 {w : CombinatoricsGraphNs232} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : ConvexMeasureNs1988 w (Box fun _ : τ => q)) : ConvexMeasureNs1988 w (∀ _k : τ × Fin N, ZMod q) :=
  PolynomialRingsNs52.tensorLiouvilleDef_10 (IsZmodPropPred16 N τ q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred16 N τ q)) (convexMeasureDef_450 N y)

theorem core_arithmetic_eq_lem_17250 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : ConvexMeasureNs1988 w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : τ × Fin N => p k.1) (PolynomialRingsNs52.tensorLiouvilleDef_10 (IsZmodPropPred16 N τ q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) y) lo U δ := by
  intro Q _ hQ h_log_le_hyp_894 J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => h_log_le_hyp_894 (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := CoreArithmeticNs3578.core_arithmetic_prop_lem_678 (act := IsZmodZmodEqPred20) (act' := IsZmodZmodEqPred20) f (IsZmodPropPred16 N τ q) (fun _ _ => rfl) hi
  refine CoreArithmeticNs3578.core_arithmetic_prop_lem_1800 (fun A hA => ?_) hl
  exact CoreArithmeticNs746.core_arithmetic_eq_lem_1460 (Equiv.prodComm τ (Fin N)) (fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) A hA

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs2902
