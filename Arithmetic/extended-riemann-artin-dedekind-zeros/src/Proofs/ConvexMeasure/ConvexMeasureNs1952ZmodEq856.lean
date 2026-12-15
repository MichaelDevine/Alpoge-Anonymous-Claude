module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem zmod_eq_lem_856 (v : Node2) :
    CoreArithmeticNs118 (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((polynomial_rings_eq_lem_6924 v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [IsZmodZmodEqPred2]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [IsZmodZmodEqPred2] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem convex_measure_eq_of_zmod_lem_350 (v : Node2) (P : towerBound → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : towerBound → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : MatrixLinearNs1134 fun o => (P o, R o)) :
    MatrixLinearNs1134 fun o => (IsZmodZmodEqPred2 (P o).2 (polynomial_rings_eq_lem_6924 v (lift (P o).1)), IsZmodZmodEqPred2 (R o).2 (polynomial_rings_eq_lem_6924 v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      CoreArithmeticNs118 (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1))) :=
    fun {a' b'} _ _ => zmod_eq_lem_856 (a := a') (b := b') v
  have mvpoly_poly_tot_deg_le_lem_206 : CoreArithmeticNs118 (fun polynomialRingsDef_1072 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (IsZmodZmodEqPred2 polynomialRingsDef_1072.1.2 (polynomial_rings_eq_lem_6924 v (lift polynomialRingsDef_1072.1.1)), IsZmodZmodEqPred2 polynomialRingsDef_1072.2.2 (polynomial_rings_eq_lem_6924 v (lift polynomialRingsDef_1072.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {polynomialRingsDef_1072 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (IsZmodZmodEqPred2 polynomialRingsDef_1072.1.2 (polynomial_rings_eq_lem_6924 v (lift polynomialRingsDef_1072.1.1)), IsZmodZmodEqPred2 polynomialRingsDef_1072.2.2 (polynomial_rings_eq_lem_6924 v (lift polynomialRingsDef_1072.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)) = y} :=
      { toFun := fun polynomialRingsDef_1072 => (⟨polynomialRingsDef_1072.1.1, congrArg Prod.fst polynomialRingsDef_1072.2⟩, ⟨polynomialRingsDef_1072.1.2, congrArg Prod.snd polynomialRingsDef_1072.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact convex_measure_eq_lem_5558 mvpoly_poly_tot_deg_le_lem_206 (fun o => (P o, R o)) hPR

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952
