module

public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic1720
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem card_nonempty_lem {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : AbelianHeightsNs16 w sc h η
      (fun p : Fin N₄ × (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (AbelianHeightsNs16 w sc h η
      (TensorLiouvilleNs168.convexMeasureDef_310 r fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1)
      (TensorLiouvilleNs168.convexMeasureDef_632 r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := core_arithmetic_eq_lem_4626
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832
    (P' := TensorLiouvilleNs168.convexMeasureDef_310 r fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem convex_measure_prop_of_card_sum_lem_4 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0 (TensorLiouvilleNs168.logDef_38 η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0
          (TensorLiouvilleNs168.logDef_38 η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀)) (l : Fin (r + 1)) => AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t' : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t') (t, l)) η r 0 (TensorLiouvilleNs168.logDef_38 η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀)) (l : Fin (r + 1)) => AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t' : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t') (t, l)) η r 0 (TensorLiouvilleNs168.logDef_38 η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954
