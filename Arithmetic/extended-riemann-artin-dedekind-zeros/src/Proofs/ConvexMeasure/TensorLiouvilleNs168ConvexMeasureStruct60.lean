module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {m : ℕ}

def ConvexMeasureStruct60 (m s : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // (α.2 : ℕ) ≠ s ∧ (α.2 : ℕ) ≠ s + 1}

def convexMeasureDef_620 (m s : ℕ) (hs : s < m) (Λ : Type) [DecidableEq Λ] : CombinatoricsGraphPairNs Λ (ConvexMeasureStruct60 m s Λ) (Λ × Fin (m + 1)) where
  toFun := fun x => match x with
    | Sum.inl (ℓ, i) => (ℓ, if i = 0 then ⟨s + 1, by omega⟩ else ⟨s, by omega⟩)
    | Sum.inr a => a.1
  invFun := fun α =>
    if h1 : (α.2 : ℕ) = s + 1 then Sum.inl (α.1, 0)
    else if h0 : (α.2 : ℕ) = s then Sum.inl (α.1, 1) else Sum.inr ⟨α, h0, h1⟩
  left_inv := by
    intro x
    rcases x with ⟨ℓ, i⟩ | ⟨α, h0, h1⟩
    · fin_cases i <;> simp
    · simp [h0, h1]
  right_inv := by
    intro α
    obtain ⟨ℓ, i⟩ := α
    by_cases h1 : (i : ℕ) = s + 1
    · simp only [h1, dite_true]
      simp [Fin.ext_iff, h1]
    · by_cases h0 : (i : ℕ) = s
      · simp [h1, h0, Fin.ext_iff]
      · simp [h1, h0]

def IsConvexMeasureLtPred6 (e : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Function.update (Function.update e (s + 1) (e (s + 1) + 1)) s (e s - 1)

theorem convex_measure_eq_lem_390 (s : ℕ) (hs : s < m) (ℓ : Λ) :
    (convexMeasureDef_620 m s hs Λ).up ℓ = (ℓ, ⟨s + 1, by omega⟩) ∧ (convexMeasureDef_620 m s hs Λ).lo ℓ = (ℓ, ⟨s, by omega⟩) := by
  constructor
  · first
      | rfl
      | simp [CombinatoricsGraphPairNs.up, convexMeasureDef_620]
  · first
      | rfl
      | simp [CombinatoricsGraphPairNs.lo, convexMeasureDef_620]

theorem convex_measure_eq_lem_3548 (s : ℕ) (hs : s < m) {e : ℕ → ℕ} (he : 1 ≤ e s) :
    (convexMeasureDef_620 m s hs Λ).MatrixLinearNs364 2 (convexMeasureDef_632 m e) ∧
      (convexMeasureDef_620 m s hs Λ).matrix_linear_prop_lem_860 2 (convexMeasureDef_632 m e) = convexMeasureDef_632 m (IsConvexMeasureLtPred6 e s) := by
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by omega⟩
  refine ⟨⟨by norm_num, fun π => ?_⟩, ?_⟩
  · rw [(convex_measure_eq_lem_390 (Λ := Λ) s hs π).2]
    show 2 ∣ 2 ^ e s
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  · funext α
    obtain ⟨ℓ, i⟩ := α
    have hsymm : (convexMeasureDef_620 m s hs Λ).symm (ℓ, i) =
        if h1 : (i : ℕ) = s + 1 then Sum.inl (ℓ, 0)
        else if h0 : (i : ℕ) = s then Sum.inl (ℓ, 1) else Sum.inr ⟨(ℓ, i), h0, h1⟩ := rfl
    by_cases h1 : (i : ℕ) = s + 1
    · have coeff_ne_zero_of_val_lem : s + 1 ≠ s := by omega
      simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, hsymm, h1, dite_true, convexMeasureDef_632, IsConvexMeasureLtPred6, Function.update_apply, coeff_ne_zero_of_val_lem,
        if_false, if_true]
      rw [pow_succ, mul_comm]
    · by_cases h0 : (i : ℕ) = s
      · simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, hsymm, h1, h0, dite_true, dite_false, convexMeasureDef_632, IsConvexMeasureLtPred6,
          Function.update_apply, if_true]
        rw [hk, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
        simp
      · simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, hsymm, h1, h0, dite_false, convexMeasureDef_632, IsConvexMeasureLtPred6, Function.update_apply,
          if_false]

theorem convex_measure_prop_lem_1554 (s : ℕ) (hs : s < m) (f : Λ → ℤ → ℕ) (ℓ : Λ) (k : ℤ) :
    let g : Λ × Fin (m + 1) → ℤ → ℕ := fun α k => f α.1 k + α.2 - m
    g ((convexMeasureDef_620 m s hs Λ).lo ℓ) k ≤ g ((convexMeasureDef_620 m s hs Λ).up ℓ) k ∧
      g ((convexMeasureDef_620 m s hs Λ).up ℓ) k ≤ g ((convexMeasureDef_620 m s hs Λ).lo ℓ) k + 1 := by
  intro g
  obtain ⟨hu, hl⟩ := convex_measure_eq_lem_390 (Λ := Λ) s hs ℓ
  simp only [g, hu, hl, Fin.val_mk]
  constructor <;> omega

end ArtinDedekindLSeries.TensorLiouvilleNs168
