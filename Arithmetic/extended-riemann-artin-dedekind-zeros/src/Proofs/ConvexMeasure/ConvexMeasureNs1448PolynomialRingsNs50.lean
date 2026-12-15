module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs570CoprimeEqPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' CoreArithmeticNs3504 : σ → ℕ)

abbrev PolynomialRingsNs50 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (CoreArithmeticNs3504 k.1.1)

abbrev ArtinGaloisNs1492 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def zmodZmodDef_8 (p : PolynomialRingsNs50 N ch q CoreArithmeticNs3504 × ArtinGaloisNs1492 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

abbrev CoreArithmeticNs822 : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (CoreArithmeticNs3504 k.1.1) × ZMod (q' k.1.1)

def zmodDef_94 (x : (PolynomialRingsNs50 N ch q CoreArithmeticNs3504 × ArtinGaloisNs1492 N ch q q') × CoreArithmeticNs822 N ch q' CoreArithmeticNs3504) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def zmodDef_314 : (PolynomialRingsNs50 N ch q CoreArithmeticNs3504 × ArtinGaloisNs1492 N ch q q') × CoreArithmeticNs822 N ch q' CoreArithmeticNs3504 ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) where
  toFun := zmodDef_94 N ch q q' CoreArithmeticNs3504
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [zmodDef_94, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [zmodDef_94, h]

def pre {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504)
    (Z : towerBound → ArtinGaloisNs1492 N ch q q') : w.A.M.F :=
  y.Y (fun o => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C

theorem witt_subspace_ne_zero_of_prime_spectrum_ideal_lem (w : CombinatoricsGraphNs232) (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q') (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
      (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)),
      MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k = zmodZmodDef_180 ch X₁ E X' k ω) ∧
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C = w.zmodDef_34 ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (CoreArithmeticNs822 N ch q' CoreArithmeticNs3504) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (CoreArithmeticNs822 N ch q' CoreArithmeticNs3504) h.1
  have hT : MatrixLinearNs1134 fun ω => zmodDef_94 N ch q q' CoreArithmeticNs3504 ((C ω, Z ω), F ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨h, hF, hind.symm⟩) (zmodDef_314 N ch q q' CoreArithmeticNs3504)
  set T : ∀ k : σ × Fin N, towerBound → ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) :=
    fun k ω => zmodDef_94 N ch q q' CoreArithmeticNs3504 ((C ω, Z ω), F ω) k with h_step_hyp_60652
  have h_step_hyp_26658 : CombinatoricsGraphNs454 T := (convex_measure_iff_lem_316.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : CombinatoricsGraphNs454 fun k => g k ∘ T k := AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_step_hyp_26658 g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [zmodZmodDef_8, zmodZmodDef_180, T, zmodDef_94, hk]
  · obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hV
      (x := fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (g k ∘ T k)) fun k => ⟨convex_measure_eq_lem_3042 (hL k), convex_measure_eq_lem_6708 (hL k)⟩
    have h_step_hyp_18170 : ∀ k, k.1 ∈ ch → mvpoly_poly_eq_lem_28 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have h_eq_hyp_9734 : (fun k : σ × Fin N =>
        if k.1 ∈ ch then IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, h_step_hyp_18170 k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (CoreArithmeticNs3504 k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, convex_measure_eq_zero_lem_312]
    unfold CombinatoricsGraphNs232.zmodDef_34
    rw [ConvexMeasureNs570.convex_measure_eq_lem_3712 h_step_hyp_13302 (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [h_step_hyp_18170 k hk]; exact hmem k,
      h_eq_hyp_9734, AnalyticZeroFree.artin_galois_eq_lem_10080 w.A hV hL]
    refine PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5488 ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, zmodDef_94, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, zmodDef_94, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, zmodDef_94, hk]
  · intro k hk ω
    simp [T, zmodDef_94, hk]

end ArtinDedekindLSeries.ConvexMeasureNs1448
