module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticPrime
import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502
import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart16
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_18 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ConvexMeasureNs1910 n (b β)) (hc : ∀ β, ConvexMeasureNs1910 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      primeZmodDef_52 w P n (fun β i => (a • coreArithmeticDef_1914 r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
        (((u.val : ℕ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      primeZmodDef_52 w P n (fun β i => ((3 * a) • zmodDef_240 r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_step_hyp_53286 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 (-s) (ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s V) = V := by
    intro s V
    simp only [ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528]
    rw [Matrix.mulVec_mulVec, ArtinDedekindLSeries.ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ArtinDedekindLSeries.ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]
  have h_step_hyp_38900 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s (ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 (-s) V) = V := by
    intro s V
    have := h_step_hyp_53286 (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (h_step_hyp_53286 s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (h_step_hyp_38900 s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h_step_hyp_30360 : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE eZ
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, ConvexMeasureNs1910 n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      primeZmodDef_52 w P n T (fun _ => s) E =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : MatrixLinearNs1134 fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (eT s)
    rw [← AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P n h_step_hyp_30360 (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => ArtinDedekindLSeries.ConvexMeasureNs188.sumDef_528 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, ConvexMeasureNs1910 n ((a • coreArithmeticDef_1914 r (b β) (c β)) i) := fun β i =>
    ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1502 a (hb β) (hc β) i
  have hK2 : ∀ β i, ConvexMeasureNs1910 n (((3 * a) • zmodDef_240 r a (b β) (c β)) i) := fun β i =>
    ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs402.convex_measure_prop_lem_1370 ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := core_arithmetic_prop_of_prime_zmod_lem_20 w.combinatoricsGraphDef_32 P h7 hn hrp IsConvexMeasureExistsPred82 ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (core_arithmetic_eq_of_has_deriv_lem_2 _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : PrimeZmodPrimeStruct P)) = ((u.val : ℕ) : PrimeZmodPrimeStruct P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [core_arithmetic_eq_of_has_deriv_lem_2 _ hK2 u]
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
