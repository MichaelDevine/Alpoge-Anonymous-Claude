module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem
import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

private theorem abs_ne_zero_of_zmod_lem_2 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : Node2, s.IsSubmoduleIffPred p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [Node2.IsSubmoduleIffPred]⟩

private theorem convex_measure_ne_of_abs_lem_2 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    Node2.IsSubmoduleIffPred p (some x) ≠ Node2.IsSubmoduleIffPred p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem convex_measure_eq_of_inj_lem_4 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => Node2.IsSubmoduleIffPred p (some (primeDef_168 v)) := by
  intro a b hab
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ a b : Fin 3, |primeDef_168 b - primeDef_168 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, primeDef_168 b - primeDef_168 a = 0 → a = b := by decide
  by_contra coeff_ne_zero_of_val_lem
  exact convex_measure_ne_of_abs_lem_2 hp (fun h => coeff_ne_zero_of_val_lem (hinj a b h)) (polynomial_rings_eq_of_mvpoly_poly_lem_560 a b) hab

open Classical in
theorem zmod_eq_of_prime_card_lem (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i))).card = 3 ∧
      CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1) = Node2.IsSubmoduleIffPred (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → Node2, (∀ v, (ℓ v).IsSubmoduleIffPred (P : ℕ) = v) ∧
        ∀ i, ℓ (Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i))) = some (primeDef_168 i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (convex_measure_eq_of_inj_lem_4 h7)]
    simp
  · simp [CoreArithmeticNs32.primeZmodDef_54, Node2.IsSubmoduleIffPred]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) = u then some (primeDef_168 hu.choose)
      else (abs_ne_zero_of_zmod_lem_2 (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (abs_ne_zero_of_zmod_lem_2 (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) = Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, convex_measure_eq_of_inj_lem_4 h7 hex.choose_spec]

open Classical in
theorem convex_measure_eq_of_prime_zmod_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (g α))
    {E : towerBound → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (ℓ : OnePoint (ZMod (P : ℕ)) → Node2)
    (hℓ : ∀ i, ℓ (Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i))) = some (primeDef_168 i)) (x : OnePoint (ZMod (P : ℕ))) :
    zmodDef_6 (P : ℕ) (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)))
             (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n primeDef_168 (fun i => some (primeDef_168 i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      zmodDef_6 (P : ℕ) (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)))
        (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun φ =>
          IsAbsZmodPropPred8 (w.sys P h7) n ((t * c) • CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have artin_galois_le_lem_3434 : ∀ φ, IsConvexMeasureEqPred56 n (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g φ) := fun φ l => ArtinGaloisNs38.ConvexMeasureNs2076.convex_measure_eq_lem_4526 (hg (φ, l)) _
  refine ConvexMeasureNs524.convex_measure_eq_lem_7684 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v')) = Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 v)) := ⟨v, rfl⟩
  have h_exp_le_hyp_16 : hex.choose = v := convex_measure_eq_of_inj_lem_4 h7 hex.choose_spec
  simp only [CoreArithmeticNs32.zmodPrimeZmodDef_4]
  rw [dif_pos hex, hℓ v, h_exp_le_hyp_16]
  unfold CoreArithmeticNs32.primeZmodDef_48
  rw [dif_pos h7, AnalyticZeroFree.convex_measure_eq_lem_336]
  congr 1
  funext φ
  exact (convex_measure_eq_lem_6202 (w.sys P h7) (artin_galois_le_lem_3434 φ) (t * c) (ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_72 P n hE φ) _).symm

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
