module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisLePart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1056
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois82
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618TendstoLogMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ConvexMeasureNs1278
open AnalyticZeroFree.WittSubspaceNs8

section IsMatrixLinearExistsPred78
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA artinGaloisDef_970 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem artin_galois_le_lem_558 (h_le_hyp_14146 : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  AnalyticZeroFree.ConvexMeasureNs1278.artin_galois_le_lem_558 h_le_hyp_14146.1

theorem artin_galois_le_lem_3572 (h_le_hyp_14146 : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  AnalyticZeroFree.ConvexMeasureNs1278.artin_galois_le_lem_3572 h_le_hyp_14146.1

theorem artin_galois_prop_of_prime_card_lem_20 (h_le_hyp_14146 : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, ConvexMeasureNs1910 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    ConvexMeasureShapesNs ω S (2 * m) a :=
  AnalyticZeroFree.ConvexMeasureNs1278.artin_galois_prop_of_prime_card_lem_20 h_le_hyp_14146.1 hc hst hle

theorem artin_galois_prop_of_prime_lem_2 (h_le_hyp_14146 : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970) (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (absDef_2 (2 ^ h) (h_step_hyp_6698 x).2 (logSumDef_16 m k wd (r (h_step_hyp_6698 x).1) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_deriv_hyp_20, h_step_hyp_146⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have h_step_hyp_7750 : 0 ≤ 200 * ℓ := by linarith [h_le_hyp_14146.1.prop_fld_920]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_eq_hyp_7448 := artin_galois_le_lem_3572 h_le_hyp_14146
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_eq_hyp_7448
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_sum_hyp_226 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_sum_hyp_76 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_sum_hyp_226]; refine le_trans (le_of_eq ?_) h_eq_hyp_7448; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_not_hyp_146 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m)) ≤ 1 := by
      unfold absDef_2; exact min_le_left _ _
    simpa using this
  have h_le_hyp_12154 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_step_hyp_146
  have mvpoly_poly_tot_deg_le_lem_206 := CombinatoricsGraphNs232.ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem (w := w) h_le_hyp_14146.artin_galois_eq_lem_2404 (n := 2 * m) (A := 2 ^ h) h_le_hyp_12154 (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_eq_lem_4270 hT α a) h_not_hyp_146
    (h_le_hyp_14146.artin_galois_le_of_card_lem_28 hq h_le_hyp_14146.combinatorics_graph_le_lem_22 _).1 H
  have hst : ConvexMeasureShapesNs ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (absDef_2 (2 ^ h) x.1 (logSumDef_16 m k wd (r x.2) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) := by
    refine artin_galois_prop_of_prime_card_lem_20 h_le_hyp_14146 ?_ (fun _ _ x => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_eq_lem_4270 hT x.2 x.1)
      (fun P x => h_not_hyp_146 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have core_arithmetic_eq_of_has_deriv_lem_2 := ConvexMeasureNs618.convex_measure_prop_of_prime_lem_52 (w := w) ((Equiv.prodComm _ _).trans h_step_hyp_6698.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (absDef_2 (2 ^ h) (h_step_hyp_6698 x).2 (logSumDef_16 m k wd (r (h_step_hyp_6698 x).1) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) mvpoly_poly_tot_deg_le_lem_206
  refine ConvexMeasureNs618.convex_measure_prop_of_prime_lem_24 core_arithmetic_eq_of_has_deriv_lem_2 ?_ ?_
  · rw [h_sum_hyp_226]
  · rw [h_sum_hyp_76]

theorem prime_prop_lem_42 (h_le_hyp_14146 : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970) (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_deriv_hyp_20, h_step_hyp_146⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have h_le_hyp_13276 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_le_hyp_14146.1.prop_fld_920])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_eq_hyp_7448 := artin_galois_le_lem_3572 h_le_hyp_14146
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_hyp_6698, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_sum_hyp_76 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_eq_hyp_7448
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_step_hyp_146
  have hsg := CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_card_lem_2 (w := w) h_le_hyp_14146.artin_galois_eq_lem_2404 (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_prop_lem_912 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2)
    (fun x _ d μ => by exact_mod_cast AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_3552 _ Lp d μ)
    (h_le_hyp_14146.artin_galois_le_of_card_lem_28 hq h_le_hyp_14146.combinatorics_graph_le_lem_22 σ).1 H
  refine ConvexMeasureNs618.convex_measure_prop_of_prime_lem_24 hsg ?_ ?_
  · rw [hsum]
  · rw [h_sum_hyp_76]

end IsMatrixLinearExistsPred78

end ConvexMeasureNs1278

end AnalyticZeroFree.Field.Quantitative
