module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs138

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846
open PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureGenNs2

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem convex_measure_prop_of_prime_card_lem_4 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A))
    (P : Nat.Primes) (h_step_hyp_36616 : P ∈ sc.ω.S)
    (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 E)
    (h_step_hyp_42726 : ∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).convexMeasureDef_4 (absDef_484 X (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A)))
      ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v)) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  set t := primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v with ht
  set p := primeZmodDef_56 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_step_hyp_40430
  have hA : MatrixLinearNs1134 A := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_31534
  have hX : Loc X := h_step_hyp_31534.1.comp Prod.fst
  have h_log_hyp_334 : Indep A X := (MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_31534).symm
  have ha : ∀ φ, IsConvexMeasureEqPred56 sc.n (IsZmodEqPred18 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_lt_hyp_82 : ∀ φ i, ∀ μ ∈ matrix_linear_eq_lem_80 (P : ℕ), IsZmodEqPred18 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have matrix_linear_mem_of_ideal_lem_42 : ∀ g' : convexMeasureDef_312, convex_measure_eq_lem_1760 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, convex_measure_prop_of_zmod_lem_288 P sc.n h7 _ ha v hE g', dist_comm]
    refine (convex_measure_prop_of_zmod_lem_158 P sc.n h7 _ ha h_lt_hyp_82 v hE (hE.convex_measure_eq_lem_1760 g')).trans ?_
    have hs := convex_measure_le_of_prime_card_lem mvpoly_poly_supp_mem_lem_114 P h_step_hyp_36616 hnm X hX E hE h_step_hyp_42726 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := convex_measure_le_lem_3832 X matrix_linear_mem_of_ideal_lem_42
  obtain ⟨h_dvd_hyp_62, h_step_hyp_53576⟩ := convex_measure_prop_of_prime_zmod_lem_48 (w := w) P ρ₀ hA
  have h_step_hyp_27034 : absDef_484 X (q ⊞₂ p) = q := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_982 h_log_hyp_334 (fun _ _ h => h) h_dvd_hyp_62 h_step_hyp_53576 hqX, ConvexMeasureNs1308.convex_measure_eq_lem_4636 hqX]
  have hd : dist (absDef_484 X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (absDef_484 X (t ⊞₂ p)) t ≤ dist (absDef_484 X (t ⊞₂ p)) (absDef_484 X (q ⊞₂ p)) + dist (absDef_484 X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (ConvexMeasureNs1908.convex_measure_le_lem_992 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [h_step_hyp_27034]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (convex_measure_eq_lem_7224 _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.polynomial_rings_lt_lem_40
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_27284
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have h_step_hyp_24928 : u * u ≤ sc.T := by
    rw [h_step_hyp_27284, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have h_le_hyp_10740 : (ϱ : ℝ) ≤ u := by rw [h_step_hyp_40430]; push_cast; exact hρ
  have h1 := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_5854 mvpoly_poly_supp_mem_lem_114
  have h13 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ h_le_hyp_10740 (by positivity) hu0).trans h_step_hyp_24928
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have h_norm_lt_hyp_22 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have h_step_hyp_45116 : 0 ≤ sc.T * sc.e := by positivity
  have h_eq_hyp_8490 : 1000 * (sc.T * sc.e) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs138
