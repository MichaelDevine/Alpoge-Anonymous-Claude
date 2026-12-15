module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1322

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem artin_galois_le_lem_1814 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    push_cast
    linarith

theorem artin_galois_prop_of_log_card_lem_14 {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx : ∀ i ∈ l, w.ConvexMeasureNs14 (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_le_hyp_3900 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.ConvexMeasureNs14 ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.ConvexMeasureNs2124 e₁ fun P => dist (w.zmodZmodDef P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.zmodZmodDef P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) with h_step_hyp_47006
  set m := w.artinGaloisDef_1328 * S * Real.log (2 * S / e₀) with h_step_hyp_22828
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have val_fld_3972 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_hyp_15364 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_le_hyp_11796 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_1950.le
  have h_dvd_hyp_98 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_le_hyp_1950 2)
  have hK : 0 < K := by rw [h_step_hyp_26958]; exact div_pos (pow_pos he₁ 2) h_dvd_hyp_98
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_ne_zero_hyp_280 : 0 ≤ H := by
    have : (N : ℝ) * m = w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) := by rw [h_step_hyp_22828]; ring
    rw [h_step_hyp_47006]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y e₀ (R₀ + 2 * e₀) ∧ w.height_2 y ≤ B₀ ∧
      |y.integrable_integral_eq_of_tendsto_lem| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.abs_le_lem_1328 (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg h_le_hyp_1950.le he₀.le
  obtain ⟨artinGaloisDef_670, sumDef_106, PolynomialRingsNs2250, h_step_hyp_40260, -, h_step_hyp_36314⟩ := w.convex_measure_prop_of_log_abs_lem ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ h_le_hyp_15364 hR₁ h_le_hyp_11796 hK rfl (le_of_eq (by rw [h_step_hyp_47006, h_step_hyp_22828]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have h_eq_hyp_4346 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    artin_galois_le_lem_1814 z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254, ?_, ?_⟩, ?_⟩
  · have hr : ConvexMeasureExactNs ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold ConvexMeasureNs1194 at sumDef_106
      unfold ConvexMeasureExactNs
      exact ⟨sumDef_106.2.1, sumDef_106.2.2⟩
    refine (Ext.IsRat.matrix_linear_eq_lem_3254 artinGaloisDef_670 hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_le_hyp_11796
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := PolynomialRingsNs2250
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_step_hyp_47006, h_step_hyp_22828]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254 ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ h_eq_hyp_4346
          have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
          rw [ConvexMeasureNs64.abs_le_lem_2408 h_sum_hyp_258]
          exact h_step_hyp_40260
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have h_le_hyp_15132 : √(8 * S * K) = e₁ / N := by
      rw [h_step_hyp_26958, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_le_hyp_1950.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_le_hyp_1950).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_step_hyp_34028 : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have h_le_hyp_94 : 0 < K * ω.Λ := mul_pos hK ω.val_fld_550
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) h_ne_zero_hyp_280) h_le_hyp_94.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_le_hyp_94, h_step_hyp_26958,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_dvd_hyp_98]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_36314 h_step_hyp_34028 fun P _ hP => ?_
    have h1 : dist (w.zmodZmodDef P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.artin_galois_le_of_prime_lem_32 P _ _).trans ?_
      rw [dist_comm]
      exact h_eq_hyp_4346
    have h3 : dist ((l.map fun i => w.zmodZmodDef P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.zmodZmodDef P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      artin_galois_le_lem_1814 (fun i => w.zmodZmodDef P (z i)) (fun i => w.zmodZmodDef P (x i)) f (2 * e₀) l
        fun i hi => (w.artin_galois_le_of_prime_lem_32 P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_le_hyp_1950).le
        _ = e₁ := by field_simp
    rw [h_le_hyp_15132] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.zmodZmodDef P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.zmodZmodDef P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830
