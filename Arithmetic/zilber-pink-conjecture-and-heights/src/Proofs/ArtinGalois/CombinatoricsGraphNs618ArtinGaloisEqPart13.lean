module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1322
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Add
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

private theorem artin_galois_eq_lem_4610 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, ConvexMeasureConeNs14 (y i)) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s fun i => c i • y i) := by
  show ConvexMeasureConeNs14 ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, ConvexMeasureConeNs14 (y i)) → ConvexMeasureConeNs14 ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.artin_galois_eq_lem_1964
      exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.convex_measure_prop_lem_88 w.toConvexMeasureReductionNs.toExt).2.1 _ _ ((Ext.convex_measure_prop_lem_88 w.toConvexMeasureReductionNs.toExt).2.2 _ _ (hl i List.mem_cons_self))
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_of_log_card_lem_10 {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (c : ι → ℝ≥0) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ s, (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx : ∀ i ∈ s, w.ConvexMeasureNs14 (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_le_hyp_3900 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 s fun i => c i • x i) (2 * S) (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))
        (20 * N * e₀) ∧
      ω.ConvexMeasureNs2124 e₁ fun P => dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => c i • x i)) (core_arithmetic_prop_lem_1546 s fun i => c i • w.zmodZmodDef P (x i)) ≤
        20 * N * e₀ + e₁ := by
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
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ s → (w.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y e₀ (R₀ + 2 * e₀) ∧ w.height_2 y ≤ B₀ ∧
      |y.integrable_integral_eq_of_tendsto_lem| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.abs_le_lem_1328 (w.convex_measure_prop_lem_1710 (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨artinGaloisDef_670, sumDef_106, PolynomialRingsNs2250, h_step_hyp_40260, detDef_12, h_step_hyp_36314⟩ := w.convex_measure_prop_of_log_abs_lem ω hω z (fun i => c i • x i) (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ h_le_hyp_15364 hR₁ h_le_hyp_11796 hK rfl (le_of_eq (by rw [h_step_hyp_47006, h_step_hyp_22828]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254, ?_, ?_⟩, ?_⟩
  · have hr : ConvexMeasureExactNs ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold ConvexMeasureNs1194 at sumDef_106
      unfold ConvexMeasureExactNs
      exact ⟨sumDef_106.2.1, sumDef_106.2.2⟩
    refine (Ext.IsRat.matrix_linear_eq_lem_3254 artinGaloisDef_670 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_le_hyp_11796
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := PolynomialRingsNs2250
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_step_hyp_47006, h_step_hyp_22828]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (core_arithmetic_prop_lem_1546 s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ detDef_12
          have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
          rw [ConvexMeasureNs64.abs_le_lem_2408 h_sum_hyp_258]
          exact h_step_hyp_40260
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have h_le_hyp_15132 : √(8 * S * K) = e₁ / N := by
      rw [h_step_hyp_26958, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_le_hyp_1950.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_le_hyp_1950).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_step_hyp_34028 : (s.toList.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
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
    have h1 : dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => c i • x i)) (w.zmodZmodDef P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.artin_galois_le_of_prime_lem_32 P _ _).trans ?_
      rw [dist_comm]
      exact detDef_12
    have h3 : dist ((s.toList.map fun i => w.zmodZmodDef P (z i)).foldr (· ⊞₂ ·) 0)
        (core_arithmetic_prop_lem_1546 s fun i => c i • w.zmodZmodDef P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (core_arithmetic_prop_lem_1546 s fun i => w.zmodZmodDef P (z i)) _ ≤ _
      refine (sum_le_lem_206 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.zmodZmodDef P (z i)) (c i • w.zmodZmodDef P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← w.matrix_linear_eq_lem_886]
            exact (w.artin_galois_le_of_prime_lem_32 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_le_hyp_1950).le
        _ = e₁ := by field_simp
    rw [h_le_hyp_15132] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.zmodZmodDef P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.zmodZmodDef P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem convex_measure_prop_of_log_card_lem_48 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.ArtinGaloisNs814 ω β q n (a i) R₀ B₀ e₀ τ ε₀) (hω : w.ArtinGaloisNs846 ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, ConvexMeasureNs1910 n (a i)) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (h_le_hyp_3900 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.ArtinGaloisNs814 ω β q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : MatrixLinearNs1134 X) => w.convex_measure_eq_of_log_card_lem_10 s hs hN (fun i => (J i).Y X) c ω hω
    (fun i _ => ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J i) hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ h_le_hyp_3900 he₁ hS hΛ
  refine ⟨{ Y := fun X => core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X
            eqv := ?_
            coreArithmeticDef_824 := fun X hX => w.artin_galois_eq_lem_4610 s c _ fun i _ => (J i).coreArithmeticDef_824 X hX
            fix := ?_
            approx := fun X hX => ConvexMeasureNs14.mono w (hsum X hX).1 le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • core_arithmetic_prop_lem_1546 s (fun i => c i • (J i).Y E) = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y (convex_measure_eq_lem_1760 g E)
    rw [abs_eq_lem_178]
    exact congrArg (core_arithmetic_prop_lem_1546 s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • core_arithmetic_prop_lem_1546 s (fun i => c i • (J i).Y X) = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X
    rw [abs_eq_lem_178]
    exact congrArg (core_arithmetic_prop_lem_1546 s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω s (fun _ => ε₀)
      (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) →
        dist (w.zmodZmodDef P ((J i).Y X)) (w.combinatoricsGraphDef_32.cone_2 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    unfold CombinatoricsGraphNs232.WittSubspaceNs1054
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω core_arithmetic_eq_lem_7230 (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      have h_exp_le_hyp_114 : MatrixLinearNs1134 E ∧ _ := hE
      show dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X))
        (w.combinatoricsGraphDef_32.cone_2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.combinatoricsGraphDef_32.sum_le_of_matrix_abs_lem_4 P s a c ha h_exp_le_hyp_114.1]
      have h3 : dist (core_arithmetic_prop_lem_1546 s fun i => c i • w.zmodZmodDef P ((J i).Y X)) (core_arithmetic_prop_lem_1546 s fun i => c i • w.combinatoricsGraphDef_32.cone_2 P n (a i) E) ≤
          s.card * e₀ := by
        refine (sum_le_lem_206 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.zmodZmodDef P ((J i).Y X)) (c i • w.combinatoricsGraphDef_32.cone_2 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              erw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (core_arithmetic_prop_lem_1546 s fun i => c i • w.zmodZmodDef P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

private theorem log_le_of_exp_lem_46 {d artinGaloisDef_1328 N T G e Λ G₀ e₀ : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (val_fld_4070 : 1 ≤ N)
    (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (h_lt_hyp_36 : 0 < e) (h_ideal_eq_hyp_18 : e ≤ 1 / T) (h_step_hyp_7808 : (G / e) ^ 20 ≤ Λ) (he₀ : 0 < e₀)
    (h_le_hyp_3900 : e₀ ≤ 1) (hG₀ : 1 ≤ G₀) (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ T) (hN' : N ≤ Real.exp T)
    (hG : 50 * artinGaloisDef_1328 * N ^ 2 * T * G₀ ≤ G) :
    2 * (N * (G₀ + 2)) ≤ G ∧
      N * G₀ + artinGaloisDef_1328 * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀) ≤ G ∧
      d * (8 * (N * (G₀ + 2)) * N ^ 3 *
        (N * G₀ + artinGaloisDef_1328 * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀))) / (e / 2) ^ 3 ≤ Λ := by
  set S := N * (G₀ + 2) with h_step_hyp_43226
  have h_ne_hyp_148 : (1 : ℝ) ≤ artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have val_fld_2864 : 0 < T := by linarith
  have he1 : e ≤ 1 := h_ideal_eq_hyp_18.trans (by rw [div_le_one val_fld_2864]; linarith)
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_step_hyp_44056 : (1 : ℝ) ≤ N * T := by nlinarith
  have h_le_hyp_596 : (1 : ℝ) ≤ T * G₀ := by nlinarith
  have h_step_hyp_61424 : 0 ≤ artinGaloisDef_1328 * N ^ 2 * T * G₀ := by positivity
  have h_le_hyp_13294 : N ^ 2 ≤ N ^ 2 * T * G₀ := by
    have : N ^ 2 * 1 ≤ N ^ 2 * (T * G₀) := mul_le_mul_of_nonneg_left h_le_hyp_596 (by positivity)
    linarith [show N ^ 2 * (T * G₀) = N ^ 2 * T * G₀ by ring]
  have h_le_hyp_6520 : N ^ 2 * T * G₀ ≤ artinGaloisDef_1328 * N ^ 2 * T * G₀ := by
    have : (0 : ℝ) ≤ N ^ 2 * T * G₀ := by positivity
    nlinarith
  have h_dvd_hyp_186 : N * G₀ ≤ N ^ 2 * T * G₀ := by
    have : N * G₀ * 1 ≤ N * G₀ * (N * T) := mul_le_mul_of_nonneg_left h_step_hyp_44056 (by nlinarith)
    nlinarith
  have hS0 : 0 < S := by rw [h_step_hyp_43226]; nlinarith
  have val_fld_3972 : S ≤ 3 * N * G₀ := by rw [h_step_hyp_43226]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by nlinarith))
  have h_log_le_hyp_632 : Real.log N ≤ T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e₀) ≤ 3 * T := by
    have core_arithmetic_eq_lem_23628 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have h_lt_hyp_1554 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos core_arithmetic_eq_lem_23628
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) h_lt_hyp_1554.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + T + T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * T := by linarith
  have hmid : artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) ≤ artinGaloisDef_1328 * N * (3 * N * G₀) * (3 * T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left val_fld_3972 (by positivity)) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h_step_hyp_39600 : artinGaloisDef_1328 * N * (3 * N * G₀) * (3 * T) = 9 * (artinGaloisDef_1328 * N ^ 2 * T * G₀) := by ring
  have hH : N * G₀ + artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) ≤ G := by
    linarith [h_dvd_hyp_186, h_le_hyp_6520, hmid, h_step_hyp_39600, hG, h_step_hyp_61424]
  have h_step_hyp_6958 : 2 * S ≤ G := by linarith [val_fld_3972, h_dvd_hyp_186, h_le_hyp_6520, hG, h_step_hyp_61424]
  refine ⟨h_step_hyp_6958, hH, ?_⟩
  refine le_trans ?_ h_step_hyp_7808
  have hN2 : N ^ 2 ≤ G := by linarith [h_le_hyp_13294, h_le_hyp_6520, hG, h_step_hyp_61424]
  have prop_fld_854 : N ^ 3 ≤ G ^ 2 := by
    calc N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ val_fld_4070 (by norm_num)
      _ = (N ^ 2) ^ 2 := by ring
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
  have h_step_hyp_57512 : S ≤ G := by linarith
  have h_le_hyp_6002 : d ≤ G := by
    have hN1 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ val_fld_4070
    have h_le_hyp_1356 : (1 : ℝ) ≤ N ^ 2 * T * G₀ := by linarith
    have : artinGaloisDef_1328 * 1 ≤ artinGaloisDef_1328 * (N ^ 2 * T * G₀) := mul_le_mul_of_nonneg_left h_le_hyp_1356 (by linarith)
    linarith [show artinGaloisDef_1328 * (N ^ 2 * T * G₀) = artinGaloisDef_1328 * N ^ 2 * T * G₀ by ring]
  have h_norm_lt_hyp_74 : 0 ≤ N * G₀ + artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) := by positivity
  have hnum : d * (8 * S * N ^ 3 * (N * G₀ + artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) ≤ 8 * G ^ 5 := by
    calc d * (8 * S * N ^ 3 * (N * G₀ + artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) ≤
          G * (8 * G * G ^ 2 * G) := by
          refine mul_le_mul h_le_hyp_6002 (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_57512 (by norm_num)) prop_fld_854
            (by positivity) (by positivity)) hH h_norm_lt_hyp_74 (by positivity)) (by positivity) h_ne_zero_hyp_1506.le
      _ = 8 * G ^ 5 := by ring
  have h_eq_hyp_1590 : 0 < (e / 2) ^ 3 := by positivity
  have h_step_hyp_26470 : G ≤ G / e := le_div_self h_ne_zero_hyp_1506.le h_lt_hyp_36 he1
  calc d * (8 * S * N ^ 3 * (N * G₀ + artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) / (e / 2) ^ 3 ≤
        8 * G ^ 5 / (e / 2) ^ 3 := div_le_div_of_nonneg_right hnum h_eq_hyp_1590.le
    _ = 64 * (G / e) ^ 3 * G ^ 2 := by field_simp; ring
    _ ≤ 64 * (G / e) ^ 3 * (G / e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_ne_zero_hyp_1506.le h_step_hyp_26470 2)
          (mul_nonneg (by norm_num) (pow_nonneg (div_pos h_ne_zero_hyp_1506 h_lt_hyp_36).le 3))
    _ = 64 * (G / e) ^ 5 := by ring
    _ ≤ (G / e) ^ 15 * (G / e) ^ 5 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos h_ne_zero_hyp_1506 h_lt_hyp_36).le 5)
        have hr' : (100 : ℝ) ≤ G / e := by linarith
        calc (64 : ℝ) ≤ G / e := by linarith
          _ ≤ (G / e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    _ = (G / e) ^ 20 := by ring

theorem convex_measure_prop_of_log_card_lem {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.ArtinGaloisNs814 sc.ω β q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hω : w.ArtinGaloisNs846 sc.ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, ConvexMeasureNs1910 sc.n (a i)) (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hc : ∀ i ∈ s, c i ≤ 1) (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀)
    (hε : N * ε₀ + sc.e / 2 ≤ sc.e) (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.artinGaloisDef_1328 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (prod_prop_lem : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q)
    (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J' : w.ConvexMeasureNs1206 sc β q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_lt_hyp_36 := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 := sc.tot_deg_le_lem_36
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have val_fld_2864 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ideal_eq_hyp_18.trans (by rw [div_le_one val_fld_2864]; linarith)
  have hNe : (N : ℝ) * e₀ ≤ 1 := by linarith
  have h_le_hyp_3900 : e₀ ≤ 1 := by
    have : e₀ ≤ (N : ℝ) * e₀ := le_mul_of_one_le_left he₀.le val_fld_4070
    linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  obtain ⟨h_step_hyp_6958, hH, hΛ⟩ := log_le_of_exp_lem_46 core_arithmetic_eq_lem_3242 w.finrank_card_le_lem_22 val_fld_4070 hT sc.polynomial_rings_le_lem_1844 h_lt_hyp_36 h_ideal_eq_hyp_18 sc.prop_fld_1558 he₀ h_le_hyp_3900 hG₀
    h_log_hyp_136 hN' hG
  obtain ⟨J', hJ'⟩ := w.convex_measure_prop_of_log_card_lem_48 s hs hN a c J hω hε₀ ha hc hG₀ (by linarith) he₀ h_le_hyp_3900 (half_pos h_lt_hyp_36)
    rfl hΛ
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := ArtinGaloisNs814.mono w J' (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    h_step_hyp_6958 hH (by linarith) le_rfl (by linarith)
  have h_eq_hyp_9734 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toArtinGaloisNs814 := val_fld_1388, artin_galois_le_lem_506 := hω, convex_measure_eq_lem_2594 := ?_, le_one := hle, supp := ?_, hat := prod_prop_lem, log_le_fld_12 := hq },
    fun X => ?_⟩
  · rw [h_eq_hyp_9734]
    exact convex_measure_prop_lem_1396 _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  · show val_fld_1388.Y X = _
    rw [h_step_hyp_40812]
    exact hJ' X

theorem ArtinGaloisNs814.core_arithmetic_prop_lem_18 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 1 a)
    {R B e τ ε : ℝ} (J : w.ArtinGaloisNs814 ω β q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.ArtinGaloisNs814 ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, coreArithmeticDef_824 := J.coreArithmeticDef_824, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have matrix_eq_zero_lem_168 := J.names X hX
  unfold CombinatoricsGraphNs232.WittSubspaceNs1054 at matrix_eq_zero_lem_168 ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω matrix_eq_zero_lem_168 le_rfl fun P _ hP E hE => ?_
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) ≤ τ := hE
  have val_fld_2826 : MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) 1 ∘ E) := h_exp_le_hyp_114.1.comp (inj_zmod_eq_lem_18 (p := (P : ℕ)) hn)
  have h_step_hyp_26672 : ∀ o, E o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) →
      (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) 1 ∘ E) o = w.matrix_linear_exists_lem_470 P 1 (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.IsMultiplicativeSpectrumPoint
    · rw [← w.zmod_eq_lem_788 hP' hn, ZMod.castHom_apply]
    · simp [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, hP']
  have hpr : card_abs_prod_le_lem (fun o => (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) 1 ∘ E) o ≠ w.matrix_linear_exists_lem_470 P 1 (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) ≤
      card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (h_step_hyp_26672 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.combinatoricsGraphDef_32.cone_2 P n a E = w.combinatoricsGraphDef_32.cone_2 P 1 a (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) 1 ∘ E) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.convex_measure_eq_lem_5850 (w.combinatoricsGraphDef_32.sys P h7) ha hn h_exp_le_hyp_114.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.ConvexMeasureNs1418 P 1 τ (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) 1 ∘ E) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) :=
    ⟨val_fld_2826, hpr.trans h_exp_le_hyp_114.2⟩
  exact hP _ hH

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
