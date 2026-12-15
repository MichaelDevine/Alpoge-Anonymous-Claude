module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

private theorem artin_galois_ne_lem_32 {β γ : Type} (E : towerBound → β) (f : γ → β) (V V' : towerBound → γ) :
    card_abs_prod_le_lem (fun o => E o ≠ f (V' o)) ≤ card_abs_prod_le_lem (fun o => E o ≠ f (V o)) + card_abs_prod_le_lem (fun o => V o ≠ V' o) := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {o | E o ≠ f (V' o)} ≤ CoreArithmeticInjNs2.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ CoreArithmeticInjNs2.real {o | E o ≠ f (V o)} + CoreArithmeticInjNs2.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem CombinatoricsGraphNs232.artin_galois_prop_of_prime_zmod_lem_12 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : ν → towerBound → 𝓞 L} (h : w.IsPrimeZmodPropPred2 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : MatrixLinearNs1134 (E i) :=
  AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 h.1 i

open Classical in
private theorem CombinatoricsGraphNs232.artin_galois_eq_of_prime_zmod_lem_14 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : ν → towerBound → 𝓞 L} (h : w.IsPrimeZmodPropPred2 P n ε E V) (g : convexMeasureDef_312) :
    MatrixLinearNs1134 fun o i => convex_measure_eq_lem_1760 g⁻¹ (E i) o :=
  h.1.convex_measure_eq_lem_1760 g⁻¹

theorem CombinatoricsGraphNs232.artin_galois_prop_of_card_lem_80 {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.ArtinGaloisNs814 sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.ArtinGaloisNs846 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)) (IsConvexMeasureExistsPred82 : ∀ i ∈ s, MatrixLinearNs1134 (Z i)) (V : ν → towerBound → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.artinGaloisDef_1058 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (matrix_linear_eq_zero_lem_1192 : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.ArtinGaloisNs2986 sc a V (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i)) := by
  rename_i h_exists_hyp_268 _
  clear h_exists_hyp_268
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have h_lt_hyp_460 : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_le_hyp_6306 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le log_le_fld_16
  have h_le_hyp_3900 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; positivity
  have val_fld_3972 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_step_hyp_43226]
    linarith
  have h_step_hyp_6958 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_hyp_43226]; positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_step_hyp_43226]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_log_ne_zero_hyp : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_le_hyp_1950 hN'
        _ = sc.T := Real.log_exp _
    have core_arithmetic_eq_lem_23628 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_step_hyp_6958
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_le_hyp_1950).ne' (div_pos h_lt_hyp_460 he₀).ne',
            Real.log_mul (by norm_num) h_le_hyp_1950.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨MatrixLinearNs1324, h_log_abs_hyp_20⟩ : ∃ MatrixLinearNs1324 : ℝ, MatrixLinearNs1324 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_log_abs_hyp_20] at h_le_hyp_4022 hL
  obtain ⟨AbelianHeightsNs252, h_step_hyp_19364⟩ : ∃ AbelianHeightsNs252 : ℝ, AbelianHeightsNs252 = N * G₀ + w.artinGaloisDef_1328 * N * S * MatrixLinearNs1324 := ⟨_, rfl⟩
  have val_fld_5846 : S * MatrixLinearNs1324 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul val_fld_3972 hL h_le_hyp_4022 (by positivity)
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have h_le_hyp_5970 : 0 ≤ AbelianHeightsNs252 := by
    rw [h_step_hyp_19364]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.artinGaloisDef_1328 * (N : ℝ) * (S * MatrixLinearNs1324) := mul_nonneg (by positivity) (mul_nonneg hS0 h_le_hyp_4022)
    nlinarith
  have h_step_hyp_44056 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le log_le_fld_16 (by linarith)
  have h_step_hyp_61424 : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_step_hyp_44056 (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le log_le_fld_16 hG₀) hA
  have h_subset_hyp_160 : N ^ 2 * sc.T * G₀ ≤ w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left h_step_hyp_61424 hc1
  have h_cont_hyp_150 : 50 * (w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀)) = 50 * w.artinGaloisDef_1328 * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have h_eq_hyp_7448 : AbelianHeightsNs252 ≤ sc.G := by
    have h1 : w.artinGaloisDef_1328 * (N : ℝ) * (S * MatrixLinearNs1324) ≤ w.artinGaloisDef_1328 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left val_fld_5846 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀) := hA.trans h_subset_hyp_160
    have h5 : w.artinGaloisDef_1328 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀)) := by ring
    have core_arithmetic_eq_lem_23628 : w.artinGaloisDef_1328 * N * S * MatrixLinearNs1324 = w.artinGaloisDef_1328 * N * (S * MatrixLinearNs1324) := by ring
    rw [h_step_hyp_19364, core_arithmetic_eq_lem_23628]
    linarith
  have h_step_hyp_57512 : 2 * S ≤ sc.G := by linarith
  have h_le_hyp_1356 : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le h_step_hyp_44056 hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_le_hyp_1356 (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have h_dvd_hyp_186 : (N : ℝ) ≤ sc.G := by linarith
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have h_le_hyp_6002 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_hyp_47444
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * AbelianHeightsNs252) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.prop_fld_1558
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_hyp_5776 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_le_hyp_8830 : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have prop_fld_854 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_dvd_hyp_186 3
    have h_le_hyp_9204 : S ≤ sc.G := by linarith
    have h_le_hyp_3572 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_le_hyp_9204 prop_fld_854 (by positivity) (by linarith)
    have h_le_hyp_9800 : S * N ^ 3 * AbelianHeightsNs252 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_hyp_3572 h_eq_hyp_7448 h_le_hyp_5970 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * AbelianHeightsNs252 := mul_nonneg (mul_nonneg hS0 (by positivity)) h_le_hyp_5970
    have h_card_le_hyp_172 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_le_hyp_6002 h_le_hyp_9800 hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252) := mul_nonneg (by positivity) hX
    have h_dvd_hyp_98 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul h_card_le_hyp_172 h_le_hyp_5776 (by positivity) (by positivity)
    have val_fld_5570 : 0 ≤ sc.G ^ 6 := by positivity
    have h_le_hyp_118 := mul_le_mul_of_nonneg_right h_le_hyp_8830 val_fld_5570
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * AbelianHeightsNs252) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * AbelianHeightsNs252) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have matrix_linear_eq_lem_9940 : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_dvd_hyp_98
    rw [matrix_linear_eq_lem_9940] at h_le_hyp_118
    linarith
  have h_eq_hyp_8132 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_log_abs_hyp_20, ← h_step_hyp_19364]; exact hΛ
  obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).coreArithmeticDef_824 _ (IsConvexMeasureExistsPred82 i hi)).integrable_integral_eq_of_tendsto_lem) (fun i hi => (J i).approx _ (IsConvexMeasureExistsPred82 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_hyp_3900 (by positivity) h_step_hyp_43226 h_eq_hyp_8132
  simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
  rw [← h_log_abs_hyp_20, ← h_step_hyp_19364] at h_eq_hyp_6110
  refine ⟨w.convex_measure_eq_zero_lem_772 s _ fun i hi => ((J i).coreArithmeticDef_824 _ (IsConvexMeasureExistsPred82 i hi)).integrable_integral_eq_of_tendsto_lem,
    CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_eq_hyp_6110 h_step_hyp_57512 h_eq_hyp_7448 (by linarith), ?_⟩
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e i).2) (Z i o)) →
      dist (w.zmodZmodDef P ((J i).Y (Z i))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (IsConvexMeasureExistsPred82 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_38256
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_norm_lt_hyp_12 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have h_step_hyp_34028 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_step_hyp_568) h_step_hyp_34028 ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have h_eq_hyp_4118 := w.artin_galois_prop_of_prime_zmod_lem_12 hE
  have hci := w.convex_measure_eq_of_prime_zmod_lem_46 P sc.n a ha E hE.1 s e he ha0
  have h_eq_hyp_4374 : ∀ i ∈ s, card_abs_prod_le_lem (fun o => E (e i) o ≠ w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.matrix_linear_exists_lem_470 P sc.n) (w.artin_galois_eq_lem_4820 (e i).2 (Z i) o)
  calc dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i))) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i))
      = dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i)))
          (core_arithmetic_prop_lem_1546 s fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i))) (core_arithmetic_prop_lem_1546 s fun i => w.zmodZmodDef P ((J i).Y (Z i))) +
          dist (core_arithmetic_prop_lem_1546 s fun i => w.zmodZmodDef P ((J i).Y (Z i)))
            (core_arithmetic_prop_lem_1546 s fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.zmodZmodDef P ((J i).Y (Z i))) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (sum_le_lem_206 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨h_eq_hyp_4118 (e i), h_eq_hyp_4374 i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have artin_galois_eq_lem_7136 : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem CombinatoricsGraphNs232.ArtinGaloisNs2986.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → towerBound → 𝓞 L} {x : w.W.M.F} (h : w.ArtinGaloisNs2986 sc a V x) (hω : w.ArtinGaloisNs846 sc.ω)
    (ha : ∀ i, ConvexMeasureNs1910 sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : convexMeasureDef_312) :
    w.ArtinGaloisNs2986 sc a (fun α => convex_measure_eq_lem_1760 g (V α)) (g • x) := by
  rename_i h_exists_hyp_268
  clear h_exists_hyp_268
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, CombinatoricsGraphNs232.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(convex_measure_eq_lem_924 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) hM le_rfl ?_
    intro P h_step_hyp_36616 hQ E hE
    have hP : P ∈ w.IsMultiplicativeSpectrumPoint := hω h_step_hyp_36616
    have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := w.artin_galois_prop_of_prime_zmod_lem_12 hE
    set E' : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n) := fun i => convex_measure_eq_lem_1760 g⁻¹ (E i) with h_step_hyp_41954
    have h_le_hyp_1368 : ∀ i, convex_measure_eq_lem_1760 g (E' i) = E i := fun i => CombinatoricsGraphNs104.convex_measure_eq_lem_930 g (E i)
    have h_step_hyp_38644 : w.IsPrimeZmodPropPred2 P sc.n sc.τ E' V := by
      refine ⟨w.artin_galois_eq_of_prime_zmod_lem_14 hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V α o)) :=
        (Loc.mvpoly_poly_eq_lem_28 ((h_eq_hyp_4118 (α, τ')).1.convex_measure_eq_lem_1760 g⁻¹) ((hV α).comp fun v : 𝓞 L => w.matrix_linear_exists_lem_470 P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← convex_measure_eq_lem_3330 g hloc]
      have e1 : convex_measure_eq_lem_1760 g (fun o => E' (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V α o)) =
          fun o => convex_measure_eq_lem_1760 g (E' (α, τ')) o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • convex_measure_eq_lem_1760 g (V α) o) := rfl
      rw [e1, h_le_hyp_1368 (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' h_step_hyp_38644
    have hcone : ∀ i, w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i) = g • w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i) := by
      intro i
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2]
      split_ifs with h7
      · rw [← (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_3386 g,
          (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.combinatoricsGraphDef_32.sys P h7) (ha i)).eqv g (E' i) ((h_eq_hyp_4118 i).convex_measure_eq_lem_1760 g⁻¹), h_le_hyp_1368 i]
      · exact (convex_measure_eq_zero_lem_972 g).symm
    have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) =
        g • core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i) := by
      rw [abs_eq_lem_178]; simp only [hcone]
    rw [w.artin_galois_eq_lem_4642 hP g x]
    calc dist (g • w.zmodZmodDef P x) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i))
        = dist (g • w.zmodZmodDef P x) (g • core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.zmodZmodDef P x) z) prod_prop_lem
      _ = dist (w.zmodZmodDef P x) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → towerBound → 𝓞 L} {x x' : w.W.M.F}
    (h : w.ArtinGaloisNs2986 sc a V x) (h' : w.ArtinGaloisNs2986 sc a V' x') (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ sc.T)
    (h_exp_le_hyp_62 : ∀ α, card_abs_prod_le_lem (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i h_exists_hyp_268
  clear h_exists_hyp_268
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.core_arithmetic_lt_lem_244
  have he := sc.polynomial_rings_lt_lem_40
  have key : sc.ω.ConvexMeasureNs2124 (1 / 10 + 1 / 10) fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11556⟩ := artin_galois_ne_lem_14 P hP
    have h1 := hx E ⟨h_step_hyp_57612, fun α τ' => (h_le_hyp_11556 α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨h_step_hyp_57612, fun α τ' =>
      (artin_galois_ne_lem_32 (E (α, τ')) (fun v => w.matrix_linear_exists_lem_470 P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [h_le_hyp_11556 α τ', h_exp_le_hyp_62 α])⟩
    calc dist (w.zmodZmodDef P x) (w.zmodZmodDef P x')
        ≤ dist (w.zmodZmodDef P x) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) +
            dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) (w.zmodZmodDef P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.artin_galois_le_lem_1846; have := sc.polynomial_rings_le_lem_1844; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.sqrt_le_of_card_lem hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := convex_measure_lt_lem_108 w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end AnalyticZeroFree.Field.Quantitative
