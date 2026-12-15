module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.artin_galois_prop_of_card_lem_80 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.ArtinGaloisNs814 sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, towerBound → ZMod (q i)) (IsConvexMeasureExistsPred82 : ∀ i ∈ s, MatrixLinearNs1134 (Z i)) (V : σ → towerBound → ℤ)
    (hV : ∀ i ∈ s, V (e i) = core_arithmetic_iff_lem_206 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (matrix_linear_eq_zero_lem_1192 : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.ArtinGaloisNs2986 sc a V (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have h_lt_hyp_460 : (0 : ℝ) < G₀ := by linarith
  have h_le_hyp_3900 : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; positivity
  have val_fld_3972 : S ≤ 3 * N * G₀ := by rw [h_step_hyp_43226]; nlinarith
  have h_step_hyp_6958 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_hyp_43226]; positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, h_step_hyp_43226]; nlinarith)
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
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_log_abs_hyp_20] at h_le_hyp_4022 hL
  obtain ⟨AbelianHeightsNs252, h_step_hyp_19364⟩ : ∃ AbelianHeightsNs252 : ℝ, AbelianHeightsNs252 = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have val_fld_5846 : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul val_fld_3972 hL h_le_hyp_4022 (by positivity)
  have h_le_hyp_5970 : 0 ≤ AbelianHeightsNs252 := by
    rw [h_step_hyp_19364]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 h_le_hyp_4022)
    linarith
  have h_step_hyp_44056 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_eq_hyp_7448 : AbelianHeightsNs252 ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left val_fld_5846 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_44056 (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [h_step_hyp_19364]
    linarith
  have h_step_hyp_57512 : 2 * S ≤ sc.G := by
    have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have h_dvd_hyp_186 : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul h_step_hyp_44056 hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_hyp_47444
  have hΛ : 8 * S * N ^ 3 * AbelianHeightsNs252 / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.prop_fld_1558
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_hyp_5776 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_le_hyp_5254 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have prop_fld_854 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_dvd_hyp_186 3
    have h_le_hyp_9204 : S ≤ sc.G := by linarith
    have h_le_hyp_3572 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_le_hyp_9204 prop_fld_854 (by positivity) (by linarith)
    have h_le_hyp_9800 : S * N ^ 3 * AbelianHeightsNs252 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_hyp_3572 h_eq_hyp_7448 h_le_hyp_5970 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * AbelianHeightsNs252 := mul_nonneg (mul_nonneg hS0 (by positivity)) h_le_hyp_5970
    have h_dvd_hyp_98 : S * N ^ 3 * AbelianHeightsNs252 * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul h_le_hyp_9800 h_le_hyp_5776 (by positivity) (by positivity)
    have val_fld_3692 : 0 ≤ sc.G ^ 5 := by positivity
    have h_le_hyp_118 := mul_le_mul_of_nonneg_right h_le_hyp_5254 val_fld_3692
    have e1 : 8 * S * N ^ 3 * AbelianHeightsNs252 * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * AbelianHeightsNs252 * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have matrix_linear_eq_lem_9940 : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_dvd_hyp_98
    rw [matrix_linear_eq_lem_9940] at h_le_hyp_118
    linarith
  have h_eq_hyp_8132 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_log_abs_hyp_20, ← h_step_hyp_19364]; exact hΛ
  obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (IsConvexMeasureExistsPred82 i hi)) (fun i hi => (J i).approx _ (IsConvexMeasureExistsPred82 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_hyp_3900 (by positivity) h_step_hyp_43226 h_eq_hyp_8132
  simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
  rw [← h_log_abs_hyp_20, ← h_step_hyp_19364] at h_eq_hyp_6110
  refine ⟨w.convex_measure_eq_zero_lem_772 s _ fun i hi => (J i).mean _ (IsConvexMeasureExistsPred82 i hi),
    CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) h_eq_hyp_6110 h_step_hyp_57512 h_eq_hyp_7448 (by nlinarith), ?_⟩
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 (Z i)) →
      dist (w.A.primeDef_126 P ((J i).Y (Z i))) (w.cone_2 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (IsConvexMeasureExistsPred82 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_38256
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_step_hyp_34028 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_step_hyp_568) h_step_hyp_34028 ?_
  rintro P _ ⟨hn, hm⟩ E hE h_le_hyp_11556
  have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 hE
  rw [← w.convex_measure_eq_of_prime_zmod_lem_46 P sc.n a ha E hE s e he ha0]
  calc dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i))) (core_arithmetic_prop_lem_1546 s fun i => w.cone_2 P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i))) (core_arithmetic_prop_lem_1546 s fun i => w.A.primeDef_126 P ((J i).Y (Z i))) +
          dist (core_arithmetic_prop_lem_1546 s fun i => w.A.primeDef_126 P ((J i).Y (Z i)))
            (core_arithmetic_prop_lem_1546 s fun i => w.cone_2 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.primeDef_126 P ((J i).Y (Z i))) (w.cone_2 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (sum_le_lem_206 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨h_eq_hyp_4118 (e i), ?_⟩
        rw [← hV i hi]
        exact h_le_hyp_11556 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem CombinatoricsGraphNs232.ArtinGaloisNs2986.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → ℤ}
    {x : w.A.M.F} (h : w.ArtinGaloisNs2986 sc a V x) (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : convexMeasureDef_312) :
    w.ArtinGaloisNs2986 sc a (fun α => convex_measure_eq_lem_1760 g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 g, ?_⟩, ?_⟩
  · rw [(convex_measure_eq_lem_924 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE h_le_hyp_11556
    have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := convex_measure_prop_of_zmod_lem_218 hE
    set E' : σ → towerBound → ZMod ((P : ℕ) ^ sc.n) := fun α => convex_measure_eq_lem_1760 g⁻¹ (E α) with h_step_hyp_41954
    have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω := hE.convex_measure_eq_lem_1760 g⁻¹
    have h_le_hyp_1368 : ∀ α, convex_measure_eq_lem_1760 g (E' α) = E α := fun α => CombinatoricsGraphNs104.convex_measure_eq_lem_930 g (E α)
    have h_step_hyp_38644 : ∀ α, card_abs_prod_le_lem (fun ω => E' α ω ≠ matrixLinearDef_666 _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ matrixLinearDef_666 _ (V α) ω) :=
        (Loc.mvpoly_poly_eq_lem_28 ((h_eq_hyp_4118 α).1.convex_measure_eq_lem_1760 g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← convex_measure_eq_lem_3330 g hloc]
      have e1 : convex_measure_eq_lem_1760 g (fun ω => E' α ω ≠ matrixLinearDef_666 _ (V α) ω) = fun ω => convex_measure_eq_lem_1760 g (E' α) ω ≠ matrixLinearDef_666 _ (convex_measure_eq_lem_1760 g (V α)) ω := rfl
      rw [e1, h_le_hyp_1368 α]
      exact h_le_hyp_11556 α
    have h1 := hQ E' h_exp_le_hyp_114 h_step_hyp_38644
    have hcone : ∀ α, w.cone_2 P sc.n (a α) (E α) = g • w.cone_2 P sc.n (a α) (E' α) := by
      intro α
      simp only [CombinatoricsGraphNs232.cone_2]
      split_ifs with h7
      · rw [← (w.core P).convex_measure_eq_lem_3386 g, (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).eqv g (E' α) ((h_eq_hyp_4118 α).convex_measure_eq_lem_1760 g⁻¹), h_le_hyp_1368 α]
      · exact (convex_measure_eq_zero_lem_972 g).symm
    have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) =
        g • core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E' α) := by
      rw [abs_eq_lem_178]; simp only [hcone]
    rw [convex_measure_eq_lem_3732 P g x, prod_prop_lem, _root_.dist_smul]
    exact h1

theorem CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → towerBound → ℤ} {x x' : w.A.M.F} (h : w.ArtinGaloisNs2986 sc a V x) (h' : w.ArtinGaloisNs2986 sc a V' x')
    (h_exp_le_hyp_62 : ∀ α, card_abs_prod_le_lem (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.core_arithmetic_lt_lem_244
  have he := sc.polynomial_rings_lt_lem_40
  have key : sc.ω.ConvexMeasureNs2124 (1 / 10 + 1 / 10) fun P => dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, h_le_hyp_11556⟩ := artin_galois_ne_lem_14 P hP
    have h1 := hx E hE fun α => (h_le_hyp_11556 α).trans (by linarith)
    have h2 := hx' E hE fun α => (convex_measure_ne_of_zmod_lem_12 (E α) (V α) (V' α)).trans (by linarith [h_le_hyp_11556 α, h_exp_le_hyp_62 α])
    calc dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x')
        ≤ dist (w.A.primeDef_126 P x) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) +
            dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) (w.A.primeDef_126 P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.artin_galois_le_lem_1846; have := sc.polynomial_rings_le_lem_1844; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.sqrt_le_of_card_lem hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := convex_measure_lt_lem_108 sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end AnalyticZeroFree
