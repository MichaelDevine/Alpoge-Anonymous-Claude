module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodNePrime
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe192
public import Proofs.CoreArithmetic.CoreArithmeticNs3940PolynomialRingsLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_prime_lem_8 {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (h_mem_hyp_342 : w.ConvexMeasureNs74 sc.ω S sc.n s β q B e') (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, ConvexMeasureNs1910 sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ tau_2 S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (matrix_linear_eq_zero_lem_1192 : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.artinGaloisDef_1328 ≤ sc.T)
    (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 (fun o α => X α o)) :
    w.ConvexMeasureNs14 (w.IsZmodEqPred2 J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have h_le_hyp_1950 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 := h_ideal_eq_hyp_18.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have h_dvd_hyp_186 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.polynomial_rings_le_lem_1844
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.prop_fld_2020
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ sc.G := hc.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_6002 : (Fintype.card w.D : ℝ) ≤ sc.G := hdc.trans polyCoeffSumDef_2
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 (X α) := fun α => (convex_measure_iff_lem_316.mp hX).1 α
  have hIn : w.ArtinGaloisNs846 sc.ω := (J (Classical.arbitrary σ)).artin_galois_le_lem_506
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfm, hfy⟩ := h_mem_hyp_342 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (core_arithmetic_eq_zero_lem_46 P)) hfm
  set I : ℝ := N * sc.G + w.artinGaloisDef_1328 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) with h_step_hyp_26416
  have hI : sc.e * I ≤ sc.G ^ 7 := CoreArithmeticNs3940.polynomial_rings_le_lem hG he0 he1 hN1 h_dvd_hyp_186 hc0 polyCoeffSumDef_2
  have hI0 : 0 ≤ I := by
    have hq : 1 ≤ 2 * (N * (sc.G + 2)) / sc.e := by
      rw [le_div_iff₀ he0]; nlinarith
    have := Real.log_nonneg hq
    positivity
  obtain ⟨h_step_hyp_38004, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) le_rfl h_le_hyp_1950
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => ((J α).coreArithmeticDef_824 _ (h_step_hyp_7040 α)).integrable_integral_eq_of_tendsto_lem) (fun α _ => (J α).approx _ (h_step_hyp_7040 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (CoreArithmeticNs3940.core_arithmetic_le_lem_3610 hG he0 he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558 (by linarith) h_le_hyp_6002 hI0 hI)
  simp only [one_smul] at h_step_hyp_38004 hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P₀ hP₀
    have diff_on_diff_exists_lem_8 : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := ConvexMeasureNs10.convex_measure_le_of_prime_sum_lem sc.ω core_arithmetic_eq_zero_lem_46 (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (h_step_hyp_7040 α))
  have h_step_hyp_55342 : sc.ω.ConvexMeasureNs2124 (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.zmodZmodDef P y) (w.zmodZmodDef P (w.IsZmodEqPred2 J X)) ≤ η := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, h_step_hyp_38256⟩, h_step_hyp_54798⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn (Finset.mem_coe.mpr hP)
    have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_step_hyp_49020
    have h_mem_hyp_3346 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      have h2 := (J α).hat
      have h3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (pow_nonneg h_mem_hyp_2608 _) core_arithmetic_eq_lem_3242
      linarith
    have polynomial_rings_eq_lem_1442 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := h_mem_hyp_3346 α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [polynomial_rings_eq_lem_1442 α, sc.core_arithmetic_lt_lem_244]
      exact_mod_cast h'
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := zmod_ne_of_prime_lem_2 w (β := β) hX hSp (n := sc.n) hm
    have h_mem_hyp_1912 : ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P sc.n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o))) ≤ sc.τ := fun α => by
      refine (h_step_hyp_29080 α).trans ?_
      rw [div_le_iff₀ (polynomial_rings_eq_lem_1442 α)]
      push_cast
      nlinarith [h_mem_hyp_3346 α, sc.core_arithmetic_lt_lem_244, polynomial_rings_eq_lem_1442 α]
    have h_step_hyp_41114 : w.CombinatoricsGraphNs150 P sc.n (tau_2 S) E (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) :=
      ⟨h_step_hyp_57612, fun α => (h_mem_hyp_1912 α).trans hτ⟩
    have hIs : ∀ α, w.ConvexMeasureNs1418 P sc.n sc.τ (E α) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) :=
      fun α => ⟨(convex_measure_iff_lem_316.mp h_step_hyp_57612).1 α, h_mem_hyp_1912 α⟩
    have h1 : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) ≤ f P := hfy P hP E h_step_hyp_41114
    have h2 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E) ≤ r₁ := by
      have hsq := w.sum_eq_of_prime_zmod_lem_2 h_step_hyp_8564 (hst P hP) (fun α => (J α).convex_measure_eq_lem_2594) h_step_hyp_57612
      have hdist : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E) =
          Real.sqrt (∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.log_le_of_prime_lem_30 _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α))) ≤
        N * sc.e := by
      calc dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.combinatoricsGraphDef_32.cone_2 P sc.n (a α) (E α)) (w.zmodZmodDef P ((J α).Y (X α))) :=
            sum_le_lem_206 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            exact (dist_comm _ _).trans_le (h_step_hyp_38256 α (Finset.mem_univ α) (E α) (hIs α))
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α))) (w.zmodZmodDef P (w.IsZmodEqPred2 J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact h_step_hyp_54798
    have h2' : @dist ((w.A.res P).M.F) _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E) ≤ r₁ := h2
    have h_eq_hyp_9622 : @dist ((w.A.res P).M.F) _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E)
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α))) ≤ N * sc.e := h3
    have h_eq_hyp_6180 := dist_triangle4 (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n a E)
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α)))
    have h_eq_hyp_7940 := dist_triangle (w.zmodZmodDef P y) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.zmodZmodDef P ((J α).Y (X α)))
      (w.zmodZmodDef P (w.IsZmodEqPred2 J X))
    rw [hη]
    linarith
  have h_sum_hyp_224 : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_hyp_1738 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h_eq_hyp_7502 := CoreArithmeticNs3940.core_arithmetic_le_lem_2760 hG he0 he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558 hB (by linarith) h_le_hyp_6002 hc0 polyCoeffSumDef_2 hI0 hI
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (Fintype.card w.D : ℝ) * (B + I + w.artinGaloisDef_1328 * (2 * (N * (sc.G + 2)) + 1) *
        (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [h_sum_hyp_224]; linarith
  have hx : w.ConvexMeasureNs14 y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have val_fld_3972 : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by
    have h : sc.G + 2 ≤ N * (sc.G + 2) := le_mul_of_one_le_left (by linarith) hN1
    linarith only [hR, h, he1, he0, hG]
  have h_le_hyp_7528 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.sqrt_le_of_card_lem hx h_step_hyp_38004 (by positivity) val_fld_3972 h_le_hyp_7528 hK sc.ω hIn h_step_hyp_55342 hε
  have h_eq_hyp_4650 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_eq_hyp_4650] at key
  have h_lt_hyp_1716 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.IsZmodEqPred2 J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.IsZmodEqPred2 J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have h_le_hyp_13202 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        sqrt_le_lem_192 h_lt_hyp_1716 (min_le_left _ _) (min_le_right _ _) hN1 matrix_linear_eq_lem_13028 he0 he1 hNe he'0 matrix_linear_eq_zero_lem_1192

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
