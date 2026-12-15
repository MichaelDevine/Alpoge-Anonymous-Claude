module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ArtinGalois.ArtinGaloisNs710ConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.QuantitativeLogExists22
public import Proofs.ArtinGalois.QuantitativeZmodNePrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem ArtinGaloisNs3200.exit {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 sc.ω S G) (hc : w.artinGaloisDef_1328 ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_hyp_240 : sc.e ≤ S⁻¹ ^ 14) (h_le_hyp_8974 : sc.τ ≤ tau_2 S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ArtinGaloisNs1154 sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_le_hyp_5606 : c₀ ≤ 1) (h_step_hyp_29188 : (c₀ : ℝ)⁻¹ ≤ S)
    (h_log_height_hyp_40 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ConvexMeasureShapesNs sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), AnalyticZeroFree.Cone.finrankSubmoduleLogDef (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : ArtinGaloisNs3200 w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α), MatrixLinearNs1134 (fun o α => X α o) →
      w.ConvexMeasureNs14 (w.artinGaloisDef_958 J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := hreg.1.2.1
  have h_le_hyp_8320 : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.ArtinGaloisNs846 sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_le_hyp_7924 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_mem_hyp_3180 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_1344
  have h_le_hyp_10030 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have h_lt_hyp_626 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_1150 : tau_2 S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ h_le_hyp_10030 (by linarith)
  have hτ1 : sc.τ ≤ 1 := h_le_hyp_8974.trans h_le_hyp_1150
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', h_mem_hyp_1130, h_step_hyp_480⟩ := ArtinGaloisNs710.artin_galois_prop_of_card_lem_88 hreg hc hST h_lt_hyp_240 h_le_hyp_8974 J h_log_height_hyp_40 X hX
  set MatrixLinearNs1520 : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with h_nat_deg_hyp_62
  have h_le_hyp_4410 : G ^ 2 ≤ MatrixLinearNs1520 := le_max_right _ _
  have h_le_hyp_11280 : (100 : ℝ) ≤ MatrixLinearNs1520 := by linarith
  have h_le_hyp_4178 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]) (by norm_num)
    nlinarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have h_le_hyp_346 : w.artinGaloisDef_1328 ≤ MatrixLinearNs1520 := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.polynomial_rings_le_lem_1844]
  have h_le_hyp_744 : 1 / MatrixLinearNs1520 ≤ S⁻¹ ^ 6 := by
    have core_arithmetic_eq_lem_23628 : S ^ 6 ≤ MatrixLinearNs1520 := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) core_arithmetic_eq_lem_23628
  have h_le_hyp_10266 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one h_le_hyp_10030 (by linarith) (by norm_num)
  have prop_fld_1244 : 0 ≤ S⁻¹ ^ 6 := by positivity
  have h_le_hyp_2508 : S ^ 3 / c₀ ≤ MatrixLinearNs1520 := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_step_hyp_29188 (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_hyp_22250 : B / c₀ ≤ MatrixLinearNs1520 := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB h_step_hyp_29188 (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 h_lt_hyp_626.le
      linarith
  have h_step_hyp_37832 : sc.G ^ 2 * S ^ 20 ≤ MatrixLinearNs1520 := le_max_left _ _
  have hΛ : MatrixLinearNs1520 ^ 10 ≤ sc.ω.Λ := by
    have h_step_hyp_6306 : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) h_le_hyp_8320
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left h_lt_hyp_240 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have h_le_hyp_7142 : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.prop_fld_1558
      have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [h_nat_deg_hyp_62, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := log_exists_lem_22 w sc.ω hIn h_le_hyp_11280 h_le_hyp_346 h_le_hyp_744 (by linarith) h_le_hyp_2508 h_step_hyp_37832 h_step_hyp_22250 h_step_hyp_37832 hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := ConvexMeasureNs10.convex_measure_le_of_prime_sum_lem sc.ω core_arithmetic_eq_zero_lem_46 (K := 3 * e + c₀ / 8) hK hfm
  have h_le_hyp_12408 : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, h_le_hyp_8214⟩, hxP⟩ :=
    ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hMf hMb) h_step_hyp_480) (by linarith)
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_step_hyp_49020
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have h_step_hyp_14214 : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) h_le_hyp_8702
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 h_step_hyp_14214)
  have h_step_hyp_19758 : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one h_step_hyp_14214.le).le
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    have h_eq_hyp_32 : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ h_le_hyp_8702]; linarith
    have h_step_hyp_48100 : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have h_step_hyp_13094 : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ h_le_hyp_8702]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul h_mem_hyp_3346 hceil (by positivity) (pow_nonneg h_mem_hyp_2608 _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left h_step_hyp_48100 (pow_nonneg h_mem_hyp_2608 _)
        _ ≤ q α := h_step_hyp_13094
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, h_finrank_le_hyp_168⟩ := w.card_zmod_eq_of_prime_lem_6 hSp sc.n Q hPQ h_step_hyp_19758 X hX
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have h_ne_zero_hyp_1918 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le h_step_hyp_14214 hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ h_le_hyp_8702] at hc; linarith
    nlinarith
  have h_mem_hyp_1912 : w.IsPrimeZmodPropPred2 P sc.n sc.τ E (fun α => w.artinGaloisDef_1058 1 (X α)) :=
    ⟨h_finrank_le_hyp_168.1, fun α τ' => (h_finrank_le_hyp_168.2 α τ').trans h_sum_hyp_8⟩
  have h_log_le_hyp_294 : w.CombinatoricsGraphNs150 P sc.n (tau_2 S) E (zmodZmodDef_186 w X) := ⟨by convert h_finrank_le_hyp_168.1, fun i => (h_mem_hyp_1912.2 i.1 i.2).trans h_le_hyp_8974⟩
  have h1 : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert h_log_le_hyp_294)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => c₀ • s P i) E = c₀ • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E :=
    AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_190 w.combinatoricsGraphDef_32 P h7 (hs.1 P hP).1 c₀ (by convert h_finrank_le_hyp_168.1)
  have h5 : dist (w.zmodZmodDef P (c₀⁻¹ • y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E = c₀⁻¹ • (c₀ • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.zmodZmodDef P (c₀⁻¹ • y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.matrix_linear_eq_lem_886, e1, ← polynomial_rings_eq_of_mvpoly_poly_lem_560]
      exact CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.sum_eq_of_prime_zmod_lem_2 h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).convex_measure_eq_lem_2594) (by convert h_finrank_le_hyp_168.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E h_mem_hyp_1912)
  have h4 : dist (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) (w.zmodZmodDef P x') ≤ S⁻¹ :=
    (w.prime_le_lem_62 P _ _).trans (by rw [dist_comm]; exact h_mem_hyp_1130)
  have h_step_hyp_6076 : @dist ((w.A.res P).M.F) _ (w.zmodZmodDef P (c₀⁻¹ • y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E)
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have h_eq_hyp_9622 : @dist ((w.A.res P).M.F) _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.zmodZmodDef P (c₀⁻¹ • y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (s P) E)
    (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (fun i => a i.1 i.2) E) (w.zmodZmodDef P (w.artinGaloisDef_958 J X))
  have polynomial_rings_eq_lem_2624 := dist_triangle (w.zmodZmodDef P (c₀⁻¹ • y)) (w.zmodZmodDef P (w.artinGaloisDef_958 J X)) (w.zmodZmodDef P x')
  have h_step_hyp_26672 : dist (w.zmodZmodDef P (c₀⁻¹ • y)) (w.zmodZmodDef P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have polynomial_rings_le_lem_24 := dist_triangle (c₀⁻¹ • y) x' (w.artinGaloisDef_958 J X)
  linarith [h_le_hyp_8214.2]

end ArtinDedekindLSeries.ArtinGaloisNs38
