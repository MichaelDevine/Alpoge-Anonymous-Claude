module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField

section WittSubspaceNs1140
variable {L : Type} [Field L] [NumberField L] {w : CoreArithmeticInjNs2 L} {q : ℕ}

theorem artin_galois_eq_zero_lem_590 (hR : PadicValValStruct2) (hw : Over w q) : matrix_linear_eventually_lem_124 w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem artin_galois_eq_lem_4562 (hR : PadicValValStruct2) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    matrix_linear_eventually_lem_124 w q y⁻¹ = -matrix_linear_eventually_lem_124 w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, artin_galois_eq_zero_lem_590 hR hw] at h
  linarith

theorem artin_galois_eq_lem_9498 (hR : PadicValValStruct2) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    matrix_linear_eventually_lem_124 w q (y ^ n) = n * matrix_linear_eventually_lem_124 w q y := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_590 hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_6488 (hR : PadicValValStruct2) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    matrix_linear_eventually_lem_124 w q (y ^ n) = n * matrix_linear_eventually_lem_124 w q y := by
  cases n with
  | ofNat m => simp [artin_galois_eq_lem_9498 hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, artin_galois_eq_lem_4562 hR hw (pow_ne_zero _ hy), artin_galois_eq_lem_9498 hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem artin_galois_eq_lem_8228 (hR : PadicValValStruct2) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    matrix_linear_eventually_lem_124 w q (y / z) = matrix_linear_eventually_lem_124 w q y - matrix_linear_eventually_lem_124 w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), artin_galois_eq_lem_4562 hR hw hz]
  ring

end WittSubspaceNs1140

open Classical in
theorem artin_galois_prop_of_galois_lem_36 (hFI : GaloisStruct26) (h_mem_hyp_3058 : PadicValAbsStruct) (h_prime_eq_hyp_12 : PadicValValStruct2) (h_step_hyp_34740 : IsAbsExistsPred134)
    {Φ B : Type} {s A l c W D₀ CoreArithmeticNs966 δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (absDef_232 : B → Φ) {β₀ : B} {w : CoreArithmeticInjNs2 L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + CoreArithmeticNs966 ≤ A) (core_arithmetic_eq_lem_15176 : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (h_nat_deg_hyp_74 : ¬ (q : ℤ) ∣ E → ∀ i, ArtinGaloisNs1938 w (x (fr β₀ i))) :
    ∃ (f : WittSubspaceNs338 B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.mvpolyPolyIdealDef_196 i)) ≤ 1) ∧
        (l : ℝ) * (matrix_linear_eventually_lem_124 w q (x (absDef_232 β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          matrix_linear_eventually_lem_124 w q (x (absDef_232 f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.sumDef_144 l c W)) - 1 -
            if f.2.1 = 0 then 0 else (CoreArithmeticNs966 : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := h_prime_eq_hyp_12 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, matrix_linear_eventually_lem_124 w q (x (inv a)) = -matrix_linear_eventually_lem_124 w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, artin_galois_eq_zero_lem_590 h_prime_eq_hyp_12 hw] at h
    linarith
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a, |matrix_linear_eventually_lem_124 w q (x a)| ≤ padicValInt q v := fun a =>
    h_mem_hyp_3058 L w q v (x a) (x (inv a)) hw core_arithmetic_eq_lem_15176 (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 core_arithmetic_eq_lem_15176) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_15176
  have h_step_hyp_27410 : matrix_linear_eventually_lem_124 w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast core_arithmetic_eq_lem_15176), padicValRat.of_int]
    norm_cast
  have h_padic_val_le_hyp_2 : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have core_arithmetic_mem_lem_832 : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 h_padic_val_le_hyp_2
  have zmodDef_48 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ matrix_linear_eventually_lem_124 w q y) := fun y hy => (h3 y hy).1
  have h_val_le_hyp_32 : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → matrix_linear_eventually_lem_124 w q (x (absDef_232 β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * matrix_linear_eventually_lem_124 w q (x (absDef_232 β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have h_le_hyp_6554 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [artin_galois_eq_lem_8228 h_prime_eq_hyp_12 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_le_hyp_6554)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ h_le_hyp_6554), artin_galois_eq_lem_9498 h_prime_eq_hyp_12 hw (hx0 _),
      artin_galois_eq_lem_9498 h_prime_eq_hyp_12 hw hP0, artin_galois_eq_lem_9498 h_prime_eq_hyp_12 hw h_le_hyp_6554, h_step_hyp_27410, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [zmodDef_48 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), h_step_hyp_27410]
    linarith [(abs_le.1 (supp_coeff_le_of_mvpoly_poly_lem_80 y)).1]
  have h_step_hyp_25710 : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [zmodDef_48 _ hP0, h_step_hyp_27410]
    positivity
  by_cases h_step_hyp_23306 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, matrix_linear_eventually_lem_124 w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (h_nat_deg_hyp_74 h_step_hyp_23306.2.1 i)
    choose e he using hint
    have abs_exists_lem_488 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := supp_coeff_le_of_mvpoly_poly_lem_80 (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have h_step_hyp_44916 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (abs_exists_lem_488 i)
      have hA' := h_step_hyp_23306.1
      constructor <;> omega
    obtain ⟨f, hf1, h_lt_hyp_1162, hfe⟩ : ∃ f : WittSubspaceNs338 B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.mvpolyPolyIdealDef_196 i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, h_step_hyp_44916 i⟩), rfl, rfl, fun _ => rfl⟩
    have h_step_hyp_53196 : f.expDef_4 = 0 := by rw [WittSubspaceNs338.expDef_4, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨h_lt_hyp_1162, by omega, by rw [hf1]; decide, fun _ => ⟨h_step_hyp_23306.2.2, h_step_hyp_23306.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst h_lt_hyp_1162
    intro u hu hku
    have h_le_hyp_6554 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : matrix_linear_eventually_lem_124 w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, h_step_hyp_25710, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [zmodDef_48 _ h_le_hyp_6554, hUo]
      norm_num
    · rw [h_step_hyp_53196, hfe i, zmodDef_48 _ (mul_ne_zero (zpow_ne_zero _ h_le_hyp_6554) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_le_hyp_6554) (hx0 _), artin_galois_eq_lem_6488 h_prime_eq_hyp_12 hw h_le_hyp_6554, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, zmodDef_48 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_le_hyp_6554)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_le_hyp_6554), artin_galois_eq_lem_6488 h_prime_eq_hyp_12 hw h_le_hyp_6554, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.mvpolyPolyIdealDef_196 = 0
      · have mvpoly_poly_ideal_exists_lem_42 : f.sumDef_144 l c W = 0 := by rw [WittSubspaceNs338.sumDef_144, ite_eq_left hf1, ite_eq_left hz]
        rw [mvpoly_poly_ideal_exists_lem_42]
        push_cast
        linarith
      · have coeff_ne_zero_of_val_lem : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro core_arithmetic_eq_lem_7230
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (core_arithmetic_eq_lem_7230 i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.mvpolyPolyIdealDef_196 i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.mvpolyPolyIdealDef_196 i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := abs_exists_lem_488 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have mvpoly_poly_ideal_exists_lem_42 : f.sumDef_144 l c W ≤ l + c + s * padicValInt q v := by
          rw [WittSubspaceNs338.sumDef_144, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have h_le_hyp_8462 : (f.sumDef_144 l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast mvpoly_poly_ideal_exists_lem_42
        rw [ite_eq_right coeff_ne_zero_of_val_lem]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have h_eq_hyp_678 : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have h_le_hyp_6174 : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have core_arithmetic_eq_lem_1694 : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have h_eq_hyp_7540 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ matrix_linear_eventually_lem_124 w q (x (fr β₀ i)) - e * k ∧
        matrix_linear_eventually_lem_124 w q (x (fr β₀ i)) - e * k < k :=
      fun i => h_step_hyp_34740 _ _ _ W hW (supp_coeff_le_of_mvpoly_poly_lem_80 _) (by exact_mod_cast h_eq_hyp_678)
    choose e he1 matrix_linear_eq_lem_6442 h_eq_hyp_1590 using h_eq_hyp_7540
    have h_step_hyp_44916 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, h_lt_hyp_1162, hfe⟩ : ∃ f : WittSubspaceNs338 B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.mvpolyPolyIdealDef_196 i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, h_step_hyp_44916 i⟩), rfl, rfl, fun _ => rfl⟩
    have core_arithmetic_eq_zero_lem_46 : f.2.1 ≠ 0 := by rw [hf1]; decide
    have h_step_hyp_53196 : f.expDef_4 = 1 := by rw [WittSubspaceNs338.expDef_4, ite_eq_right core_arithmetic_eq_zero_lem_46]
    refine ⟨f, k, fun _ => ⟨h_lt_hyp_1162, core_arithmetic_eq_lem_1694, by rw [hf1]; decide, fun h => absurd h core_arithmetic_eq_zero_lem_46, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact h_step_hyp_23306 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst h_lt_hyp_1162
    intro u hu hku
    have h_le_hyp_6554 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : matrix_linear_eventually_lem_124 w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have h_mem_hyp_1310 : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast h_le_hyp_6174
    have hA' : (W : ℝ) + CoreArithmeticNs966 ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, h_step_hyp_25710, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [zmodDef_48 _ h_le_hyp_6554, hUo]
      positivity
    · rw [h_step_hyp_53196, hfe i, zmodDef_48 _ (mul_ne_zero (zpow_ne_zero _ h_le_hyp_6554) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ h_le_hyp_6554) (hx0 _), artin_galois_eq_lem_6488 h_prime_eq_hyp_12 hw h_le_hyp_6554, hUo, hinv]
      push_cast
      linarith [h_eq_hyp_1590 i]
    · rw [hfe i, zmodDef_48 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ h_le_hyp_6554)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ h_le_hyp_6554), artin_galois_eq_lem_6488 h_prime_eq_hyp_12 hw h_le_hyp_6554, hUo]
      push_cast
      linarith [matrix_linear_eq_lem_6442 i]
    · have mvpoly_poly_ideal_exists_lem_42 : f.sumDef_144 l c W = W := by rw [WittSubspaceNs338.sumDef_144, ite_eq_right core_arithmetic_eq_zero_lem_46]
      rw [ite_eq_right core_arithmetic_eq_zero_lem_46, ite_eq_right    core_arithmetic_eq_zero_lem_46, hb u _ hu, mvpoly_poly_ideal_exists_lem_42, hku]
      push_cast
      linarith

theorem sum_le_lem_666 {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' matrixDef_724 : ℝ)
    (h_abs_hyp_36 : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * matrixDef_724) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * matrixDef_724 ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum h_abs_hyp_36
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem witt_subspace_eq_lem_1298 : IsWittSubspaceEqPred786 := by
  intro hFI h_mem_hyp_3058 h_prime_eq_hyp_12 h_step_hyp_34740 h_det_hyp_42 hCF h_le_hyp_2146
  unfold CoreArithmeticNs3694
  intro Φ B _ s A l c W D₀ CoreArithmeticNs966 δ L _ _ _ x inv fr absDef_232 w β τ βi v E H hs hW hA core_arithmetic_eq_lem_15176 hE h_mem_hyp_70 hx hwq
  classical
  have combinatorics_graph_ne_zero_lem_98 : 0 ≤ artinGaloisDef v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := combinatorics_graph_ne_zero_lem_98.trans h_mem_hyp_70
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨h_step_hyp_29036, h_step_hyp_35756, combinatoricsGraphDef_556, h_mem_hyp_2442, h_mem_hyp_4312, h_step_hyp_33340, h_step_hyp_44932, heI, h_integrable_hyp_130, h_step_hyp_61212, h_step_hyp_37866, h_mem_hyp_1736, h_sum_hyp_322⟩ :=
    h_le_hyp_2146 Φ s W D₀ l L x inv (fr βi) (absDef_232 βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have h_mem_hyp_410 : ∀ i, combinatoricsGraphDef_556 i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨artin_galois_mem_lem_526, h_step_hyp_26728, h_step_hyp_9492, h_step_hyp_36620⟩ : ∃ artin_galois_mem_lem_526 : WittSubspaceNs338 B s A, artin_galois_mem_lem_526.1 = βi ∧ artin_galois_mem_lem_526.2.1 = 2 ∧ ∀ i, artin_galois_mem_lem_526.mvpolyPolyIdealDef_196 i = combinatoricsGraphDef_556 i :=
    ⟨(βi, 2, fun i => ⟨combinatoricsGraphDef_556 i, h_mem_hyp_410 i⟩), rfl, rfl, fun _ => rfl⟩
  have h_ne_zero_hyp : artin_galois_mem_lem_526.2.1 ≠ 0 := by rw [h_step_hyp_9492]; decide
  have key := fun q : Nat.Primes => artin_galois_prop_of_galois_lem_36 hFI h_mem_hyp_3058 h_prime_eq_hyp_12 h_step_hyp_34740 (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr absDef_232 hs hW hA core_arithmetic_eq_lem_15176 (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls matrix_linear_eq_lem_6312 h_mem_hyp_1784 using key
  obtain ⟨Ps, matrix_linear_le_lem_562, hPs, hsum, hum, zmodDef_48⟩ :=
    h_det_hyp_42 (WittSubspaceNs338 B s A) v cls matrix_linear_eq_lem_6312 core_arithmetic_eq_lem_15176 fun q hq => (h_mem_hyp_1784 q hq).2.1
  obtain ⟨U, h_step_hyp_34374, hUo⟩ : ∃ U : WittSubspaceNs338 B s A → ℚ, U artin_galois_mem_lem_526 = h_step_hyp_29036 ∧ ∀ f, f ≠ artin_galois_mem_lem_526 → U f = matrix_linear_le_lem_562 f :=
    ⟨fun f => if f = artin_galois_mem_lem_526 then h_step_hyp_29036 else matrix_linear_le_lem_562 f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, h_step_hyp_9310, h_step_hyp_27410⟩ : ∃ P : WittSubspaceNs338 B s A → ℚ, P artin_galois_mem_lem_526 = h_step_hyp_35756 ∧ ∀ f, f ≠ artin_galois_mem_lem_526 → P f = v :=
    ⟨fun f => if f = artin_galois_mem_lem_526 then h_step_hyp_35756 else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have coeff_ne_zero_of_val_lem : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ artin_galois_mem_lem_526 := fun q hq h =>
    (h_mem_hyp_1784 q hq).2.2.1 (by rw [h]; exact h_step_hyp_9492)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((h_mem_hyp_1784 q ((hPs q).1 hq)).2.2.2.2.2 (matrix_linear_le_lem_562 (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, zmodDef_48 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, artin_galois_mem_lem_526, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = artin_galois_mem_lem_526
      · rw [hf, h_step_hyp_34374]
        exact ⟨h_mem_hyp_2442, h_step_hyp_33340⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ matrix_linear_le_lem_562 f := (hum f).1
        have h_eq_hyp_7622 : Height.logHeight₁ ((matrix_linear_le_lem_562 f : ℕ) : ℚ) = Real.log (matrix_linear_le_lem_562 f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [h_eq_hyp_7622]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = artin_galois_mem_lem_526
      · rw [hf, h_step_hyp_9310]
        exact ⟨h_mem_hyp_4312, h_step_hyp_44932⟩
      · rw [h_step_hyp_27410 f hf]
        have h_eq_hyp_7622 : Height.logHeight₁ ((v : ℤ) : ℚ) = artinGaloisDef v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast core_arithmetic_eq_lem_15176, ?_⟩
        rw [h_eq_hyp_7622]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (coeff_ne_zero_of_val_lem q hqv), h_step_hyp_27410 _ (coeff_ne_zero_of_val_lem q hqv)]
    exact ⟨(h_mem_hyp_1784 q hqv).1, (hloc q hq).1, (h_mem_hyp_1784 q hqv).2.2.2.1⟩
  · rw [h_step_hyp_34374, h_step_hyp_9310, h_step_hyp_26728]
    refine ⟨h_integrable_hyp_130, h_step_hyp_61212, h_step_hyp_37866, fun i => ?_⟩
    have h_step_hyp_48306 : artin_galois_mem_lem_526.expDef_4 = 1 := by rw [WittSubspaceNs338.expDef_4, ite_eq_right h_ne_zero_hyp]
    rw [h_step_hyp_36620 i, h_step_hyp_48306, Nat.cast_one]
    exact h_mem_hyp_1736 i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra h_ideal_hyp_104
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => h_ideal_hyp_104 ((hPs q).2 h)
      have hR := h_prime_eq_hyp_12 L (w q) q (hwq q).1
      have h0 : ∀ a, matrix_linear_eventually_lem_124 (w q) q (x a) = 0 := fun a => by
        have hb := h_mem_hyp_3058 L (w q) q v (x a) (x (inv a)) (hwq q).1 core_arithmetic_eq_lem_15176 (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have h_step_hyp_40876 : artin_galois_mem_lem_526.sumDef_144 l c W = W := by rw [WittSubspaceNs338.sumDef_144, ite_eq_right h_ne_zero_hyp]
    rw [h_step_hyp_34374, h_step_hyp_9310, h_step_hyp_26728, h_step_hyp_40876]
    refine sum_le_lem_666 Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ h_mem_hyp_70 ?_ h_sum_hyp_322
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (coeff_ne_zero_of_val_lem q hqv), h_step_hyp_27410 _ (coeff_ne_zero_of_val_lem q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have h_ne_zero_hyp_1368 : 0 < A := by omega
      have h_step_hyp_41694 := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) core_arithmetic_eq_lem_15176 hE h_ne_zero_hyp_1368 (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (h_mem_hyp_1784 q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have h_step_hyp_28524 : (0 : ℝ) < A := by exact_mod_cast h_ne_zero_hyp_1368
      have h_ne_zero_hyp_1792 : (A : ℝ) ≠ 0 := h_step_hyp_28524.ne'
      have log_height_le_lem_26 : (A : ℝ) * (artinGaloisDef v / A) = artinGaloisDef v := by field_simp
      have hm := mul_le_mul_of_nonneg_left h_step_hyp_41694 h_step_hyp_28524.le
      rw [mul_add, mul_add, log_height_le_lem_26] at hm
      linarith
    · positivity

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
