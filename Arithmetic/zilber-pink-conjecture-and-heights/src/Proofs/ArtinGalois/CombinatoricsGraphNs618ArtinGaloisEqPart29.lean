module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1716

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_6138 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : convexMeasureDef_696 D q) (i : D) : b.repr (core_arithmetic_iff_lem_206 b x) i = ((x i).val : ℤ) := by
  rw [core_arithmetic_iff_lem_206, b.repr_sum_self]

theorem card_abs_le_lem_12 (w : CombinatoricsGraphNs232 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : convexMeasureDef_696 w.D q) (i : w.D) :
    (|((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (u * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) i : ℝ)|) ≤ w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.val_fld_6436.house
  have hc0 : 0 < w.artinGaloisDef_1328 := by
    have h1 := (hHL 1 1).2
    have matrix_linear_le_lem_796 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [matrix_linear_le_lem_796] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, artin_galois_eq_lem_6138]
      have core_arithmetic_eq_lem_15176 : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast core_arithmetic_eq_lem_15176
    calc ∑ j, (|((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_ne_zero_hyp_280 : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (u * y) i : ℝ)|) ≤ w.artinGaloisDef_1328 * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.artinGaloisDef_1328 * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.artinGaloisDef_1328 * (H * (w.artinGaloisDef_1328 * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_ne_zero_hyp_280 (hu0.trans hu)) hc0.le
    _ = w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * H * q := by ring

theorem artin_galois_le_lem_3126 : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
        w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ MatrixLinearNs2022 u hu
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := MatrixLinearNs2022.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have h_eq_hyp_720 : w.artinGaloisDef_1328 ^ 2 ≤ sc.T := by
    rcases le_total |w.artinGaloisDef_1328| 1 with h | h
    · have : w.artinGaloisDef_1328 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.artinGaloisDef_1328 ^ 2 = |w.artinGaloisDef_1328| ^ 2 := (sq_abs _).symm
        _ ≤ |w.artinGaloisDef_1328| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.artinGaloisDef_1328 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := prop_fld_2202
  set q : ℕ := AlgebraicNumbers (.inr MatrixLinearNs2022.j) with hq
  set r : ℝ := w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold coreArithmeticDef_548
    refine Finset.sup_le fun i _ => ?_
    have h := card_abs_le_lem_12 w u hu (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j) o) i
    have h' : (((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs2022.X fun o => (MatrixLinearNs2022.T₀ o, MatrixLinearNs2022.T₁ o)) := MatrixLinearNs2022.deriv_norm_eventually_lem
  have hi : Indep MatrixLinearNs2022.X fun o => u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o := by
    refine ConvexMeasureNs72.convex_measure_eq_lem_5114 h.mvpoly_poly_val_le_lem fun o o' h_supp_eq_hyp_58 => ?_
    have h1 : MatrixLinearNs2022.T₁ o = MatrixLinearNs2022.T₁ o' := congrArg Prod.snd h_supp_eq_hyp_58
    have h2 := MatrixLinearNs2022.prop_fld_922 MatrixLinearNs2022.j o o' h1
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h2]
  refine (card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h.computable_eq_lem_10 hi hB).trans ?_
  have hN := MatrixLinearNs2022.val_fld_5894.1
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) val_fld_5822
      _ = sc.T ^ 65 * q := by ring
  have h_step_hyp_5170 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822) polynomial_rings_eq_lem_774
  have h_prime_mem_hyp_6 : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  rw [div_le_iff₀ h_le_hyp_1950, inv_mul_eq_div, le_div_iff₀ h_prime_mem_hyp_6]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1716
