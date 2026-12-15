module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1680

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_10580 {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : convexMeasureDef_696 D q) (i : D) : b.repr (core_arithmetic_iff_lem_206 b x) i = ((x i).val : ℤ) := by
  rw [core_arithmetic_iff_lem_206, b.repr_sum_self]

theorem card_abs_le_lem_88 (w : CombinatoricsGraphNs232 L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : convexMeasureDef_696 w.D q) (i : w.D) :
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
      rw [hy, artin_galois_eq_lem_10580]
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

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem artin_galois_ne_lem_128 (v : AbelianHeightsNs314.C) :
    card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.zmodDef_102 v) o ≠ w.artinGaloisDef_1058 1 (X x) o + AbelianHeightsNs314.D.ul v * w.artinGaloisDef_1058 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, h_step_hyp_3816, -, -⟩ := AbelianHeightsNs314.hD
  rw [← hDX, ← h_step_hyp_3816]
  have hc := AbelianHeightsNs314.D.prop_fld_1388
  have hR := AbelianHeightsNs314.D.exp_eventually_lem_18
  have hu := AbelianHeightsNs314.D.inf_place_exp_le_lem_6 v
  set u : 𝓞 L := AbelianHeightsNs314.D.ul v with h_step_hyp_42056
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (CoreArithmeticNs706 x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := AbelianHeightsNs314.D.MatrixLinearNs2022.card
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
  set q : ℕ := AlgebraicNumbers y with hq
  set r : ℝ := w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u * w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold coreArithmeticDef_548
    refine Finset.sup_le fun i _ => ?_
    have h := card_abs_le_lem_88 w u hu (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ()) o) i
    have h' : (((w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (u * w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 AbelianHeightsNs314.D.MatrixLinearNs2022.X fun o => (AbelianHeightsNs314.D.MatrixLinearNs2022.T₀ o, AbelianHeightsNs314.D.MatrixLinearNs2022.T₁ o)) := AbelianHeightsNs314.D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hi : Indep AbelianHeightsNs314.D.MatrixLinearNs2022.X fun o => u * w.artinGaloisDef_1058 1 (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ())) o := by
    refine ConvexMeasureNs72.convex_measure_eq_lem_5114 h.mvpoly_poly_val_le_lem fun o o' h_supp_eq_hyp_58 => ?_
    have h1 : AbelianHeightsNs314.D.MatrixLinearNs2022.T₁ o = AbelianHeightsNs314.D.MatrixLinearNs2022.T₁ o' := congrArg Prod.snd h_supp_eq_hyp_58
    have h2 := AbelianHeightsNs314.D.MatrixLinearNs2022.prop_fld_922 () o o' h1
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h2]
  have h_eq_hyp_1326 := card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h.computable_eq_lem_10 hi hB
  refine le_trans (le_of_eq ?_) (h_eq_hyp_1326.trans ?_)
  · rfl
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.artinGaloisDef_1328 ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) val_fld_5822
      _ = sc.T ^ 65 * q := by ring
  have h_step_hyp_5170 : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822) polynomial_rings_eq_lem_774
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have h_step_hyp_38728 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have h_mem_hyp_3552 : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 hc).trans h_step_hyp_55652
  have h_dvd_hyp_98 : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_mem_hyp_3552
    have h_le_hyp_12336 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := h_mem_hyp_3552
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have h_coeff_sum_eq_hyp : 1 ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * val_fld_3224) ^ 3 := by gcongr
      _ ≤ K.Γ := K.val_fld_6442
  have h_eq_hyp_4880 : (q : ℝ) * K.Γ ≤ AlgebraicNumbers x := I.ratio
  have hQx : (0 : ℝ) < AlgebraicNumbers x := by
    have : 0 < AlgebraicNumbers x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left h_dvd_hyp_98 polynomial_rings_eq_lem_1442
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have h_le_hyp_8702 : 0 ≤ sc.τ / 4 := by linarith [sc.core_arithmetic_lt_lem_244]
        exact mul_le_mul (div_le_div_of_nonneg_right h_step_hyp_38728 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ polynomial_rings_eq_lem_1442)
          (by positivity) h_le_hyp_8702
    _ ≤ sc.τ / 4 * AlgebraicNumbers x := by
        have h_le_hyp_8702 : 0 ≤ sc.τ / 4 := by linarith [sc.core_arithmetic_lt_lem_244]
        exact mul_le_mul_of_nonneg_left h_eq_hyp_4880 h_le_hyp_8702

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1680
