module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLePart2
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2412

theorem artin_galois_eq_lem_8858 {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (IsArtinGaloisLePred98 K s ψ (⌈t⌉ - 1) : ℝ) := by
  have schemes_curves_mem_lem_272 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have core_arithmetic_eq_lem_1694 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have h_step_hyp_24144 : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold coreArithmeticDef_2130 IsArtinGaloisLePred98
  split_ifs with h1 h2 h2
  · rw [h_step_hyp_24144]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have h_abs_hyp_162 : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have h_le_hyp_15300 : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [h_abs_hyp_162]
      constructor <;> linarith
    rw [hfl]
  · have primeSpectrumIdealPrimeDef : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have h_le_hyp_14672 : (k : ℝ) < (K : ℝ) - s := by linarith
    have h_step_hyp_48446 : k < (K : ℤ) - s := by exact_mod_cast h_le_hyp_14672
    have h_lt_hyp_1644 : k < 0 := by omega
    have h_le_hyp_6966 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [h_step_hyp_24144]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have h_step_hyp_48446 : k + 1 ≤ (K : ℤ) - s := by omega
    have h_le_hyp_14672 : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast h_step_hyp_48446
    nlinarith
  · simp

theorem artin_galois_eq_of_log_lem {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K s ψ)) h η = IsLogLtPred (h * x) (coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 IsLogLtPred AbelianHeightsNs136.IsCoreArithmeticLtPred22
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, artin_galois_eq_lem_8858 hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem artin_galois_eq_lem_5528 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.PolynomialRingsNs1196 sc q a) (X : towerBound → convexMeasureDef_696 w.D q) :
    w.mvpoly_poly_matrix_eq_lem_62 (e ▸ J : w.PolynomialRingsNs1196 sc q b) X = w.mvpoly_poly_matrix_eq_lem_62 J X := by
  subst e
  rfl

theorem convex_measure_eq_lem_5760 {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → towerBound → convexMeasureDef_696 D q) (hX : MatrixLinearNs1134 fun o ν => X ν o) (ν : N) : MatrixLinearNs1134 (X ν) := by
  have h₁ := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558
    (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piSplitAt ν (fun _ => convexMeasureDef_696 D q))) _ hX
  exact ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 ArtinDedekindLSeries.PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h₁

theorem artin_galois_le_lem_2770 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    haveI := ArtinGaloisNs846.val_fld_724
    ∀ X : Fin ArtinGaloisNs846.N → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q, MatrixLinearNs1134 (fun o ν => X ν o) → ∀ ν : Fin ArtinGaloisNs846.N,
      dist (ArtinGaloisNs846.w.mvpoly_poly_matrix_eq_lem_62 (ArtinGaloisNs846.J ν) (X ν)) (R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inl ν))) ArtinGaloisNs846.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ 3, fun ArtinGaloisNs846 R hx => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  intro X hX ν
  obtain ⟨-, -, -, h_step_hyp_36928, h_step_hyp_14174, -⟩ := hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have h_le_hyp_13692 := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have hc1 : 1 ≤ c := le_trans R.prop_fld_356 R.prop_fld_2240
  have h_mem_hyp_1064 : 1 ≤ ArtinGaloisNs846.sc.T ^ c := one_le_pow₀ (by linarith)
  have h_step_hyp_26740 : 1 ≤ ArtinGaloisNs846.h := le_trans h_mem_hyp_1064 ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have h_step_hyp_3440 : (fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 ArtinGaloisNs846.K (ArtinGaloisNs846.start ν) (ArtinGaloisNs846.ψ ν τ'))) ArtinGaloisNs846.h ArtinGaloisNs846.η) =
      artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inl ν)) := by
    funext τ
    exact artin_galois_eq_of_log_lem (by linarith) hx0 hη ArtinGaloisNs846.matrix_linear_eq_lem_10742 (ArtinGaloisNs846.abelian_heights_le_lem_1134 ν) (fun j hj => ArtinGaloisNs846.ψ_zero ν τ j hj)
  have diff_on_diff_exists_lem_8 : 1 ≤ Real.log ArtinGaloisNs846.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]
    unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ diff_on_diff_exists_lem_8))
  have hd : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.sc.τ * R.sc'.lo := by
    rw [R.prop_fld_1988]
    have hD := ArtinGaloisNs846.w.finrank_card_le_lem_22
    have hD1 : (1 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := by exact_mod_cast ArtinGaloisNs846.w.card_lt_lem
    have prop_fld_2202 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have h_step_hyp_15620 := Real.log_le_sub_one_of_pos hx0
    have h_step_hyp_16180 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1846
    have h_mem_hyp_2814 : 1 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := by nlinarith
    have hlo : ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.lo :=
      le_trans (le_self_pow₀ h_mem_hyp_2814 (by omega)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784
    have hτ := ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1028
    have mvpoly_poly_tot_deg_le_lem_206 : 100 * ArtinGaloisNs846.sc.T ^ 2 ≤ ArtinGaloisNs846.sc.τ * ArtinGaloisNs846.sc.lo := by
      have e : 100 * ArtinGaloisNs846.sc.T ^ 2 = 100 * ArtinGaloisNs846.sc.T * ArtinGaloisNs846.h⁻¹ * (ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) ArtinGaloisNs846.sc.core_arithmetic_lt_lem_244.le
    nlinarith [ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1856]
  have key := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_of_card_lem R.ℛ (prop_fld_1632 := ArtinGaloisNs846.sc) R.prop_fld_1090.symm R.prop_fld_1988.symm R.Y'_eq.symm hm R.tot_deg_le_lem_36 hd
    (h_step_hyp_3440 ▸ ArtinGaloisNs846.J ν : ArtinGaloisNs846.w.PolynomialRingsNs1196 ArtinGaloisNs846.sc ArtinGaloisNs846.q (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inl ν)))) (by have := R.prop_fld_838; omega)
    (h_step_hyp_36928 (.inl ν)) h_step_hyp_14174 (convex_measure_eq_lem_5760 X hX ν)
  rwa [artin_galois_eq_lem_5528] at key

end ArtinGaloisNs2412

end ArtinDedekindLSeries
