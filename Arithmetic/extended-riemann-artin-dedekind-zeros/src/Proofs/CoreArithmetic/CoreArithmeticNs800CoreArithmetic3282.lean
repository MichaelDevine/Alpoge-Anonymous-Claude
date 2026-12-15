module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_lem_3282 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → AbelianHeightsNs136} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ}
    (S : CoreArithmeticStruct356 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em) {D' R' o' ν' e' U' δ' h_step_hyp_37284 h_step_hyp_60832 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_step_hyp_37284) (hΛ : h_step_hyp_51048 ≤ h_step_hyp_60832) (hem : em ≤ em') :
    ∃ S' : CoreArithmeticStruct356 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_step_hyp_37284 CoreArithmeticNs3798 h_step_hyp_60832 em', S'.y = S.y := by
  obtain ⟨ζ, hζ, h_step_hyp_47996⟩ := S.sum_ne_zero_of_abs_lem
  refine ⟨{ y := S.y
            rat := PolynomialRingsNs52.witt_subspace_prop_lem_1006 S.rat hR hD ho
            abs_le_lem_2132 := S.abs_le_lem_2132.trans hν
            sum_ne_zero_of_abs_lem := ⟨ζ, hζ, fun X hX => (h_step_hyp_47996 X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := CoreArithmeticNs2200.convex_measure_prop_lem_32 hU hδ S.abv
            upper := fun ζ₁ hζ₁ => PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := PolynomialRingsNs52.convex_measure_prop_lem_278 S.mod hΛ hem }, rfl⟩

theorem core_arithmetic_nonempty_lem_12 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (CoreArithmeticStruct474 w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := CoreArithmeticNs2200.AbelianHeightsNs16.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact CoreArithmeticNs2200.convex_measure_prop_lem_32 hU hδ S.abv }⟩

theorem core_arithmetic_prop_lem_1844 {c c' : ℕ} {Θ witt_fld : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M M' : ℕ} (S : LogStruct c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ witt_fld) (h_ne_zero_hyp_1552 : witt_fld ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ witt_fld) : LogStruct c' witt_fld sc h η M' := by
  exact ⟨S.ge.trans hΘ, h_ne_zero_hyp_1552, hM, S.eta.trans hΘ, S.coreArithmeticDef_1150.trans hΘ, S.hT.trans hΘ, S.coeff_eq_lem_930, S.convex_measure_le_lem_2342,
    S.prop_fld_2204⟩

theorem card_eq_lem_160 (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (ArtinGaloisNs2458 m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : ArtinGaloisNs2458 m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem card_sum_le_lem_6 {σ : Type} [Fintype σ] (a : σ → AbelianHeightsNs136) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (h_le_hyp_6070 : η ≤ 1 / 10000) (m : ℕ) : ∑ α, AbelianHeightsNs136.wt (a α) η m 0 (logDef_38 η) ≤ Fintype.card σ * m := by
  have hw : (logDef_38 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logDef_38
    exact (Int.ceil_lt_add_one _).le
  have h2 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have matrix_linear_eq_lem_5150 : Real.exp (logDef_38 η * η) ≤ 2 := by
    calc Real.exp (logDef_38 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ logDef_38 η := by
    unfold logDef_38
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have matrix_linear_le_lem_796 : ∀ α, AbelianHeightsNs136.wt (a α) η m 0 (logDef_38 η) ≤ m := fun α => by
    have h := exp_le_lem_526 (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, AbelianHeightsNs136.wt (a α) η m 0 (logDef_38 η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => matrix_linear_le_lem_796 α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem artin_galois_le_lem_3090 {ce c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs1532.LogStruct46 ce c B x sc h) : 1 ≤ sc.Y := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hs.prop_fld_1688
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_eq_hyp_1020 : sc.lo ≤ sc.Y := le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2
  exact ((one_le_pow₀ h_mem_hyp_2814).trans hs.convex_measure_le_lem_1784).trans h_eq_hyp_1020

theorem log_exp_le_lem_172 {ce c : ℕ} {B x Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} (hs : ConvexMeasureNs1532.LogStruct46 ce c B x sc h)
    (hS : LogStruct c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have h_eq_hyp_1070 : sc.T ≤ h := (le_self_pow₀ val_fld_5822 hc0).trans hs.prop_fld_1688
  have h_step_hyp_26740 : 1 ≤ h := val_fld_5822.trans h_eq_hyp_1070
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_eq_hyp_1020 : sc.lo ≤ sc.Y := le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2814 : 100 ≤ h * sc.T := by nlinarith [sc.artin_galois_le_lem_1846]
  have deriv_coeff_nat_deg_le_lem_6 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.convex_measure_le_lem_1784]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_hyp_74).trans hS.coreArithmeticDef_1150
  have h_norm_hyp_30 : Real.log sc.T ≤ Θ := (Real.log_le_log val_fld_2864 (by nlinarith)).trans hS.hT
  exact ⟨sc.artin_galois_le_lem_1846, h_eq_hyp_1070, he, hn, h_norm_hyp_30⟩

theorem core_arithmetic_le_lem_2104 {c : ℕ} {Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} (hS : LogStruct c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : ConvexMeasureNs1482.tendstoDef sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have h_le_hyp_6660 : 0 < Θ := by linarith [hS.ge]
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith [hS.ge]
  have h_eq_hyp_7168 : 0 < Θ ^ c := pow_pos h_le_hyp_6660 c
  unfold ConvexMeasureNs1482.tendstoDef
  have deriv_coeff_nat_deg_le_lem_6 : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [deriv_coeff_nat_deg_le_lem_6]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h_eq_hyp_7168 hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
