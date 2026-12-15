module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.CombinatoricsGraphPairNsActionConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem sum_exists_lem_286 {ι : Type} [Fintype ι] (E : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i, E i ω) ≤ ∑ i, card_abs_prod_le_lem (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold card_abs_prod_le_lem
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem convex_measure_eq_of_zmod_lem_468 {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : towerBound → ∀ α, ZMod (q α)} {V : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : MatrixLinearNs1134 fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : MatrixLinearNs1134 fun o => (A o + g (V o), V o) := MatrixLinearNs1134.comp h (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
  exact ((convex_measure_iff_lem_102 (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem convex_measure_le_lem_704 (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have h_step_hyp_48100 : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at h_step_hyp_48100
    have h_eq_hyp_5498 : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add val_fld_2864]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg val_fld_2864.le _)

theorem convex_measure_prop_of_card_lem_22 (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hr : 1 ≤ r)
    (h_le_hyp_4874 : (convexMeasureDef_276 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0} {h_step_hyp_55798 Q₃ Q₂ Q q₁ artinGaloisDef_686 : ℕ} [NeZero h_step_hyp_55798] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero artinGaloisDef_686]
    (J₂ : ∀ x, w.ConvexMeasureNs1206 sc h_step_hyp_55798 (a x)) (tensorLiouvilleDef_34 : ∀ x, w.ConvexMeasureNs1206 sc Q₃ (a x))
    (ζ : ∀ x, ZmodLogZmodStruct w sc q₁ (a x)) (hζ : ∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x))
    (h23 : (h_step_hyp_55798 : ℝ) * sc.T ^ 10 ≤ Q₃) (h_log_le_hyp_96 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ h_step_hyp_55798) (h_log_le_hyp_942 : Real.log h_step_hyp_55798 ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_log_hyp_336 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_56282 : 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (h_step_hyp_51524 : (artinGaloisDef_686 : ℝ) ≤ Q) (h_step_hyp_4534 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * artinGaloisDef_686 ≤ Q) (v : Fin 3)
    (A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)
    (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) (hU : MatrixLinearNs1134 fun o => (A o, (B' o, Z o))) :
    dist ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A ⊞₂
        ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))
      ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
          (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o))) ⊞₂
        ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ≤
      2 * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) +
        8 * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log h_step_hyp_55798) +
        2 * ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) +
        2 * artinGaloisDef_72 ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * artinGaloisDef_686 / Q)
          ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log h_step_hyp_55798) := by
  classical
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  set ρ : ℝ≥0 := (convexMeasureDef_276 β r : ℝ≥0) with h_step_hyp_49854
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_49442 : ∀ x, Le (ConvexMeasureNs1482.zmodZmodDef_162 h_step_hyp_55798 q₁) (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988 (ζ x).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 1) := fun x =>
    ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 h_log_le_hyp_96 (tensorLiouvilleDef_34 x) (hζ x) h12 h_log_le_hyp_942 mvpoly_poly_supp_mem_lem_114
  have hpi := sqrt_sum_eq_lem (act := fun _ => ConvexMeasureNs1482.zmodZmodDef_162 h_step_hyp_55798 q₁) h_step_hyp_49442
  have he1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith) _
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : ArtinGaloisNs1314 Φ β r, ConvexMeasureNs1482.tendstoDef sc 1 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)
      (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log h_step_hyp_55798 with h_step_hyp_43226
  have hS : ∑ _x : ArtinGaloisNs1314 Φ β r, Real.log (h_step_hyp_55798 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have absDef_164 := convex_measure_prop_lem_350 ρ (ConvexMeasureNs1482.card_eq_of_log_lem_6 mvpoly_poly_supp_mem_lem_114 hM (fun _ => h_log_le_hyp_942) J₂ hS)
  have h_eq_hyp_6960 := convex_measure_eq_lem_1682 hbase ρ
  have h_log_hyp_224 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (h_step_hyp_55798 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, some (primeDef_168 v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [primeDef_168]
  have h_le_hyp_5486 : (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = convexMeasureDef_276 β r := by
      push_cast [convexMeasureDef_276]; ring
    rw [h1]
    exact h_le_hyp_4874.trans (Real.rpow_le_self_of_one_le val_fld_5822 (by norm_num))
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_8374 : (0 : ℝ) ≤ artinGaloisDef_686 := Nat.cast_nonneg _
  have h_step_hyp_18628 : ∀ _α : ArtinGaloisNs1314 Φ β r, (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right h_step_hyp_51524 (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : ArtinGaloisNs1314 Φ β r, 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ h_step_hyp_56282
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ convexMeasureDef_68 β r + 1 := by positivity
    calc 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 4
        = 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (sc.T ^ 4 * artinGaloisDef_686) := by ring
      _ ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (sc.T ^ 10 * artinGaloisDef_686) := by
          gcongr
      _ = 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 := by ring
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_hyp_17032 : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (h_step_hyp_55798 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log h_step_hyp_55798 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) * Real.log h_step_hyp_55798
        = M * (Real.log Q₂ + Real.log h_step_hyp_55798) := by rw [h_step_hyp_22732]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have h_ne_zero_hyp_608 : 0 ≤ Real.log Q₂ + Real.log h_step_hyp_55798 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ h_step_hyp_55798 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl h_ne_zero_hyp_608 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := convex_measure_le_lem_704 mvpoly_poly_supp_mem_lem_114
  have val_fld_2138 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_24 (Q' := fun _ => Q₂) (q' := fun _ => artinGaloisDef_686) mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 v)) core_arithmetic_eq_lem_15176
    (2 * r : ℝ≥0) h_le_hyp_5486 _ _ h_eq_hyp_6960 absDef_164 h_log_hyp_224 h_step_hyp_18628 hq'' h_step_hyp_17032 hM
  have core_arithmetic_eq_lem_3242 := convex_measure_eq_lem_1682 val_fld_2138 (ρ⁻¹)
  have h_le_hyp_12978 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1524) hQ₂
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) h_le_hyp_12978).trans h_log_hyp_336
  have h_step_hyp_38232 : ∀ (γ : CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (α : ArtinGaloisNs1314 Φ β r),
      (|CoreArithmeticNs32.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have abs_sum_le_lem_246 : (|CoreArithmeticNs32.lift γ α| : ℝ) ≤ Q := by
      simp only [CoreArithmeticNs32.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right abs_sum_le_lem_246 (by positivity)).trans hQ₂
  have norm_le_lem_540 : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (h_step_hyp_55798 : ℝ)) + Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [h_step_hyp_17032]
  have hΓ : Real.log (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) = Q ^ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
      simp [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := convex_measure_le_lem_704 mvpoly_poly_supp_mem_lem_114
  have val_fld_1674 := CoreArithmeticNs32.convex_measure_eq_of_log_card_lem_8 (q' := fun _ => Q₂) mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 v)) (2 * r : ℝ≥0) h_le_hyp_5486
    (ConvexMeasureNs1988.smul ρ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)) (fun γ => CoreArithmeticNs32.lift γ) h_step_hyp_38232 norm_le_lem_540 hΓ hM
  have has_deriv_eq_lem_62 := convex_measure_eq_lem_1682 val_fld_1674 (ρ⁻¹)
  set x₂ := convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988) with hx₂
  set wittSubspaceDef_382 := convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988) with hxo
  set pa : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) :=
    ConvexMeasureNs1988.smul ρ⁻¹ (CoreArithmeticNs32.convexMeasureDef_880 ((convexMeasureDef_68 β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => CoreArithmeticNs32.lift γ) with hpa
  have h_le_hyp_13298 : Le IsZmodZmodEqPred20 x₂ wittSubspaceDef_382 _ := core_arithmetic_eq_lem_3242
  have h_deriv_le_hyp_2 : Le (fun Z γ => CoreArithmeticNs32.IsZmodZmodEqPred2 Z (CoreArithmeticNs32.lift γ)) x₂ pa _ := has_deriv_eq_lem_62
  have hc1 := convex_measure_prop_lem_6
    (convex_measure_eq_lem_6596 h_le_hyp_13298 (matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)))
    (tensorLiouvilleDef_10 Prod.fst (matrix_linear_eq_lem_9628 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) pa)
  have h_step_hyp_47996 : MatrixLinearExpansionNs (add (tensorLiouvilleDef_10 Prod.fst (matrix_linear_eq_lem_9628 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) pa)
      (tensorLiouvilleDef_10 Prod.snd (matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) wittSubspaceDef_382))
      (add (tensorLiouvilleDef_10 Prod.snd (matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) wittSubspaceDef_382)
      (tensorLiouvilleDef_10 Prod.fst (matrix_linear_eq_lem_9628 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [convex_measure_eq_lem_5090, dist_self]
  have norm_le_lem_26 := convex_measure_prop_lem_1752 (convex_measure_prop_lem_6
    (convex_measure_eq_lem_6596 h_deriv_le_hyp_2 (matrix_linear_eq_lem_9628 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)))
    (tensorLiouvilleDef_10 Prod.snd (matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) wittSubspaceDef_382)) h_step_hyp_47996
  have hcomp := combinatorics_graph_eq_lem_1052 hc1 norm_le_lem_26
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => CoreArithmeticNs32.lift (B' o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [CoreArithmeticNs32.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have h_lt_hyp_894 : (ρ : ℝ≥0) ≠ 0 := by
    rw [h_step_hyp_49854]; unfold convexMeasureDef_276; positivity
  have matrix_linear_exists_lem_288 : (add (tensorLiouvilleDef_10 Prod.snd (matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)) wittSubspaceDef_382)
      (tensorLiouvilleDef_10 Prod.fst (matrix_linear_eq_lem_9628 (Φ := CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) pa)).Y
        (fun o => (B' o, Z o)) = wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := by
    show wittSubspaceDef_382.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((convexMeasureDef_68 β r : ℝ≥0) + (2 * r : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => CoreArithmeticNs32.lift (B' o)) = _
    have hsum : (convexMeasureDef_68 β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [h_step_hyp_49854]; push_cast [convexMeasureDef_276]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ h_lt_hyp_894, one_smul, hlift]
  rw [matrix_linear_exists_lem_288] at matrix_linear_eq_of_mvpoly_poly_lem_12
  set V : towerBound → (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) × (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) :=
    fun o => (B' o, Z o) with hV
  set X₁ : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂ :=
    fun o => CoreArithmeticNs32.IsZmodZmodEqPred2 (IsZmodZmodEqPred20 (A o) (Z o)) (CoreArithmeticNs32.lift (B' o)) with hX₁
  set X₂ : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂ := fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o)) with hX₂
  have h_step_hyp_34198 : MatrixLinearNs1134 X₁ := by
    have := convex_measure_eq_of_zmod_lem_468 (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, CoreArithmeticNs32.IsZmodZmodEqPred2, IsZmodZmodEqPred20, CoreArithmeticNs32.lift, Pi.add_apply]
    ring
  have h_step_hyp_54862 : MatrixLinearNs1134 X₂ := by
    have := convex_measure_eq_of_zmod_lem_468 (A := A) (V := V) hU (fun d α => (((IsZmodZmodEqPred20 d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have h_le_hyp_6386 : MatrixLinearNs1134 V := ((convex_measure_iff_lem_102 (E := A) (E' := V)).1 hU).2.1
  have h_step_hyp_46074 : ∀ α : ArtinGaloisNs1314 Φ β r, MatrixLinearNs1134 fun o => (B' o α, Z o α) := by
    let e : (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) × (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) ≃
        (∀ _ : ArtinGaloisNs1314 Φ β r, ZMod Q × ZMod artinGaloisDef_686) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : MatrixLinearNs1134 fun o α => (B' o α, Z o α) := MatrixLinearNs1134.comp h_le_hyp_6386 (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
    exact ((convex_measure_iff_lem_316 (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast h_step_hyp_51524)
    have h_eq_hyp_7932 : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have matrix_linear_le_lem_250 : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [h_eq_hyp_7932]; exact hn α), h_eq_hyp_7932]
    simp only [X₁, X₂, CoreArithmeticNs32.IsZmodZmodEqPred2, IsZmodZmodEqPred20, CoreArithmeticNs32.lift, matrix_linear_le_lem_250]
    push_cast
    ring
  have h_eq_hyp_636 : card_abs_prod_le_lem (fun o => X₁ o ≠ X₂ o) ≤ M * artinGaloisDef_686 / Q := by
    calc card_abs_prod_le_lem (fun o => X₁ o ≠ X₂ o) ≤ card_abs_prod_le_lem (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, card_abs_prod_le_lem (fun o => Q ≤ (B' o α).val + (Z o α).val) := sum_exists_lem_286 _
      _ ≤ ∑ _α : ArtinGaloisNs1314 Φ β r, (artinGaloisDef_686 : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => CoreArithmeticNs2200.CombinatoricsGraphPairNs.convex_measure_le_of_zmod_lem_124 _ _ (h_step_hyp_46074 α)
      _ = M * artinGaloisDef_686 / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_eq_hyp_5858 := convex_measure_prop_lem_350 ρ⁻¹ (CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q' := fun _ => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
    (ConvexMeasureNs1988.smul ρ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)) h_log_hyp_224)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_hyp_8702 : 0 ≤ M * artinGaloisDef_686 / Q := by positivity
  have hτ1 : M * artinGaloisDef_686 / Q ≤ 1 := (div_le_one h_ne_zero_hyp_604).2 h_step_hyp_4534
  have hm := h_eq_hyp_5858 X₁ X₂ h_step_hyp_34198 h_step_hyp_54862 _ h_le_hyp_8702 hτ1 h_eq_hyp_636
  have h_le_hyp_13792 : ((ρ : ℝ≥0) : ℝ) = (convexMeasureDef_276 β r : ℝ) := by rw [h_step_hyp_49854]; rfl
  have h_lt_hyp_346 : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [h_le_hyp_13792] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (convexMeasureDef_276 β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, h_le_hyp_13792]
  have hsum : ((convexMeasureDef_68 β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (convexMeasureDef_276 β r : ℝ) := by
    push_cast [convexMeasureDef_276]; ring
  rw [← h_step_hyp_22732] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * artinGaloisDef_72 (M * artinGaloisDef_686 / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have h_step_hyp_38134 : dist (x₂.Y A ⊞₂ (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))
      (x₂.Y X₁ ⊞₂ (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ≤
      2 * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M + 8 * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S + 2 * ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) := by
    refine matrix_linear_eq_of_mvpoly_poly_lem_12.trans (le_of_eq ?_)
    rw [hinv, h_le_hyp_13792]
    field_simp
    ring
  have prod_prop_lem := convex_measure_eq_lem_7224 (x₂.Y X₁) (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (x₂.Y X₂)
    (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
  rw [dist_self, add_zero] at prod_prop_lem
  have h_eq_hyp_6180 := dist_triangle (x₂.Y A ⊞₂ (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))
    (x₂.Y X₁ ⊞₂ (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (x₂.Y X₂ ⊞₂ (wittSubspaceDef_382.Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
