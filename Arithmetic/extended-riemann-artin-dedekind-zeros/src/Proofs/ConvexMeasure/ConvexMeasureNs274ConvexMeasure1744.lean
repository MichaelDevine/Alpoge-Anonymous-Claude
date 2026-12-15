module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1840ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs274

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

private theorem convex_measure_prop_lem_1744 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_log_hyp_334 => (h.2 A X h_log_hyp_334).trans hδ⟩

private theorem log_prop_lem_8 (hT : IsTendstoEqPred20 sc) {Q : ℕ} [NeZero Q] (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q a) : PolynomialRingsNs52.TensorLiouvilleNs16 J.toArtinGaloisNs814.toConvexMeasureNs1988 (Real.log Q) 8 (tendstoDef sc 1) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
  have hpi := card_eq_of_log_lem_6 (σ := Unit) hT (by simpa using val_fld_5822) (Q := fun _ => Q) (fun _ => h_step_hyp_55370)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : towerBound → ZMod Q, MatrixLinearNs1134 Z → MatrixLinearNs1134 (f ∘ Z) := fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.comp (convex_measure_eq_lem_4216 f)
  have h_not_hyp_156 : card_abs_prod_le_lem (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_not_hyp_156
  have hY : ∀ Z : towerBound → ZMod Q,
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit => J.toArtinGaloisNs814.toConvexMeasureNs1988).Y (f ∘ Z) = J.toArtinGaloisNs814.toConvexMeasureNs1988.Y Z := by
    intro Z
    show core_arithmetic_prop_lem_1546 Finset.univ (fun α : Unit => J.toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => (f ∘ Z) o α) = _
    rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem zmod_eq_lem_946 (Q q : ℕ) [NeZero Q] [NeZero q] :
    CoreArithmeticNs118 (fun p : ZMod Q × ZMod q => zmodZmodDef_162 Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // zmodZmodDef_162 Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [zmodZmodDef_162]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [zmodZmodDef_162]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem card_zmod_ne_lem_2 {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (h_step_hyp_62604 : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodZmodDef_162 Q q' (zmodZmodDef_162 Q q p.1 p.2.1) p.2.2 ≠ zmodZmodDef_162 Q q p.1 (zmodZmodDef_162 q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodZmodDef_162 Q q' (zmodZmodDef_162 Q q p.1 p.2.1) p.2.2 ≠ zmodZmodDef_162 Q q p.1 (zmodZmodDef_162 q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have h_diff_hyp_96 : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [h_diff_hyp_96]; omega), h_diff_hyp_96]
    simp only [zmodZmodDef_162, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zmodZmodDef_162 Q q' (zmodZmodDef_162 Q q p.1 p.2.1) p.2.2 ≠ zmodZmodDef_162 Q q p.1 (zmodZmodDef_162 q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem witt_subspace_le_lem_1034 (hT : IsTendstoEqPred20 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    tendstoDef sc 1 + 2 * (1 / sc.T) + tendstoDef sc 1 + 8 * artinGaloisDef_72 τ S ≤ tendstoDef sc 2 := by
  have h_eq_hyp_32 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_eq_hyp_32
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_eq_hyp_32
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_mem_hyp_1942 : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg h_lt_hyp_1728.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one h_lt_hyp_1728.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have matrix_linear_eq_lem_9940 : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg h_lt_hyp_1728.le, one_div]; norm_num
  have hk : artinGaloisDef_72 τ S ≤ 1 / sc.T := by
    unfold artinGaloisDef_72
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [matrix_linear_eq_lem_9940] at complex_analytic_lt_lem_12 h_mem_hyp_1942
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have val_fld_6406 : 0 < sc.T ^ 2 := by positivity
      have val_fld_5644 : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, val_fld_5644, mul_one_div, div_le_div_iff₀ (by positivity) val_fld_6406]
      nlinarith
    linarith
  have h32 := ConvexMeasureNs1002.convex_measure_le_lem_2876 hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have h_step_hyp_98 : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_step_hyp_2420 : tendstoDef sc 1 = (u ^ 3)⁻¹ := by
    unfold tendstoDef
    rw [pow_one, Real.rpow_neg h_lt_hyp_1728.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_lt_hyp_302 : tendstoDef sc 2 = u⁻¹ := by
    unfold tendstoDef
    rw [Real.rpow_neg h_lt_hyp_1728.le, hu]; norm_num
  have h_coeff_hyp_12 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_step_hyp_98] at h_eq_hyp_32
    exact (not_le.2 hlt) h_eq_hyp_32
  have h3 : 3 * tendstoDef sc 1 ≤ tendstoDef sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [h_step_hyp_2420, h_lt_hyp_302, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have h_step_hyp_51018 : 0 ≤ tendstoDef sc 1 := by rw [h_step_hyp_2420]; positivity
  have h_step_hyp_48100 : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ tendstoDef sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 h_lt_hyp_1728]
    linarith
  nlinarith

theorem log_le_lem_402 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.ConvexMeasureNs1206 sc Q a)
    (_J' : w.ConvexMeasureNs1206 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a) {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q' b}, AbsZmodStruct2 ζ → AbsZmodStruct2 ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → IsTendstoEqPred20 sc →
    Le (zmodZmodDef_162 q q') ζ.toConvexMeasureNs1988 ζ'.toConvexMeasureNs1988 (tendstoDef sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' h_step_hyp_62604 h_step_hyp_4534 h_le_hyp_12978 h_log_le_hyp_482 h_step_hyp_55370 hT
  have h_eq_hyp_32 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_eq_hyp_32
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_le_hyp_12366 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_10290 : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1986.le h_le_hyp_12366) h_step_hyp_62604
  have h_le_hyp_9638 : q' ≤ q := by exact_mod_cast h_le_hyp_10290
  have h_le_hyp_12938 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 h_ne_zero_hyp_1986.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le (one_le_pow₀ val_fld_5822)
    linarith
  have h_norm_eq_hyp_6 := CoreArithmeticNs1232.core_arithmetic_le_lem_2454 hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_log_le_hyp_440 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (zmodZmodDef_162 Q q') J.toArtinGaloisNs814.toConvexMeasureNs1988 ζ'.toConvexMeasureNs1988 (tendstoDef sc 1) :=
    ConvexMeasureNs1840.convex_measure_prop_of_log_lem_68 hab J J' h_le_hyp_12978 h_log_le_hyp_482 J₂ hζ' h_le_hyp_12938 h_step_hyp_55370 hT
  have h_step_hyp_40870 : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => zmodZmodDef_162 q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have h_step_hyp_47996 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst
      (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : ZMod Q × ZMod q => zmodZmodDef_162 Q q p.1 p.2) (zmod_eq_lem_946 Q q) J.toArtinGaloisNs814.toConvexMeasureNs1988))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 ζ.toConvexMeasureNs1988)) (1 / sc.T) := by
    intro P hP
    have hP' : MatrixLinearNs1134 fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q h_step_hyp_4534 h_log_le_hyp_440 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => (P o).1) (core_arithmetic_iff_lem_206 fun o => (P o).2) = fun o => zmodZmodDef_162 Q q (P o).1 (P o).2 := by
      funext o; simp [zmodZmodDef_162, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [h_coeff_eq_hyp_48] at h
    show dist (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodZmodDef_162 Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (P o).1))
      (ζ.toConvexMeasureNs1988.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have absDef_164 := log_prop_lem_8 hT h_step_hyp_55370 J
  have h_card_hyp_132 := card_zmod_ne_lem_2 (Q := Q) h_le_hyp_9638
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one polynomial_rings_eq_lem_1442]; exact h_le_hyp_10290
  have hd := PolynomialRingsNs52.computable_abs_le_lem h_step_hyp_40870 (zmod_eq_lem_946 Q q) 1 h_step_hyp_47996 absDef_164 (div_nonneg h_ne_zero_hyp_1986.le polynomial_rings_eq_lem_1442.le) hτ1
    (by convert h_card_hyp_132 using 3; ext p; simp) hle
  refine convex_measure_prop_lem_1744 hd (witt_subspace_le_lem_1034 hT (div_nonneg h_ne_zero_hyp_1986.le polynomial_rings_eq_lem_1442.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg h_lt_hyp_1728.le]; norm_cast]
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs274
