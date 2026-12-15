module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Matrix176
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois660
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLogPart3
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs28
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart44
import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

open Classical in
theorem artin_galois_prop_of_prime_inj_lem_4 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D) (h3 : 3 * τ ≤ h_step_hyp_28944)
    {P : Nat.Primes} (h_step_hyp_36616 : P ∈ ω.S) (h_mvpoly_poly_hyp_118 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (h_ideal_hyp_78 : w.IsPrimeZmodPropPred2 P n τ h_mvpoly_poly_hyp_118 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_step_hyp_37070 : ∀ v, dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
      (zmodZmodDef_24 h_mvpoly_poly_hyp_118 (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : card_abs_prod_le_lem (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_hyp_28944 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsConvexMeasureEqPred184 (V (some γ)) Z)
    (E₁ : w.ArtinGaloisNs1830 (k + 1)) (h_step_hyp_51328 : ∀ v : Fin k, E₁.submoduleZmodDef_2 v.castSucc = coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))
    (h_step_hyp_53112 : E₁.submoduleZmodDef_2 (Fin.last k) = matrixDef_176) (h_step_hyp_61536 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.zmodZmodDef P (E₁.z (Fin.last k))) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ nd : Fin (k + 1) → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E₁.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.zmodZmodDef P (E₁.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : L × L), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 p) ^ 2 + 1) :
    2 * k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t - coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have h_mem_hyp_646 : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω (Finset.mem_coe.2 h_step_hyp_36616)
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P h_step_hyp_36616
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_card_eq_hyp_78 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_mem_hyp_3966 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [h_card_eq_hyp_78, mul_comm]
    exact hI.hcard
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_step_hyp_37070 ⟨0, by omega⟩)
  have h_le_hyp_8702 := hI.hτ
  have h_le_hyp_10050 : 0 ≤ h_step_hyp_28944 := h_le_hyp_8702.trans hI.prop_fld_1744
  have h_step_hyp_23186 : τ ≤ h_step_hyp_28944 / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_hyp_44064
  have h_inj_hyp_128 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have h_card_hyp_158 : N'.card = k := by
    rw [h_step_hyp_44064, Finset.card_image_of_injective _ h_inj_hyp_128]
    simp
  have h_step_hyp_51838 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [h_step_hyp_44064]
  have h_eq_hyp_390 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prop_fld_2134 P h_step_hyp_36616)⟩
  have h_step_hyp_57612 : MatrixLinearNs1134 fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => h_mvpoly_poly_hyp_118 α o := by convert h_ideal_hyp_78.1
  obtain ⟨hcong, hnorm, -, -⟩ := core_arithmetic_prop_of_log_card_lem_28 (w.sys P h_step_hyp_8564) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)) w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hI.hn P h_step_hyp_36616)
    (by simp) h_mem_hyp_3966 hI.hb hI.val_fld_3706 h_eq_hyp_390 hI.hint h_step_hyp_51838 (by rw [h_card_hyp_158]; exact hk)
    (by rw [h_card_hyp_158]; exact hI.val_fld_2332) (by linarith only [hI.prop_fld_806]) h_mvpoly_poly_hyp_118 h_step_hyp_57612
  set x := zmodDef_344 (w.sys P h_step_hyp_8564) n b h_mvpoly_poly_hyp_118 ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) with h_step_hyp_6264
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let h_step_hyp_60430 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.matrix_linear_exists_lem_470 P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.matrix_linear_exists_lem_470 P n (α.2 • f γ θ)
  let inf_place_fld_8 : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • κ θ)
  have h_step_hyp_35194 : ∀ τ'', card_abs_prod_le_lem (fun o => h_mvpoly_poly_hyp_118 (some (.inr j), τ'') o ≠ w.matrix_linear_exists_lem_470 P n (τ'' • κ (Z o))) ≤ h_step_hyp_28944 := by
    intro τ''
    refine (ArtinGaloisNs788.artin_galois_le_lem_2338 (B := fun o => h_mvpoly_poly_hyp_118 (some (.inr j), τ'') o ≠ w.matrix_linear_exists_lem_470 P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (h_ideal_hyp_78.2 _ _) hκ).trans (by linarith only [h_step_hyp_23186, h_le_hyp_10050])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : card_abs_prod_le_lem (fun o => primeZmodZmodDef_6 h_mvpoly_poly_hyp_118 ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
      none o ≠ inf_place_fld_8 (Z o)) ≤ h_step_hyp_28944 := h_step_hyp_35194 convexMeasureDef_462
  have h_step_hyp_3272 := ArtinGaloisNs788.artin_galois_prop_lem_680 A₀ j convexMeasureDef_462
  have h_eq_hyp_4856 := ArtinGaloisNs788.artin_galois_prop_lem_2270 h_inj_hyp_84 convexMeasureDef_462
  have h_mem_hyp_4014 : ∀ α ∈ artinGaloisDef_660 A₀ j convexMeasureDef_462, card_abs_prod_le_lem (fun o => h_mvpoly_poly_hyp_118 α o ≠ h_step_hyp_60430 α (Z o)) ≤ h_step_hyp_28944 := by
    rintro ⟨a, τ''⟩ hα
    rcases ArtinGaloisNs788.artin_galois_exists_lem_36 hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have coeff_ne_zero_of_val_lem : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => h_inj_hyp_84 (Option.some_injective _ he ▸ hγ)
      have h_step_hyp_22132 : ∀ o, h_step_hyp_60430 (some γ, τ'') (Z o) = w.matrix_linear_exists_lem_470 P n (τ'' • V (some γ) o) := fun o => by
        simp only [h_step_hyp_60430, if_neg coeff_ne_zero_of_val_lem, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 fun o h => ?_) ((h_ideal_hyp_78.2 (some γ) τ'').trans (by linarith only [h_step_hyp_23186, h_le_hyp_10050]))
      rwa [h_step_hyp_22132 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have h_step_hyp_22132 : ∀ o, h_step_hyp_60430 (some (.inr j), τ₂) (Z o) = w.matrix_linear_exists_lem_470 P n (τ₂ • κ (Z o)) := fun o => by
        simp only [h_step_hyp_60430, if_pos rfl]
      refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 fun o h => ?_) (h_step_hyp_35194 τ₂)
      rwa [h_step_hyp_22132 o] at h
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by linarith only [core_arithmetic_eq_lem_1284]
  have h_eq_hyp_5290 := core_arithmetic_prop_of_log_card_lem (w.sys P h_step_hyp_8564) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)) w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hI.hn P h_step_hyp_36616) (by simp) h_mem_hyp_3966
    hI.hb hI.val_fld_3706 h_eq_hyp_390 hI.hint h_step_hyp_51838 (by rw [h_card_hyp_158]; exact hk) (by rw [h_card_hyp_158]; exact hI.val_fld_2332) h_le_hyp_10050 hI.card_fld
    h_mvpoly_poly_hyp_118 h_step_hyp_57612 none (by simpa [zmodDef_280] using h_step_hyp_51838) Z IsConvexMeasureExistsPred82 hΘ (artinGaloisDef_660 A₀ j convexMeasureDef_462) h_step_hyp_3272 h_eq_hyp_4856 inf_place_fld_8 h_step_hyp_60430 hL h_mem_hyp_4014 t.toNNReal
    (by rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318]; exact ht)
  have wi' := h_eq_hyp_5290 OnePoint.infty
  have hgm := artin_galois_eq_of_prime_lem_148 w.matrix_linear_mem_lem_64 (p := (P : ℕ)) (n := n) b j convexMeasureDef_462 hI.hb h_eq_hyp_390 (fun m μ => (hI.hint m μ).1) A₀ h_inj_hyp_84
    matrix_linear_exists_lem_1318
  have hgp : zmodDef_280 (P : ℕ) none = OnePoint.infty := rfl
  have h_le_hyp_4164 : sumPrimeDef_4 (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
      (artinGaloisDef_660 A₀ j convexMeasureDef_462) t.toNNReal = artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t := by
    exact hgm
  rw [h_le_hyp_4164, h_card_hyp_158, hgp] at wi'
  have h_step_hyp_3670 : ∀ v, (w.core P).convexMeasureDef_4 (x (cN v)) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 h_mvpoly_poly_hyp_118 ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w.combinatoricsGraphDef_32 P h_step_hyp_8564]
    rfl
  have h_step_hyp_49144 : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith only [hI.prop_fld_806]
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  have hx0 : norm_integral_eq_of_measurable_lem (x 0) ≤ MatrixLinearNs540 * T := by
    have hF : (fun o α => zmodZmodDef_24 h_mvpoly_poly_hyp_118 ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_mvpoly_poly_hyp_118 α o := by
      funext o α
      simp [zmodZmodDef_24]
    have h1 := Cone.log_card_le_lem_150 (w.sys P h_step_hyp_8564) hI.hb (ϱ := MatrixLinearNs540.toNNReal) (F := fun o α => h_mvpoly_poly_hyp_118 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_hyp_5542).2 (hI.val_fld_3706 α 0 μ)) (by convert h_ideal_hyp_78.1)
    have h_ne_zero_hyp_2016 : x 0 = Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h_step_hyp_8564) n b fun o α => h_mvpoly_poly_hyp_118 α o := by
      rw [h_step_hyp_6264, zmodDef_344, hF]
    rw [h_ne_zero_hyp_2016]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_le_hyp_5542]
    refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_5542
    have h_log_le_hyp_12 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_mem_hyp_3966 (hI.hn P h_step_hyp_36616) h_log_le_hyp_12 val_fld_2864
      _ = T := Real.sqrt_mul_self val_fld_2864
  have hxs : ∀ s, norm_integral_eq_of_measurable_lem (x s) ≤ MatrixLinearNs540 * T := by
    intro s
    have e : norm_integral_eq_of_measurable_lem (x s) = norm_integral_eq_of_measurable_lem (x 0) :=
      (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have h_step_hyp_40068 : PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem]
  have h_step_hyp_33464 : ∀ v, AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v =
      PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (AnalyticZeroFree.CombinatoricsGraphNs730.combinatorics_graph_prop_of_prime_lem P (cN v)).symm
  have h_inj_hyp_316 : Function.Injective (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN) := fun a a' h => by
    rw [h_step_hyp_33464, h_step_hyp_33464] at h
    exact h_inj_hyp_128 ((PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective h)
  have h_mem_hyp_2724 : ∀ v, Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P)) (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_step_hyp_33464]; exact Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective _
  have h_step_hyp_16110 : Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P)) OnePoint.infty = OnePoint.infty := by
    rw [← h_step_hyp_40068]; exact Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective _
  have h_step_hyp_2332 : N'.map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) = Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN) := by
    rw [h_step_hyp_44064, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_step_hyp_33464 v).symm
  have h_eq_hyp_1550 : (insert OnePoint.infty N').map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) =
      Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN) := by
    rw [Finset.map_insert, h_step_hyp_2332]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, Fin.lastCases_castSucc, Fin.lastCases_last, h_step_hyp_40068]
    tauto
  set z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
    Function.extend (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN) (fun v => w.zmodZmodDef P (D.z v)) 0 with h_step_hyp_5108
  have hz : ∀ v, z (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v) = w.zmodZmodDef P (D.z v) := fun v => h_inj_hyp_316.extend_apply _ _ v
  set core_arithmetic_ne_lem_176 := Function.update z OnePoint.infty (w.zmodZmodDef P (E₁.z (Fin.last k))) with h_step_hyp_26998
  have h_ne_hyp_454 : ∀ v, AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, core_arithmetic_ne_lem_176 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN v) = w.zmodZmodDef P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_step_hyp_26998, AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256]
    | cast u => simp [h_step_hyp_26998, AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, Function.update_of_ne (h_ne_hyp_454 u), hz, h_step_hyp_61536]
  set F₁ := t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z with h_step_hyp_36682
  set IsProdLePred14 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun s =>
    (w.core P).convexMeasureDef_4 (IsPrimeExistsPred20 x (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s)) with hfw
  set h_step_hyp_27920 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun s =>
    (w.core P).convexMeasureDef_4 (Function.update (IsPrimeExistsPred20 x) OnePoint.infty F₁ (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))
    with h_step_hyp_41064
  have h_step_hyp_24536 : ∀ v, IsProdLePred14 (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 h_mvpoly_poly_hyp_118
      ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, h_mem_hyp_2724]
    rw [← h_step_hyp_3670, ← h_step_hyp_49144]
    rfl
  have h_step_hyp_58748 : ∀ v, h_step_hyp_27920 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN v.castSucc) = IsProdLePred14 (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v) := by
    intro v
    simp only [h_step_hyp_41064, hfw, AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, Fin.lastCases_castSucc, h_mem_hyp_2724]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have h_step_hyp_22258 : Loc Z := IsConvexMeasureExistsPred82.1
  have h_inj_hyp_224 : Function.Injective (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256] at h; exact absurd h.symm (h_ne_hyp_454 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256] at h; exact absurd h (h_ne_hyp_454 u)
      | cast u' => simp only [AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, Fin.lastCases_castSucc] at h; rw [h_inj_hyp_316 h]
  have h_step_hyp_38314 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) z OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) IsProdLePred14 OnePoint.infty) ≤ k * e₁ := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_hyp_316 h]
    calc ∑ v, dist (z (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v)) (IsProdLePred14 (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, h_step_hyp_24536]; exact h_step_hyp_37070 v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).convexMeasureDef_4 F₁ = t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
    rw [h_step_hyp_36682, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_iff_lem_276 _ h_step_hyp_22258]
  have h_sum_le_hyp_20 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) core_arithmetic_ne_lem_176 OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) h_step_hyp_27920 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_hyp_224 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (core_arithmetic_ne_lem_176 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN v.castSucc))
            (h_step_hyp_27920 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, h_step_hyp_58748, h_step_hyp_61536, h_step_hyp_24536]; exact h_step_hyp_37070 v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [h_step_hyp_41064, AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, Fin.lastCases_last, h_step_hyp_16110, Function.update_self]
      rw [hF₁]; exact hy
  have h_step_hyp_30098 : ∀ u, norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x u) ≤ MatrixLinearNs540 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [IsPrimeExistsPred20, OnePoint.elim_infty]; rw [norm_integral_eq_of_measurable_lem, dist_self]; positivity
    | coe a => exact hxs _
  have h_mem_hyp_2262 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ 2 * T := by
    refine (log_card_sum_le_lem_20 h_step_hyp_22258).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have h_le_hyp_12868 : norm_integral_eq_of_measurable_lem F₁ ≤ t * √(2 * T) := by
    rw [h_step_hyp_36682, convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
    refine mul_le_mul_of_nonneg_left ?_ matrix_linear_exists_lem_1318
    calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) = √(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
      _ = √(PlacedTensorLiouville.MatrixLinearNs370.H Z) := by rw [convex_measure_eq_lem_5852 h_step_hyp_22258]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_mem_hyp_2262
  have h_le_hyp_10428 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) N' (IsPrimeExistsPred20 x) OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) := by
    refine (AnalyticZeroFree.CombinatoricsGraphNs730.sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_hyp_30098 u).trans ?_
    rw [h_card_hyp_158, nsmul_eq_mul]
  have h_le_hyp_10160 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert OnePoint.infty N') (Function.update (IsPrimeExistsPred20 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) + t * √(2 * T) := by
    refine (AnalyticZeroFree.CombinatoricsGraphNs730.sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_hyp_51838, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_hyp_12868
    refine (Finset.sum_le_card_nsmul N' _ (MatrixLinearNs540 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_hyp_51838 hu)]; exact h_step_hyp_30098 u
    · rw [h_card_hyp_158, nsmul_eq_mul]
  have h_step_hyp_62222 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) N' (IsPrimeExistsPred20 x) OnePoint.infty) =
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) IsProdLePred14 OnePoint.infty) := by
    rw [ArtinGaloisNs788.artin_galois_eq_of_prime_zmod_lem_36 w P, h_step_hyp_2332, h_step_hyp_40068]
  have h_step_hyp_32320 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert OnePoint.infty N') (Function.update (IsPrimeExistsPred20 x) OnePoint.infty F₁)
      OnePoint.infty) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) h_step_hyp_27920 OnePoint.infty) := by
    rw [ArtinGaloisNs788.artin_galois_eq_of_prime_zmod_lem_36 w P, h_eq_hyp_1550, h_step_hyp_40068]
  rw [h_step_hyp_62222, h_step_hyp_32320] at wi'
  rw [h_step_hyp_62222] at h_le_hyp_10428
  rw [h_step_hyp_32320] at h_le_hyp_10160
  set E := ArtinGaloisNs788.artinGaloisDef_506 w cN D hI.hg hI.hfin (by omega) with h_step_hyp_46612
  have artin_galois_le_lem_3434 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P h_mem_hyp_646) (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN v)) = 0 := by
    intro v
    simp [h_step_hyp_46612, ArtinGaloisNs788.artinGaloisDef_506, AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10, IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, coreArithmeticDef_198]
  have h_step_hyp_9076 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P h_mem_hyp_646) (E₁.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_step_hyp_53112]; simp [AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, matrixDef_176]
    | cast u => rw [h_step_hyp_51328]; simp [AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256, AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10, IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, coreArithmeticDef_198]
  have h_step_hyp_42380 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) z OnePoint.infty) ^ 2 :=
    (prime_inj_ne_zero_lem w ω hI.hω E).1 P h_mem_hyp_646 (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN) h_inj_hyp_316 artin_galois_le_lem_3434 z hz OnePoint.infty (0, 1)
      (by simp)
  have h_eq_hyp_1888 := polynomial_rings_le_of_mvpoly_poly_lem_152 h_mem_hyp_646 (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN) h_inj_hyp_224 h_step_hyp_9076 core_arithmetic_ne_lem_176 hzI OnePoint.infty (0, 1) (by simp)
  set norm_le_lem := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) core_arithmetic_ne_lem_176 OnePoint.infty)
  set h_norm_hyp_4 := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) h_step_hyp_27920 OnePoint.infty)
  set matrix_linear_le_lem_1332 := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) z OnePoint.infty)
  set h_norm_hyp_62 := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) IsProdLePred14 OnePoint.infty)
  have h_step_hyp_46682 : h_norm_hyp_4 - (k * e₁ + 3) ≤ norm_le_lem := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) h_step_hyp_27920 OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primeDef_256 P cN)) core_arithmetic_ne_lem_176 OnePoint.infty) 0
    rw [dist_comm] at h_sum_le_hyp_20
    simp only [norm_le_lem, h_norm_hyp_4, norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have h_nat_deg_eq_hyp_30 : matrix_linear_le_lem_1332 ≤ h_norm_hyp_62 + k * e₁ := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) z OnePoint.infty)
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (AnalyticZeroFree.CombinatoricsGraphNs730.primePrimeDef_10 P cN)) IsProdLePred14 OnePoint.infty) 0
    simp only [matrix_linear_le_lem_1332, h_norm_hyp_62, norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ MatrixLinearNs540 * T := by positivity
  have h_sum_hyp_338 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left val_fld_2864]; nlinarith only [hT]
  have h_mem_hyp_444 : (k : ℝ) * (MatrixLinearNs540 * T) + t * √(2 * T) ≤ 2 * k * (MatrixLinearNs540 * T) := by
    have : t * √(2 * T) ≤ MatrixLinearNs540 * T := mul_le_mul ht h_sum_hyp_338 (Real.sqrt_nonneg _) h_le_hyp_5542
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_eq_hyp_4092 := AnalyticZeroFree.CombinatoricsGraphNs730.combinatorics_graph_le_lem_708 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (by positivity) h_step_hyp_46682 h_le_hyp_10160
  have h_eq_hyp_4010 := AnalyticZeroFree.CombinatoricsGraphNs730.combinatorics_graph_le_lem_3198 (convex_measure_eq_zero_lem_728 _) h_nat_deg_eq_hyp_30 h_le_hyp_10428 (by positivity)
  have h1 : 2 * ((k : ℝ) * (MatrixLinearNs540 * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have := mul_le_mul h_mem_hyp_444 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have h_le_hyp_9770 : MatrixLinearNs540 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, hI.prop_fld_806]
    have : e₁ * e₁ ≤ (e₁ + 3) * (MatrixLinearNs540 * T) := mul_le_mul (by linarith) (hI.he₁.trans h_le_hyp_9770) he₀ (by linarith)
    have core_arithmetic_eq_lem_1694 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this core_arithmetic_eq_lem_1694]
  have h_eq_hyp_9622 : 2 * ((k : ℝ) * (MatrixLinearNs540 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (MatrixLinearNs540 * T) ≤ k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (MatrixLinearNs540 * T))
      linarith only [this]
    linarith only [this]
  have h_le_hyp_11322 : 0 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by positivity
  have h_eq_hyp_3808 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by positivity
  unfold coreArithmeticDef_1628
  linarith only [h_eq_hyp_1888, h_step_hyp_42380, h_eq_hyp_4092, h_eq_hyp_4010, wi', h1, h2', h_eq_hyp_9622, h_le_hyp_11322, h_eq_hyp_3808]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
