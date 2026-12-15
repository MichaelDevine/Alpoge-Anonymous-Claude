module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart72
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1620
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLogPart3
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs28
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart61

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

open Classical in
theorem artin_galois_prop_of_prime_inj_lem_2 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D) (h3 : 3 * τ ≤ h_step_hyp_28944)
    {P : Nat.Primes} (h_step_hyp_36616 : P ∈ ω.S) (h_mvpoly_poly_hyp_118 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (h_ideal_hyp_78 : w.IsPrimeZmodPropPred2 P n τ h_mvpoly_poly_hyp_118 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_step_hyp_37070 : ∀ v, dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
      (zmodZmodDef_24 h_mvpoly_poly_hyp_118 (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : card_abs_prod_le_lem (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_step_hyp_28944 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsConvexMeasureEqPred184 (V (some γ)) Z)
    (E₁ : w.ArtinGaloisNs1830 (k + 1)) (h_step_hyp_51328 : ∀ v : Fin k, E₁.submoduleZmodDef_2 v.castSucc = coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))
    (h_step_hyp_53112 : E₁.submoduleZmodDef_2 (Fin.last k) = coreArithmeticDef_198 (convexMeasureDef_462 • u)) (h_step_hyp_61536 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.zmodZmodDef P (E₁.z (Fin.last k))) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ nd : Fin (k + 1) → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E₁.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.zmodZmodDef P (E₁.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : L × L), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 p) ^ 2 + 1) :
    2 * k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t - coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P h_step_hyp_36616
  have hP : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω (Finset.mem_coe.2 h_step_hyp_36616)
  have hk := hI.hk
  have hT := hI.hT
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_8702 := hI.hτ
  have prop_fld_1744 := hI.prop_fld_1744
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith only [hI.prop_fld_806]
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  have h_mem_hyp_2236 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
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
  have h_eq_hyp_390 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prop_fld_2134 P h_step_hyp_36616)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_step_hyp_37070 ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', h_step_hyp_23824, -, -, h_step_hyp_20436, h_eq_hyp_8652, h_step_hyp_60400, h_ne_zero_hyp_1368⟩ :=
    artin_galois_prop_of_prime_zmod_lem_28 w hP h7 n j convexMeasureDef_462 b hI.heq hI.hb V h_mvpoly_poly_hyp_118 h_ideal_hyp_78 u Z κ (τ' := h_step_hyp_28944 / 3) hκ A₀ κ' hκ'
  obtain ⟨convexMeasureDef_132, h_sqrt_le_hyp_74, h_step_hyp_57954⟩ : ∃ convexMeasureDef_132 : ℤ, ((convexMeasureDef_132 : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u) ∧
      card_abs_prod_le_lem (fun o => primeZmodZmodDef_6 E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
        (some convexMeasureDef_132) o ≠ w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • κ (Z o))) ≤ 2 * τ + h_step_hyp_28944 / 3 := by
    rcases Nat.eq_zero_or_pos n with core_arithmetic_le_lem_1142 | hn1
    · subst core_arithmetic_le_lem_1142
      refine ⟨((w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (primeZmodZmodDef_6 E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
            (some (((w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u)).val : ℕ) : ℤ)) o ≠ w.matrix_linear_exists_lem_470 P 0 (convexMeasureDef_462 • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : card_abs_prod_le_lem (fun o => primeZmodZmodDef_6 E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (some (((w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u)).val : ℕ) : ℤ)) o ≠
              w.matrix_linear_exists_lem_470 P 0 (convexMeasureDef_462 • κ (Z o))) = 0 := by
          unfold card_abs_prod_le_lem
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [h_le_hyp_8702, prop_fld_1744]
    · refine ⟨s, ?_, h_eq_hyp_8652⟩
      rw [← w.zmod_eq_lem_788 hP (j := 1) (n := n) hn1 (convexMeasureDef_462 • u), ← hs, map_intCast]
  have artin_galois_eq_lem_4258 : ∀ v, ((convexMeasureDef_132 : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← h_sqrt_le_hyp_74, w.zmod_eq_lem_88 hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (convexMeasureDef_132 - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set CombinatoricsGraphNs1088 : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_tot_deg_le_hyp_6
  have h_inj_hyp_128 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : CombinatoricsGraphNs1088.card = k := by
    rw [h_tot_deg_le_hyp_6, Finset.card_image_of_injective _ h_inj_hyp_128]
    simp
  have h_step_hyp_51838 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ CombinatoricsGraphNs1088 := by simp [h_tot_deg_le_hyp_6]
  have h_step_hyp_504 : zmodDef_280 (P : ℕ) (some convexMeasureDef_132) = ((convexMeasureDef_132 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have h_eq_hyp_2804 : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ zmodDef_280 (P : ℕ) (some convexMeasureDef_132) := by
    intro v h
    rw [h_step_hyp_504] at h
    exact artin_galois_eq_lem_4258 v (OnePoint.coe_injective h).symm
  have h_step_hyp_17762 : zmodDef_280 (P : ℕ) (some convexMeasureDef_132) ∉ CombinatoricsGraphNs1088 := by
    rw [h_tot_deg_le_hyp_6, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact h_eq_hyp_2804 v h
  have h_step_hyp_3272 : ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ∉ artinGaloisDef_1620 A₀ convexMeasureDef_462 := by simp [artinGaloisDef_1620]
  have h_eq_hyp_4856 : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) ∉ artinGaloisDef_1620 A₀ convexMeasureDef_462 := by simp [artinGaloisDef_1620, h_inj_hyp_84]
  have h_deriv_norm_hyp : 2 * τ + h_step_hyp_28944 / 3 ≤ h_step_hyp_28944 := by linarith only [h3]
  have h_mem_hyp_4014 : ∀ α ∈ artinGaloisDef_1620 A₀ convexMeasureDef_462, card_abs_prod_le_lem (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.matrix_linear_exists_lem_470 P n (α.2 • κ θ)) fun γ => w.matrix_linear_exists_lem_470 P n (α.2 • κ' γ θ)) α (Z o)) ≤ h_step_hyp_28944 := by
    rintro ⟨h_le_hyp_4946, h_step_hyp_20330⟩ hα
    simp only [artinGaloisDef_1620, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', h_step_hyp_51768, rfl, rfl⟩
    · exact (h_ne_zero_hyp_1368 γ hγ h_step_hyp_20330).trans prop_fld_1744
    · exact (h_step_hyp_60400 τ'' h_step_hyp_51768).trans h_deriv_norm_hyp
  obtain ⟨hcong, hnorm, -, -⟩ := core_arithmetic_prop_of_log_card_lem_28 (w.sys P h7) b CombinatoricsGraphNs1088 (i := ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)) w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hI.hn P h_step_hyp_36616)
    (by simp) h_mem_hyp_3966 hI.hb hI.val_fld_3706 h_eq_hyp_390 hI.hint h_step_hyp_51838 (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.val_fld_2332) (by linarith only [hI.prop_fld_806]) E' h_step_hyp_23824
  set x := zmodDef_344 (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) with h_step_hyp_6264
  have h_eq_hyp_5290 := core_arithmetic_prop_of_log_card_lem (w.sys P h7) b CombinatoricsGraphNs1088 (i := ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)) w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hI.hn P h_step_hyp_36616) (by simp) h_mem_hyp_3966
    hI.hb hI.val_fld_3706 h_eq_hyp_390 hI.hint h_step_hyp_51838 (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.val_fld_2332)
    (le_trans h_le_hyp_8702 prop_fld_1744) hI.card_fld E' h_step_hyp_23824 (some convexMeasureDef_132) h_step_hyp_17762 Z IsConvexMeasureExistsPred82 hΘ (artinGaloisDef_1620 A₀ convexMeasureDef_462) h_step_hyp_3272 h_eq_hyp_4856
    (fun θ => w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • κ θ)) (fun α θ => α.1.elim (w.matrix_linear_exists_lem_470 P n (α.2 • κ θ)) fun γ => w.matrix_linear_exists_lem_470 P n (α.2 • κ' γ θ))
    (h_step_hyp_57954.trans h_deriv_norm_hyp) h_mem_hyp_4014 t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [core_arithmetic_eq_lem_1284])]; exact ht)
  have matrixDef_798 := h_eq_hyp_5290 OnePoint.infty
  rw [hNcard, artin_galois_prop_of_prime_lem_24 w.matrix_linear_mem_lem_64 b j convexMeasureDef_462 hI.hb h_eq_hyp_390 hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [core_arithmetic_eq_lem_1284] : (0 : ℝ) ≤ t)] at matrixDef_798
  have hx0 : norm_integral_eq_of_measurable_lem (x 0) ≤ MatrixLinearNs540 * T := by
    have hF : (fun o α => zmodZmodDef_24 E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [zmodZmodDef_24]
    have h1 := Cone.log_card_le_lem_150 (w.sys P h7) hI.hb (ϱ := MatrixLinearNs540.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_hyp_5542).2 (hI.val_fld_3706 α 0 μ)) h_step_hyp_23824
    have h_ne_zero_hyp_2016 : x 0 = Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n b fun o α => E' α o := by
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
  have h_step_hyp_30098 : ∀ u, norm_integral_eq_of_measurable_lem (IsPrimeExistsPred20 x u) ≤ MatrixLinearNs540 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [IsPrimeExistsPred20, OnePoint.elim_infty]; rw [norm_integral_eq_of_measurable_lem, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (PrimeZmodPrimeStruct P) := PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)
  let nd : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let h_step_hyp_63136 : Fin (k + 1) → OnePoint (PrimeZmodPrimeStruct P) := fun v => Fin.lastCases (ρ (zmodDef_280 (P : ℕ) (some convexMeasureDef_132))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp h_inj_hyp_128
  have h_ne_hyp_88 : ∀ v, nd v ≠ ρ (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) := fun v h => h_eq_hyp_2804 v (ρ.injective h)
  have h_inj_hyp_54 : Function.Injective h_step_hyp_63136 := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [h_step_hyp_63136, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_hyp_88 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [h_step_hyp_63136, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_hyp_88 u)
      | cast u' => simp only [h_step_hyp_63136, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = CombinatoricsGraphNs1088.map ρ := by
    rw [h_tot_deg_le_hyp_6, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_step_hyp_62672 : Finset.univ.image h_step_hyp_63136 = (insert (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) CombinatoricsGraphNs1088).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', h_step_hyp_63136,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have h_step_hyp_55522 : ∀ c : ℤ, IsMatrixMatrixEqPred14 (w.ι P hP) (coreArithmeticDef_198 ((c : ℤ) : 𝓞 L))
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, coreArithmeticDef_198]
  have hPK : ((P : ℕ) : PrimeZmodPrimeStruct P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (convexMeasureDef_462 • u) = ((convexMeasureDef_132 : ℤ) : PrimeZmodPrimeStruct P) := by
    rw [w.prime_mem_fld_2 P hP, ← w.matrix_eq_lem_658 hP 1 (convexMeasureDef_462 • u), ← h_sqrt_le_hyp_74, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have h_step_hyp_25084 : IsMatrixMatrixEqPred14 (w.ι P hP) (coreArithmeticDef_198 (convexMeasureDef_462 • u)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (ρ (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)))) = 0 := by
    simp [ρ, PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, coreArithmeticDef_198, zmodDef_280, hι]
  set CombinatoricsGraphNs948 := ArtinGaloisNs620.artinGaloisDef_506 w cN D hI.hg hI.hfin (by omega) with h_step_hyp_51920
  have h_step_hyp_5778 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (CombinatoricsGraphNs948.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := fun v => h_step_hyp_55522 (cN v)
  have h_step_hyp_21738 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E₁.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (h_step_hyp_63136 v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_step_hyp_53112]; simp only [h_step_hyp_63136, Fin.lastCases_last]; exact h_step_hyp_25084
    | cast v => rw [h_step_hyp_51328 v]; simp only [h_step_hyp_63136, Fin.lastCases_castSucc]; exact h_step_hyp_55522 (cN v)
  let deriv_norm_eq_zero_of_supp_lem : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := Function.extend nd (fun v => w.zmodZmodDef P (D.z v)) 0
  have h_step_hyp_12788 : ∀ v, deriv_norm_eq_zero_of_supp_lem (nd v) = w.zmodZmodDef P (CombinatoricsGraphNs948.z v) := fun v => hnd.extend_apply _ _ _
  let prop_fld_264 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := Function.extend h_step_hyp_63136 (fun v => w.zmodZmodDef P (E₁.z v)) 0
  have h_abs_hyp_52 : ∀ v, prop_fld_264 (h_step_hyp_63136 v) = w.zmodZmodDef P (E₁.z v) := fun v => h_inj_hyp_54.extend_apply _ _ _
  have h_step_hyp_42380 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) deriv_norm_eq_zero_of_supp_lem (ρ OnePoint.infty)) ^ 2 :=
    (prime_inj_ne_zero_lem w ω hI.hω CombinatoricsGraphNs948).1 P hP nd hnd h_step_hyp_5778 deriv_norm_eq_zero_of_supp_lem h_step_hyp_12788 (ρ OnePoint.infty) (0, 1) (by simp)
  have h_eq_hyp_1888 := polynomial_rings_le_of_mvpoly_poly_lem_152 hP h_step_hyp_63136 h_inj_hyp_54 h_step_hyp_21738 prop_fld_264 h_abs_hyp_52 (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z with h_step_hyp_36682
  let IsProdLePred14 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun r => (w.core P).convexMeasureDef_4 (IsPrimeExistsPred20 x (Function.invFun ρ r))
  let h_step_hyp_41550 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun r =>
    (w.core P).convexMeasureDef_4 (Function.update (IsPrimeExistsPred20 x) (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) F₁ (Function.invFun ρ r))
  have h_step_hyp_10590 : ∀ v, IsProdLePred14 (nd v) = (w.core P).convexMeasureDef_4 (x (cN v)) := by
    intro v
    simp only [IsProdLePred14, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).convexMeasureDef_4 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_step_hyp_62284 : ∀ v, dist (w.zmodZmodDef P (D.z v)) (IsProdLePred14 (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).convexMeasureDef_4 (x (cN v)) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E' ((none : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w.combinatoricsGraphDef_32 P h7]
      rfl
    rw [h_step_hyp_10590, e, h_step_hyp_20436]
    exact h_step_hyp_37070 v
  have h_step_hyp_63294 : ∀ v, h_step_hyp_41550 (h_step_hyp_63136 v.castSucc) = IsProdLePred14 (nd v) := by
    intro v
    simp only [h_step_hyp_41550, IsProdLePred14, h_step_hyp_63136, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (h_eq_hyp_2804 v)]
  have hF₁ : (w.core P).convexMeasureDef_4 F₁ = t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
    rw [h_step_hyp_36682, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_iff_lem_276 _ IsConvexMeasureExistsPred82.1]
  have h_step_hyp_38314 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) deriv_norm_eq_zero_of_supp_lem (ρ OnePoint.infty))
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) IsProdLePred14 (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (deriv_norm_eq_zero_of_supp_lem (nd v)) (IsProdLePred14 (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [h_step_hyp_12788]; exact h_step_hyp_62284 v
      _ = k * e₁ := by simp
  have h_sum_le_hyp_20 : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) prop_fld_264 (ρ OnePoint.infty))
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) h_step_hyp_41550 (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_inj_hyp_54 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (prop_fld_264 (h_step_hyp_63136 v.castSucc)) (h_step_hyp_41550 (h_step_hyp_63136 v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [h_abs_hyp_52, h_step_hyp_63294, h_step_hyp_61536]; exact h_step_hyp_62284 v
        _ = k * e₁ := by simp
    · rw [h_abs_hyp_52]
      simp only [h_step_hyp_41550, h_step_hyp_63136, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have h_step_hyp_62222 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) CombinatoricsGraphNs1088 (IsPrimeExistsPred20 x) OnePoint.infty) =
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) IsProdLePred14 (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : convexMeasureDef_844 (P : ℕ) (CombinatoricsGraphNs1088.map ρ) IsProdLePred14 (ρ OnePoint.infty) = (w.core P).convexMeasureDef_4
        (convexMeasureDef_844 (P : ℕ) (CombinatoricsGraphNs1088.map ρ) (fun r => IsPrimeExistsPred20 x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      convex_measure_prop_lem_1358 (P : ℕ) (CombinatoricsGraphNs1088.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).matrixLinearDef_900 Unit)
    rw [hhom, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
    rfl
  have h_step_hyp_32320 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) CombinatoricsGraphNs1088)
      (Function.update (IsPrimeExistsPred20 x) (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) F₁) OnePoint.infty) =
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) h_step_hyp_41550 (ρ OnePoint.infty)) := by
    rw [h_step_hyp_62672]
    have hhom : convexMeasureDef_844 (P : ℕ) ((insert (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) CombinatoricsGraphNs1088).map ρ) h_step_hyp_41550 (ρ OnePoint.infty) =
        (w.core P).convexMeasureDef_4 (convexMeasureDef_844 (P : ℕ) ((insert (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) CombinatoricsGraphNs1088).map ρ)
          (fun r => Function.update (IsPrimeExistsPred20 x) (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      convex_measure_prop_lem_1358 (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).matrixLinearDef_900 Unit)
    rw [hhom, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
    rfl
  have h_mem_hyp_2262 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ 2 * T := by
    refine (log_card_sum_le_lem_20 IsConvexMeasureExistsPred82.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have h_sum_hyp_338 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have h_le_hyp_12868 : norm_integral_eq_of_measurable_lem F₁ ≤ t * T := by
    rw [h_step_hyp_36682, convex_measure_eq_lem_6884, Real.coe_toNNReal _ (by linarith only [core_arithmetic_eq_lem_1284])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [core_arithmetic_eq_lem_1284])
    calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) = √(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
      _ = √(PlacedTensorLiouville.MatrixLinearNs370.H Z) := by rw [convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_mem_hyp_2262
      _ ≤ T := h_sum_hyp_338
  have h_le_hyp_10428 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) CombinatoricsGraphNs1088 (IsPrimeExistsPred20 x) OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) := by
    refine (CombinatoricsGraphNs730.sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => h_step_hyp_30098 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have h_le_hyp_10160 : norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) CombinatoricsGraphNs1088)
      (Function.update (IsPrimeExistsPred20 x) (zmodDef_280 (P : ℕ) (some convexMeasureDef_132)) F₁) OnePoint.infty) ≤ k * (MatrixLinearNs540 * T) + t * T := by
    refine (CombinatoricsGraphNs730.sum_le_of_prime_zmod_lem_8 _ _ _).trans ?_
    rw [Finset.sum_insert h_step_hyp_17762, Function.update_self, add_comm]
    refine add_le_add ?_ h_le_hyp_12868
    refine (Finset.sum_le_card_nsmul CombinatoricsGraphNs1088 _ (MatrixLinearNs540 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_step_hyp_17762 hu)]; exact h_step_hyp_30098 u
    · rw [hNcard, nsmul_eq_mul]
  rw [h_step_hyp_62222, h_step_hyp_32320] at matrixDef_798
  rw [h_step_hyp_62222] at h_le_hyp_10428
  rw [h_step_hyp_32320] at h_le_hyp_10160
  set A := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) prop_fld_264 (ρ OnePoint.infty)) with hA
  set A' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) h_step_hyp_41550 (ρ OnePoint.infty)) with hA'
  set B₀ := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) deriv_norm_eq_zero_of_supp_lem (ρ OnePoint.infty)) with hB₀
  set B' := norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) IsProdLePred14 (ρ OnePoint.infty)) with hB'
  have h_step_hyp_46682 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) h_step_hyp_41550 (ρ OnePoint.infty))
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image h_step_hyp_63136) prop_fld_264 (ρ OnePoint.infty)) 0
    rw [dist_comm] at h_sum_le_hyp_20
    simp only [hA, hA', norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have h_nat_deg_eq_hyp_30 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) deriv_norm_eq_zero_of_supp_lem (ρ OnePoint.infty))
      (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) IsProdLePred14 (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', norm_integral_eq_of_measurable_lem] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [core_arithmetic_exists_lem_758]
  have hQ : 0 ≤ MatrixLinearNs540 * T := by positivity
  have h_mem_hyp_444 : (k : ℝ) * (MatrixLinearNs540 * T) + t * T ≤ 2 * k * (MatrixLinearNs540 * T) := by
    have : t * T ≤ MatrixLinearNs540 * T := mul_le_mul_of_nonneg_right ht val_fld_2864
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have h_eq_hyp_4092 := CombinatoricsGraphNs730.combinatorics_graph_le_lem_708 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (by positivity) h_step_hyp_46682 h_le_hyp_10160
  have h_eq_hyp_4010 := CombinatoricsGraphNs730.combinatorics_graph_le_lem_3198 (convex_measure_eq_zero_lem_728 _) h_nat_deg_eq_hyp_30 h_le_hyp_10428 (by positivity)
  have h1 : 2 * ((k : ℝ) * (MatrixLinearNs540 * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T) := by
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
  linarith only [h_eq_hyp_1888, h_step_hyp_42380, h_eq_hyp_4092, h_eq_hyp_4010, matrixDef_798, h1, h2', h_eq_hyp_9622, h_le_hyp_11322, h_eq_hyp_3808]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
