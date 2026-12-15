import Proofs.WittSubspace.FlatExt
import Proofs.CoreArithmetic.Data2LogAbsEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain
open NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace WittSubspaceNs96

variable {F : Type} [Field F] [NumberField F]

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem witt_subspace_le_of_inf_place_lem_12 (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  unfold logHeightFinrankDef_2
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem inf_place_log_prop_of_abs_lem_2 (x : F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
  · exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  · intro w _
    exact pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'

theorem inf_place_log_prop_of_finrank_sum_lem (x : 𝓞 F) (hx : x ≠ 0) :
    (finrank ℚ F : ℝ) * logNorm x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast]
  rw [← PolynomialRingsNs232.Data2.CoreArithmeticNs1100.finrank_log_abs_eq_lem x hx, e, inf_place_log_prop_of_abs_lem_2 _ hx']

theorem inf_place_log_prop_of_sum_lem (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  rw [← inf_place_log_prop_of_finrank_sum_lem x hx]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm Arithmetic2.artinGaloisDef
  exact mul_nonneg hd.le (div_nonneg (Real.log_nonneg (le_max_left _ _)) hd.le)

theorem prod_le_of_inf_place_log_lem (a b : InfinitePlace F → ℝ) (ha : ∀ w, 0 < a w) (hb : ∀ w, 0 < b w)
    (h : ∑ w, (w.mult : ℝ) * Real.log (a w) ≤ ∑ w, (w.mult : ℝ) * Real.log (b w)) :
    ∏ w, a w ^ w.mult ≤ ∏ w, b w ^ w.mult := by
  have e : ∀ c : InfinitePlace F → ℝ, (∀ w, 0 < c w) →
      ∏ w, c w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (c w)) := by
    intro c hc
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ => by rw [← Real.log_pow, Real.exp_log (pow_pos (hc w) _)]
  rw [e a ha, e b hb]
  exact Real.exp_le_exp.mpr h

end WittSubspaceNs96

set_option maxHeartbeats 1000000 in
open WittSubspaceNs96 in
theorem finrank_lt_lem_54 : WittSubspaceNs96 := by
  intro hcov F _ _ ι κ Φ Ψ _ n k c Δ hΦ hΔ h_step_hyp_47216 h_eq_hyp_5498
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_hyp_240 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = finrank ℚ F * a := fun a => by
    rw [← Finset.sum_mul, h_step_hyp_6248]
  have h_sum_hyp_90 : ∀ a b : InfinitePlace F → ℝ, (∀ w, a w ≤ b w) →
      ∑ w, (w.mult : ℝ) * a w ≤ ∑ w, (w.mult : ℝ) * b w := fun a b h =>
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (Nat.cast_nonneg _)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by
    have : 0 < Fintype.card Φ := Fintype.card_pos_iff.mpr ⟨c.inf w₀⟩
    exact_mod_cast this.trans_le hΦ
  have hcard : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  have h_ne_zero_hyp_2022 : 0 < c.θ := by linarith
  have hE : (c.E : ℝ) ≤ k := by exact_mod_cast c.size.2.1
  have val_fld_4140 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast (c.lead f).1.2.2.2
  have hK2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have h_mvpoly_poly_eq_hyp_2 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hμ : 0 < finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  have h_le_hyp_1574 : (c.E : ℝ) * c.θ ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_right (hE.trans h_mvpoly_poly_eq_hyp_2) h_ne_zero_hyp_2022.le
  have h_le_hyp_5644 : (k : ℝ) ^ 2 * c.θ ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_right hK2 h_ne_zero_hyp_2022.le
  have h_le_hyp_2290 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left h_ne_zero_hyp_2022.le (schemes_curves_mem_lem_272.trans h_mvpoly_poly_eq_hyp_2)
  have h_le_hyp_10016 : 40 * (k : ℝ) ≤ (k : ℝ) ^ 3 * c.θ := by nlinarith
  have h_le_hyp_6862 : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have h_step_hyp_14618 : ∀ f, ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≠ 0 := fun f => by exact_mod_cast h_le_hyp_6862 f
  have h_lt_hyp_2188 : ∀ f (w : InfinitePlace F), 0 < w ((aeval c.z (c.Λ f) : 𝓞 F) : F) := fun f w =>
    InfinitePlace.pos_iff.mpr (h_step_hyp_14618 f)
  have h_le_hyp_6234 : ∀ f (w : InfinitePlace F), w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (c.lam f * c.θ) :=
    fun f w => (inf_place_le_lem_24 w _).trans ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.mpr (c.lead f).2.2))
  have h_step_hyp_46976 : ∀ f (w : InfinitePlace F), Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) ≤ c.lam f * c.θ :=
    fun f w => (Real.log_le_iff_le_exp (h_lt_hyp_2188 f w)).mpr (h_le_hyp_6234 f w)
  have hV : ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| ≤ finrank ℚ F * ((k : ℝ) ^ 3 * c.θ) := by
    have h1 := c.bounded
    have h2 : 0 ≤ ∑ v ∈ c.S, (c.up v : ℝ) * mass_2 v := Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) (by unfold mass_2; exact Real.log_natCast_nonneg _)
    push_cast at h1 ⊢
    linarith
  obtain ⟨X, hX⟩ : ∃ X : InfinitePlace F → ℝ, ∀ w, X w = (10 * (k : ℝ) ^ 3 - c.E) * c.θ + c.V w :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Φ → InfinitePlace F → ℝ, ∀ f w, s f w = min (X w - Real.log (8 * k) -
      Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Φ → InfinitePlace F → ℝ, ∀ f w, t f w = if c.inf w = f then
      3 / 4 * Real.exp (X w) / w ((aeval c.z (c.Λ f) : 𝓞 F) : F) else 0 := ⟨_, fun _ _ => rfl⟩
  have matrix_linear_exists_lem_1318 : ∀ f w, 0 ≤ t f w := fun f w => by
    rw [ht]
    split_ifs
    · exact div_nonneg (by positivity) (h_lt_hyp_2188 f w).le
    · exact le_rfl
  have h_lt_hyp_2100 : 0 < 8 * (k : ℝ) := by linarith
  have h_log_hyp_394 : Real.log (8 * k) ≤ 8 * k := (Real.log_le_sub_one_of_pos h_lt_hyp_2100).trans (by linarith)
  have h_log_le_hyp_560 : 0 ≤ Real.log (8 * k) := Real.log_nonneg (by linarith)
  have h_exp_hyp_184 : ∀ f w, Real.exp (s f w) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (X w) / (8 * k) := by
    intro f w
    have hL := h_lt_hyp_2188 f w
    have h1 : Real.exp (s f w) ≤ Real.exp (X w - Real.log (8 * k) - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) :=
      Real.exp_le_exp.mpr ((hs f w).le.trans (min_le_left _ _))
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log h_lt_hyp_2100, Real.exp_log hL] at h1
    calc Real.exp (s f w) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F)
        ≤ Real.exp (X w) / (8 * k) / w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) :=
          mul_le_mul_of_nonneg_right h1 hL.le
      _ = Real.exp (X w) / (8 * k) := div_mul_cancel₀ _ hL.ne'
  have hsB : ∀ f w, Real.exp (s f w) ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) := fun f w =>
    Real.exp_le_exp.mpr ((hs f w).le.trans (min_le_right _ _))
  have h_log_le_hyp_12 : ∀ f, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp (s f w) / finrankExpDef_4 F) := by
    intro f
    have hA : ∀ w : InfinitePlace F, Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) ≤
        logHeightFinrankDef_2 Δ + (k : ℝ) ^ 3 * c.θ := by
      intro w
      have h_lt_hyp_2000 : 0 < w (Δ : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hΔ)
      have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ g, w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := Finset.prod_pos fun g _ => h_lt_hyp_2188 g w
      have e : w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) = w (Δ : F) * ∏ g, w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := by
        push_cast
        rw [map_mul, map_prod]
      rw [e, Real.log_mul h_lt_hyp_2000.ne' mvpoly_poly_tot_deg_le_lem_206.ne', Real.log_prod (fun g _ => (h_lt_hyp_2188 g w).ne')]
      have h1 : Real.log (w (Δ : F)) ≤ logHeightFinrankDef_2 Δ :=
        (Real.log_le_iff_le_exp h_lt_hyp_2000).mpr ((inf_place_le_lem_24 w _).trans (finrank_exp_le_lem_14 Δ))
      have h2 : ∑ g, Real.log (w ((aeval c.z (c.Λ g) : 𝓞 F) : F)) ≤ (k : ℝ) ^ 3 * c.θ := by
        calc ∑ g, Real.log (w ((aeval c.z (c.Λ g) : 𝓞 F) : F)) ≤ ∑ _g : Φ, (k : ℝ) ^ 2 * c.θ :=
              Finset.sum_le_sum fun g _ => (h_step_hyp_46976 g w).trans (mul_le_mul_of_nonneg_right (val_fld_4140 g) h_ne_zero_hyp_2022.le)
          _ = Fintype.card Φ * ((k : ℝ) ^ 2 * c.θ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ k * ((k : ℝ) ^ 2 * c.θ) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (k : ℝ) ^ 3 * c.θ := by ring
      linarith
    have hB : ∀ w : InfinitePlace F, (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) - |c.V w| -
        Real.log (finrankExpDef_4 F) ≤ Real.log (Real.exp (s f w) / finrankExpDef_4 F) := by
      intro w
      rw [Real.log_div (Real.exp_pos _).ne' hμ.ne', Real.log_exp, hs]
      have h1 := h_step_hyp_46976 f w
      have h4 : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (val_fld_4140 f) h_ne_zero_hyp_2022.le
      have h3 := neg_abs_le (c.V w)
      have h5 := abs_nonneg (c.V w)
      apply sub_le_sub_right
      rw [hX]
      refine le_min ?_ ?_ <;> nlinarith
    have h_eq_hyp_1946 : Real.log (finrankExpDef_4 F) ≤ Real.log (3 * finrankExpDef_4 F) := Real.log_le_log hμ (by linarith)
    have key : logHeightFinrankDef_2 Δ + (k : ℝ) ^ 3 * c.θ + (k : ℝ) ^ 3 * c.θ ≤
        (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) - Real.log (finrankExpDef_4 F) := by
      nlinarith
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (logHeightFinrankDef_2 Δ + (k : ℝ) ^ 3 * c.θ) := h_sum_hyp_90 _ _ hA
      _ = finrank ℚ F * (logHeightFinrankDef_2 Δ + (k : ℝ) ^ 3 * c.θ) := h_sum_hyp_240 _
      _ ≤ finrank ℚ F * ((10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) -
            Real.log (finrankExpDef_4 F)) - ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| := by
          linarith [mul_le_mul_of_nonneg_left key hd.le]
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * ((10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ -
            Real.log (8 * k) - |c.V w| - Real.log (finrankExpDef_4 F)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, h_sum_hyp_240]
          ring
      _ ≤ _ := h_sum_hyp_90 _ _ hB
  have h_sum_mem_hyp_116 : ∀ f, ∃ y : 𝓞 F, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y ∧
      ∀ w : InfinitePlace F, |w (y : F) - t f w| ≤ Real.exp (s f w) := by
    intro f
    have hP0 : Δ * ∏ g, aeval c.z (c.Λ g) ≠ 0 :=
      mul_ne_zero hΔ (Finset.prod_ne_zero_iff.mpr fun g _ => h_le_hyp_6862 g)
    have h_step_hyp_56518 : (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) ≠ 0 := by exact_mod_cast hP0
    have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) ≠ 0 :=
      fun h => h_step_hyp_56518 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)
    have hN : ∀ w : InfinitePlace F, 0 < Real.exp (s f w) / finrankExpDef_4 F := fun w =>
      div_pos (Real.exp_pos _) hμ
    have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰
        (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) : ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (Real.exp (s f w) / finrankExpDef_4 F) ^ w.mult := by
      rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm]
      exact prod_le_of_inf_place_log_lem _ _ (fun w => InfinitePlace.pos_iff.mpr h_step_hyp_56518) hN (h_log_le_hyp_12 f)
    obtain ⟨u, hu, h_eq_hyp_3334⟩ := hcov F (FractionalIdeal.spanSingleton (𝓞 F)⁰
      (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) (fun w => Real.exp (s f w) / finrankExpDef_4 F) hI hN hnorm
      (mixedSpaceOfRealSpace (t f))
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
    refine ⟨a * (Δ * ∏ g, aeval c.z (c.Λ g)), dvd_mul_left _ _, fun w => ?_⟩
    have hx : normAtPlace w (mixedSpaceOfRealSpace (t f)) = t f w :=
      normAtPlace_mixedSpaceOfRealSpace (matrix_linear_exists_lem_1318 f w)
    have hu' : normAtPlace w (mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))) =
        w (((a * (Δ * ∏ g, aeval c.z (c.Λ g)) : 𝓞 F)) : F) := by
      rw [normAtPlace_apply, Algebra.smul_def]
      push_cast
      rfl
    have h1 := normAtPlace_add_le w
      (mixedSpaceOfRealSpace (t f) - mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)))
      (mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)))
    have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (t f))
      (-(mixedSpaceOfRealSpace (t f) - mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))))
    rw [sub_add_cancel, hx, hu'] at h1
    rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
    have h3 : normAtPlace w (mixedSpaceOfRealSpace (t f) -
        mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))) ≤ Real.exp (s f w) := by
      calc _ ≤ finrankExpDef_4 F * (Real.exp (s f w) / finrankExpDef_4 F) := h_eq_hyp_3334 w
        _ = Real.exp (s f w) := by field_simp
    rw [abs_le]
    constructor <;> linarith
  choose y h_step_hyp_46802 h_step_hyp_2260 using h_sum_mem_hyp_116
  have val_fld_1424 : ∀ f w, |w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) -
      (if c.inf w = f then 3 / 4 * Real.exp (X w) else 0)| ≤ Real.exp (X w) / (8 * k) := by
    intro f w
    have hL := h_lt_hyp_2188 f w
    have hL' := hL.ne'
    have e : (if c.inf w = f then 3 / 4 * Real.exp (X w) else 0) =
        t f w * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) := by
      rw [ht]
      split_ifs
      · field_simp
      · simp
    rw [e, ← sub_mul, abs_mul, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_right (h_step_hyp_2260 f w) hL.le).trans (h_exp_hyp_184 f w)
  have val_fld_4034 : ∀ w : InfinitePlace F, 5 / 8 * Real.exp (X w) ≤ w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) ∧
      w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) ≤ 7 / 8 * Real.exp (X w) := by
    intro w
    have hnm : ∀ x : F, ‖w.embedding x‖ = w x := fun x => InfinitePlace.norm_embedding_eq w x
    have hsum : w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) =
        ‖∑ f, w.embedding ((y f : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ f) : 𝓞 F) : F)‖ := by
      rw [← hnm]
      push_cast
      simp only [map_sum, map_mul]
    have hT : ∀ g, ‖w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ =
        w ((y g : 𝓞 F) : F) * w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := fun g => by rw [norm_mul, hnm, hnm]
    have hoff : ∀ g ∈ Finset.univ.erase (c.inf w),
        ‖w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ ≤
          Real.exp (X w) / (8 * k) := by
      intro g hg
      have coeff_ne_zero_of_val_lem : c.inf w ≠ g := (Finset.ne_of_mem_erase hg).symm
      have := val_fld_1424 g w
      rw [if_neg coeff_ne_zero_of_val_lem, sub_zero, abs_of_nonneg (by positivity)] at this
      rw [hT]
      exact this
    have h_prod_mem_hyp_4 : ‖∑ g ∈ Finset.univ.erase (c.inf w),
        w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ ≤
          ((Finset.univ.erase (c.inf w)).card : ℝ) * (Real.exp (X w) / (8 * k)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hoff).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
    have h_card_le_hyp_198 : ((Finset.univ.erase (c.inf w)).card : ℝ) + 1 ≤ k := by
      have h1 := Finset.card_erase_add_one (Finset.mem_univ (c.inf w))
      rw [Finset.card_univ] at h1
      have h2 : (Finset.univ.erase (c.inf w)).card + 1 ≤ k := h1 ▸ hΦ
      exact_mod_cast h2
    have core_arithmetic_prop_lem_2620 := val_fld_1424 (c.inf w) w
    rw [if_pos rfl, ← hT, abs_le] at core_arithmetic_prop_lem_2620
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun g => w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
      (Finset.mem_univ (c.inf w)))
    have hr : (((Finset.univ.erase (c.inf w)).card : ℝ) + 1) * (Real.exp (X w) / (8 * k)) ≤
        Real.exp (X w) / 8 := by
      calc (((Finset.univ.erase (c.inf w)).card : ℝ) + 1) * (Real.exp (X w) / (8 * k))
          ≤ k * (Real.exp (X w) / (8 * k)) := mul_le_mul_of_nonneg_right h_card_le_hyp_198 (by positivity)
        _ = Real.exp (X w) / 8 := by field_simp
    rw [hsum, ← hsplit]
    have ha := norm_add_le (w.embedding ((y (c.inf w) : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ (c.inf w)) : 𝓞 F) : F))
      (∑ g ∈ Finset.univ.erase (c.inf w),
        w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
    have hb := norm_sub_le (w.embedding ((y (c.inf w) : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ (c.inf w)) : 𝓞 F) : F) +
      ∑ g ∈ Finset.univ.erase (c.inf w),
        w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
      (∑ g ∈ Finset.univ.erase (c.inf w),
        w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
    rw [add_sub_cancel_right] at hb
    constructor <;> linarith
  have h_step_hyp_24090 : ∀ (w : InfinitePlace F) (x : F), 0 ≤ w x := fun w x => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_nonneg _
  have h_step_hyp_3424 : ∀ f (w : InfinitePlace F), c.inf w = f →
      w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (X w) := by
    intro f w polynomial_rings_eq_lem_148
    have h1 := val_fld_1424 f w
    rw [if_pos polynomial_rings_eq_lem_148, abs_le] at h1
    have h2 : Real.exp (X w) / (8 * k) ≤ Real.exp (X w) / 8 := by
      rw [div_le_div_iff₀ h_lt_hyp_2100 (by norm_num)]
      nlinarith [Real.exp_pos (X w)]
    linarith [Real.exp_pos (X w)]
  have h_step_hyp_6114 : ∀ f (w : InfinitePlace F), c.inf w ≠ f →
      w ((y f : 𝓞 F) : F) ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) := by
    intro f w polynomial_rings_eq_lem_148
    have h1 := h_step_hyp_2260 f w
    rw [ht, if_neg polynomial_rings_eq_lem_148, sub_zero, abs_of_nonneg (h_step_hyp_24090 _ _)] at h1
    exact h1.trans (hsB f w)
  have h_le_hyp_6660 : (∑ f, y f * aeval c.z (c.Λ f)) ≠ 0 := by
    intro h
    have h1 := (val_fld_4034 w₀).1
    rw [h] at h1
    have h0 : w₀ (((0 : 𝓞 F)) : F) = 0 := by simp
    linarith [Real.exp_pos (X w₀)]
  have h_step_hyp_17040 : ∀ w : InfinitePlace F, X w - Real.log 2 ≤ Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ∧
      Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ≤ X w := by
    intro w
    obtain ⟨h1, h2⟩ := val_fld_4034 w
    have he := Real.exp_pos (X w)
    have hpos : 0 < w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) := by linarith
    constructor
    · rw [Real.le_log_iff_exp_le hpos, Real.exp_sub, Real.exp_log two_pos]
      linarith
    · rw [Real.log_le_iff_le_exp hpos]
      linarith
  have h_sum_hyp_362 : ∑ w : InfinitePlace F, (w.mult : ℝ) * X w =
      finrank ℚ F * ((10 * (k : ℝ) ^ 3 - c.E) * c.θ) + ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w := by
    simp only [hX, mul_add, Finset.sum_add_distrib, h_sum_hyp_240]
  have h_sum_hyp_228 : ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| :=
    h_sum_hyp_90 _ _ fun w => le_abs_self _
  have h_log_eq_hyp_6 : Real.log 2 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hdl := inf_place_log_prop_of_finrank_sum_lem _ h_le_hyp_6660
  have h_le_hyp_652 : 0 ≤ (finrank ℚ F : ℝ) * ((c.E : ℝ) * c.θ) := mul_nonneg hd.le (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_2022.le)
  have mvpoly_poly_ideal_exists_lem_42 : logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * (k : ℝ) ^ 3 * c.θ := by
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * X w := h_sum_hyp_90 _ _ fun w => (h_step_hyp_17040 w).2
    have h2 : (finrank ℚ F : ℝ) * logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤
        finrank ℚ F * (12 * (k : ℝ) ^ 3 * c.θ) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hd
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (finrank ℚ F : ℝ) * ((10 * (k : ℝ) ^ 3 - c.E) * c.θ - 2) + ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w ≤
      finrank ℚ F * logNorm (∑ f, y f * aeval c.z (c.Λ f)) := by
    rw [hdl]
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (X w - Real.log 2) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) :=
      h_sum_hyp_90 _ _ fun w => (h_step_hyp_17040 w).1
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (X w - Real.log 2) =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * X w - finrank ℚ F * Real.log 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, h_sum_hyp_240]
    have h3 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 hd.le
    linarith
  have h_abs_hyp_36 : ∀ f, ∀ ψ ∈ c.use f, logHeightFinrankDef_2 (y f * aeval c.z (c.μ f ψ)) ≤
      (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ := by
    intro f ψ hψ
    have val_fld_2864 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ := by
      have h1 := mul_le_mul_of_nonneg_right (val_fld_4140 f) h_ne_zero_hyp_2022.le
      have h2 := mul_nonneg (Nat.cast_nonneg (c.mu f ψ) : (0 : ℝ) ≤ c.mu f ψ) h_ne_zero_hyp_2022.le
      nlinarith
    have h_step_hyp_31348 : ∀ w : InfinitePlace F, w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) ≤ Real.exp (c.mu f ψ * c.θ) :=
      fun w => (inf_place_le_lem_24 w _).trans ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.mpr (c.term f ψ hψ).2))
    have hw : ∀ w : InfinitePlace F, w (((y f * aeval c.z (c.μ f ψ) : 𝓞 F)) : F) ≤
        Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) := by
      intro w
      have e : w (((y f * aeval c.z (c.μ f ψ) : 𝓞 F)) : F) =
          w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) := by
        push_cast
        rw [map_mul]
      rw [e]
      by_cases polynomial_rings_eq_lem_148 : c.inf w = f
      · have hψ' : ψ ∈ c.use (c.inf w) := by rw [polynomial_rings_eq_lem_148]; exact hψ
        have hinf := c.infinite w ψ hψ'
        rw [polynomial_rings_eq_lem_148] at hinf
        have hy := h_step_hyp_3424 f w polynomial_rings_eq_lem_148
        have eT : Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) =
            Real.exp (X w) * Real.exp (c.mu f ψ * c.θ) / Real.exp (c.V w + c.lam f * c.θ) := by
          rw [← Real.exp_add, ← Real.exp_sub, hX]
          congr 1
          ring
        rw [eT, le_div_iff₀ (Real.exp_pos _)]
        calc w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) * Real.exp (c.V w + c.lam f * c.θ)
            = w ((y f : 𝓞 F) : F) * (w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) * Real.exp (c.V w + c.lam f * c.θ)) := by
              ring
          _ ≤ w ((y f : 𝓞 F) : F) * (w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * Real.exp (c.mu f ψ * c.θ)) :=
              mul_le_mul_of_nonneg_left hinf (h_step_hyp_24090 _ _)
          _ = w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * Real.exp (c.mu f ψ * c.θ) := by ring
          _ ≤ Real.exp (X w) * Real.exp (c.mu f ψ * c.θ) := mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      · calc w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F)
            ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) * Real.exp (c.mu f ψ * c.θ) :=
              mul_le_mul (h_step_hyp_6114 f w polynomial_rings_eq_lem_148) (h_step_hyp_31348 w) (h_step_hyp_24090 _ _) (Real.exp_pos _).le
          _ = Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) := by
              rw [← Real.exp_add]
              congr 1
              ring
    unfold logHeightFinrankDef_2
    rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
    exact max_le (Real.one_le_exp val_fld_2864) (witt_subspace_le_of_inf_place_lem_12 _ _ (Real.exp_pos _).le hw)
  have h_eq_hyp_8354 : ∀ f, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((y f : 𝓞 F) : F)) ≤
      finrank ℚ F * (12 * (k : ℝ) ^ 3 * c.θ) := by
    intro f
    have h_le_hyp_2848 : 0 ≤ (k : ℝ) ^ 3 * c.θ := by positivity
    have matrix_linear_exists_lem_288 : ∀ w : InfinitePlace F, Real.posLog (w ((y f : 𝓞 F) : F)) ≤
        10 * (k : ℝ) ^ 3 * c.θ + |c.V w| + Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
      intro w
      have hL := h_lt_hyp_2188 f w
      have h_eq_hyp_5772 := Real.posLog_nonneg (x := (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹)
      have h_eq_hyp_7162 := abs_nonneg (c.V w)
      by_cases polynomial_rings_eq_lem_148 : c.inf w = f
      · have h1 : w ((y f : 𝓞 F) : F) ≤ Real.exp (X w) * (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hL]
          exact h_step_hyp_3424 f w polynomial_rings_eq_lem_148
        have h2 := Real.posLog_le_posLog (by linarith [h_step_hyp_24090 w ((y f : 𝓞 F) : F)]) h1
        have h3 := Real.posLog_mul (x := Real.exp (X w)) (y := (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹)
        have h4 : Real.posLog (Real.exp (X w)) ≤ 10 * (k : ℝ) ^ 3 * c.θ + |c.V w| := by
          rw [Real.posLog_apply, Real.log_exp, hX]
          refine max_le (by positivity) ?_
          have := le_abs_self (c.V w)
          have := mul_nonneg (Nat.cast_nonneg (c.E) : (0 : ℝ) ≤ c.E) h_ne_zero_hyp_2022.le
          linarith
        linarith
      · have h1 := Real.posLog_le_posLog (by linarith [h_step_hyp_24090 w ((y f : 𝓞 F) : F)]) (h_step_hyp_6114 f w polynomial_rings_eq_lem_148)
        have h4 : Real.posLog (Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ)) ≤ 10 * (k : ℝ) ^ 3 * c.θ := by
          rw [Real.posLog_apply, Real.log_exp]
          refine max_le (by positivity) ?_
          have := mul_nonneg (Nat.cast_nonneg (c.lam f) : (0 : ℝ) ≤ c.lam f) h_ne_zero_hyp_2022.le
          have := mul_nonneg (Nat.cast_nonneg (c.E) : (0 : ℝ) ≤ c.E) h_ne_zero_hyp_2022.le
          linarith
        linarith
    have hinv : ∀ w : InfinitePlace F, Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ ≤
        (k : ℝ) ^ 2 * c.θ - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) := by
      intro w
      have h1 := Real.posLog_sub_posLog_inv (x := w ((aeval c.z (c.Λ f) : 𝓞 F) : F))
      have h2 : Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) ≤ (k : ℝ) ^ 2 * c.θ := by
        rw [Real.posLog_apply]
        refine max_le (by positivity) ((h_step_hyp_46976 f w).trans (mul_le_mul_of_nonneg_right (val_fld_4140 f) h_ne_zero_hyp_2022.le))
      linarith
    have polynomial_rings_eq_lem_5442 := inf_place_log_prop_of_sum_lem _ (h_le_hyp_6862 f)
    have hs1 := h_sum_hyp_90 _ _ matrix_linear_exists_lem_288
    have det_eq_lem_132 := h_sum_hyp_90 _ _ hinv
    have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (10 * (k : ℝ) ^ 3 * c.θ + |c.V w| +
        Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹) =
        finrank ℚ F * (10 * (k : ℝ) ^ 3 * c.θ) + ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
      simp only [mul_add, Finset.sum_add_distrib, h_sum_hyp_240]
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((k : ℝ) ^ 2 * c.θ - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) =
        finrank ℚ F * ((k : ℝ) ^ 2 * c.θ) - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, h_sum_hyp_240]
    have h3 := mul_le_mul_of_nonneg_left h_le_hyp_5644 hd.le
    nlinarith
  refine ⟨y, h_step_hyp_46802, ?_, ?_, h_le_hyp_6660, ?_, ?_⟩
  · intro f ψ hψ
    have := h_abs_hyp_36 f ψ hψ
    push_cast
    exact this
  · intro f
    have := h_eq_hyp_8354 f
    push_cast
    exact this
  · have := mvpoly_poly_ideal_exists_lem_42
    push_cast
    exact this
  · have := polynomial_rings_le_of_mvpoly_poly_lem_152
    push_cast
    exact this

end Arithmetic2.Flat
