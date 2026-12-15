import Proofs.WittSubspace.Data2Log42Part2
import Proofs.WittSubspace.Data2LogLeInfPart2
import Proofs.WittSubspace.Data2InfPlaceLogPart2
import Proofs.WittSubspace.WittSubspaceNs82PolynomialRingsEq
import Proofs.CombinatoricsGraph.WittSubspaceNs82InfPlaceLePart2
import Proofs.PolynomialRings.WittSubspaceNs82MatrixLinear898
import Proofs.WittSubspace.FAuxFinPlaceIdealPart2
import Proofs.PolynomialRings.FPolynomialRingsNePart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.AllDegreesForm
open scoped nonZeroDivisors

namespace WittSubspaceNs840

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem ideal_norm_ideal_ne_zero_lem_4 {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem ideal_norm_ideal_lt_lem_2 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := ideal_norm_ideal_ne_zero_lem_4 (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem ideal_ne_zero_lem_22 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (ideal_norm_ideal_ne_zero_lem_4 hb)

theorem ideal_norm_ideal_eq_lem_26 (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem inf_place_ideal_norm_eq_of_prod_lem (hP : Arithmetic2.WittSubspaceNs82.InfPlaceIdealNormIdealStruct14) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (ideal_norm_ideal_lt_lem_2 hb)]

theorem witt_subspace_eq_of_ideal_lem_26 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (ideal_ne_zero_lem_22 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end WittSubspaceNs840

open WittSubspaceNs840 in
theorem witt_subspace_prop_lem_960 (hB : InfPlaceIdealNormIdealStruct18) (hP : Arithmetic2.WittSubspaceNs82.InfPlaceIdealNormIdealStruct14) (hC : FinrankLogStruct8) :
    WittSubspaceNs840 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExpDef_4 F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (ideal_ne_zero_lem_22 hb)) (fun w => Real.exp_pos _)
    (by rw [ideal_norm_ideal_eq_lem_26, inf_place_ideal_norm_eq_of_prod_lem hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := witt_subspace_eq_of_ideal_lem_26 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have h_ne_zero_hyp_1218 : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ w : InfinitePlace F, Real.exp
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← nat_deg_eq_of_mvpoly_poly_lem_12 w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have log_height_le_lem_26 : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, h_ne_zero_hyp_1218, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ h_ne_zero_hyp_1218
    rw [log_height_le_lem_26] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logDef_42 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logDef_42 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logDef_42]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logDef_42 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open scoped nonZeroDivisors

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]

private theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem log_le_of_inf_place_lem_2 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ logHeightFinrankDef_2 x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((inf_place_le_lem_24 w _).trans (le_max_right _ _))

private theorem witt_subspace_le_of_inf_place_log_lem_6 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : logHeightFinrankDef_2 x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold logHeightFinrankDef_2
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem inf_place_prop_of_abs_prod_lem (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem inf_place_log_eq_of_sum_lem_4 {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [inf_place_prop_of_abs_prod_lem, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end WittSubspaceNs360

theorem witt_subspace_eq_lem_1996 (hB : InfPlaceIdealNormIdealStruct18) (hC : FinrankLogStruct8) (hL : CoreArithmeticNs1100) :
    WittSubspaceStruct282 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, h_le_hyp_15306, -, -, -⟩ := hC F
  obtain ⟨h_ne_zero_hyp_1368, h_eq_hyp_76, -, -, h_le_hyp_15126⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExpDef_4 F := by linarith
  have hℓ : logDef_42 F = Real.log 3 + Real.log (finrankExpDef_4 F) := by
    unfold logDef_42
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have h_eq_hyp_1946 : 0 ≤ Real.log (finrankExpDef_4 F) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_354 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h_step_hyp_7750 : 0 ≤ logDef_42 F := by linarith
  set A := logNorm y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have h_step_hyp_53530 : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      inf_place_log_eq_of_sum_lem_4 hy, h_le_hyp_15126, hm, sub_self, zero_div]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [mvpoly_poly_tot_deg_le_lem_206, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExpDef_4 F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExpDef_4 F * Real.exp (g w) at hb
  have polynomial_rings_lt_lem_158 : InfinitePlace F := Classical.arbitrary _
  have h_step_hyp_55350 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using h_step_hyp_55350 polynomial_rings_lt_lem_158
  have h_mem_hyp_2432 : ∀ w : InfinitePlace F, Real.log (finrankExpDef_4 F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logDef_42 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logDef_42, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (h_step_hyp_55350 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExpDef_4 F) ^ w.mult), ← mvpoly_poly_tot_deg_le_lem_206,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExpDef_4 F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have h_step_hyp_5252 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [h_step_hyp_5252] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws polynomial_rings_lt_lem_158
  have prop_fld_972 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prop_fld_972
  have h_step_hyp_59286 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logDef_42 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logDef_42 F = Real.log (3 * finrankExpDef_4 F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, witt_subspace_le_of_inf_place_log_lem_6 hs0 (by linarith) h_step_hyp_59286, ?_, ?_⟩
  ·
    have h_ne_zero_hyp_1696 : β ≠ 0 := by exact_mod_cast hβ'
    have h_le_hyp_4022 : 0 ≤ logDef_42 F + (logHeightFinrankDef_2 y - A) / r := add_nonneg h_step_hyp_7750 (div_nonneg (by linarith) hr'.le)
    have h := witt_subspace_le_of_inf_place_log_lem_6 h_ne_zero_hyp_1696 h_le_hyp_4022 fun w => by
      have h1 : g w ≤ (logHeightFinrankDef_2 y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [log_le_of_inf_place_lem_2 hy w]) hr'.le
      linarith [(h_mem_hyp_2432 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have h_ne_zero_hyp_1002 : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ prop_fld_972)
    refine witt_subspace_le_of_inf_place_log_lem_6 h_ne_zero_hyp_1002 (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have h_lt_hyp_498 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos h_lt_hyp_498 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul h_lt_hyp_498.ne' (h_step_hyp_55350 w).ne']
    have h_log_hyp_28 : Real.log (w (ζ : F)) ≤ 2 * logDef_42 F - Real.log (finrankExpDef_4 F) - g w := by
      linarith [h_step_hyp_59286 w, (h_mem_hyp_2432 w).1]
    have h3 := mul_le_mul_of_nonneg_left h_log_hyp_28 hr'.le
    rw [mul_sub, mul_sub, h_step_hyp_53530 w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le h_eq_hyp_1946]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

private lemma core_arithmetic_le_lem_3882 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have norm_le_lem_540 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_step_hyp_51420 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma log_le_lem_1114 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diff_on_diff_exists_lem_8 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3882 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have core_arithmetic_eq_lem_23628 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem core_arithmetic_eq_lem_16938 (hC : FinrankLogStruct8) (hL : CoreArithmeticNs1100) : MvpolyPolyStruct228 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_le_hyp_10100 R
  obtain ⟨hD, hμ, h_le_hyp_11404, hΛ, h_eq_hyp_5380⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logDef_42 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_finrank_le_hyp_46 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_log_hyp_128 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) := by
    have core_arithmetic_eq_lem_3242 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have h_le_hyp_7794 : 1 + Real.log (finrank ℚ F) ≤ mvpolyPolyFinrankDef F := by
      unfold mvpolyPolyFinrankDef
      linarith
    exact (h_eq_hyp_5380 q).trans (mul_le_mul_of_nonneg_right h_le_hyp_7794 (by linarith))
  have hE := log_le_lem_1114 hr hH hΛ h_le_hyp_11404 h_log_hyp_128
  have ho : finrankLogDef_2 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + mvpolyPolyFinrankDef F) := rfl
  rw [← ho] at hE
  have h_le_hyp_12908 : 0 ≤ (q : ℝ) * logDef_42 F := mul_nonneg hq hℓ
  have h_le_hyp_9002 : 0 ≤ (r : ℝ) * logDef_42 F := mul_nonneg (by linarith) hℓ
  have h_le_hyp_8686 : 0 ≤ (r : ℝ) ^ 4 * logDef_42 F := mul_nonneg (by positivity) hℓ
  have h_ne_zero_hyp_30 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq h_le_hyp_4022
  have h_le_hyp_1724 : 0 ≤ finrankLogDef_2 q r F H := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := h_le_hyp_1724.trans h_le_hyp_10100
  have h_le_hyp_5456 : 0 ≤ (q : ℝ) * h := mul_nonneg hq infPlaceFinPlaceDiscrDef
  have h_step_hyp_56282 : 0 ≤ (q : ℝ) * finrankLogDef_2 q r F H := mul_nonneg hq h_le_hyp_1724
  have h_le_hyp_8098 : 0 ≤ (K : ℝ) * h := mul_nonneg hK infPlaceFinPlaceDiscrDef
  have h_step_hyp_8816 : 0 ≤ (K : ℝ) * finrankLogDef_2 q r F H := mul_nonneg hK h_le_hyp_1724
  obtain ⟨h_ne_zero_hyp_1368, h_le_hyp_12510, -⟩ := hL F (mvpolyPolyDef_1154 j G z) (mvpolyPolyDef_1154 j G z) R.schemes_curves_iff_lem_148 R.schemes_curves_iff_lem_148
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, core_arithmetic_eq_lem_23628, h_dvd_hyp_98, h_eq_hyp_32, hu⟩ := R.sizes
  have hφ := R.val_fld_6106
  have h_step_hyp_50636 : logHeightFinrankDef_2 (z (.inl 2)) ≤ r * logHeightFinrankDef_2 (z (.inl 2)) :=
    le_mul_of_one_le_left (log_height_ne_zero_lem_4 _) (by linarith)
  have h_lt_hyp_1910 : logHeightFinrankDef_2 (z (.inl 0)) ≤ h + finrankLogDef_2 q r F H := by linarith
  have h_le_hyp_14488 : (K : ℝ) * logHeightFinrankDef_2 (z (.inl 0)) ≤ K * (h + finrankLogDef_2 q r F H) :=
      mul_le_mul_of_nonneg_left h_lt_hyp_1910 hK
  have h_step_hyp_52752 : h - finrankLogDef_2 q r F H ≤ logNorm (z (.inl 0)) := by linarith
  have h_ideal_norm_ideal_ne_zero_hyp_6 : (K : ℝ) * (h - finrankLogDef_2 q r F H) ≤ K * logNorm (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left h_step_hyp_52752 hK
  have h_le_hyp_10620 : (r : ℝ) * logHeightFinrankDef_2 s₀ ≤ r * (2 * logDef_42 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have matrix_linear_eq_lem_4104 : logHeightFinrankDef_2 (z (.inl 0)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have mvpoly_poly_eq_lem_1986 : logHeightFinrankDef_2 (z (.inl 1)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_eq_lem_4406 : logHeightFinrankDef_2 (z (.inl 2)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_eq_lem_3516 : logHeightFinrankDef_2 (z (.inl 3)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have val_fld_2352 : logHeightFinrankDef_2 (z (.inl 7)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_exists_lem_690 : logHeightFinrankDef_2 (z (.inl 4)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have core_arithmetic_le_lem_4402 : logHeightFinrankDef_2 (z (.inl 5)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have val_fld_2500 : logHeightFinrankDef_2 (z (.inl 6)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have h_eq_hyp_6982 : logHeightFinrankDef_2 (z (.inl 8)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have coreArithmeticDef_306 : logHeightFinrankDef_2 (z (.inl 9)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨h_ne_zero_hyp_1368, by linarith⟩, ⟨h_lt_hyp_1910, by linarith, h_step_hyp_52752⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.wittSubspaceDef_534], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306]
  · linarith [hu i]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_4708 (h_step_hyp_35208 : InfPlaceIdealNormIdealStruct18) (hSR : InfPlaceStruct2) : MvpolyPolyExpStruct :=
  core_arithmetic_eq_lem_18988 (core_arithmetic_eq_lem_8328 core_arithmetic_eq_lem_15086)
    (witt_subspace_prop_lem_306 core_arithmetic_eq_lem_15086 finrank_lt_lem_14
      (witt_subspace_prop_lem_522 (witt_subspace_prop_lem_960 h_step_hyp_35208 (Arithmetic2.WittSubspaceNs82.witt_subspace_ne_zero_lem_198 Arithmetic2.F.finrank_lt_lem_66) core_arithmetic_eq_lem_15086)
          core_arithmetic_eq_lem_15086
        Arithmetic2.WittSubspaceNs82.combinatorics_graph_eq_lem_1314 Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_5218 Arithmetic2.WittSubspaceNs82.polynomial_rings_le_lem_1496
        Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_1788 Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_6512
            Arithmetic2.WittSubspaceNs82.abelian_heights_eq_lem_1672
        (Arithmetic2.WittSubspaceNs82.abelian_heights_eq_lem_892 Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_5218))
      (witt_subspace_eq_lem_1996 h_step_hyp_35208 core_arithmetic_eq_lem_15086 finrank_lt_lem_14)
          (finrank_lt_lem_102 h_step_hyp_35208 Arithmetic2.F.core_arithmetic_eq_lem_14082 core_arithmetic_eq_lem_15086 finrank_lt_lem_14)
      (witt_subspace_eq_lem_158 hSR core_arithmetic_eq_lem_15086) (witt_subspace_le_lem_1078 h_step_hyp_35208 hSR core_arithmetic_eq_lem_15086))
    (core_arithmetic_eq_lem_16938 core_arithmetic_eq_lem_15086 finrank_lt_lem_14)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end
