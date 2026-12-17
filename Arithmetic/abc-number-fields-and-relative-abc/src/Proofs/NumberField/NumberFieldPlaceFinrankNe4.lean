import Proofs.NumberField.NumberFieldPlaceMvpoly141
import Proofs.NumberField.NumberFieldPlaceFinrankLe89
import Proofs.NumberField.NumberFieldPlaceMvpolyLe82
import Proofs.NumberField.NumberFieldPlaceMvpolyEq37
import Proofs.NumberField.NumberFieldPlaceMvpolyLe78
import Proofs.NumberField.NumberFieldValuationMvpoly17
import Proofs.NumberField.NumberFieldPlaceFinrankLe92
import Proofs.NumberField.NumberFieldIdealLogEq3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_10058
open scoped nonZeroDivisors

namespace AuxNs4798

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem ideal_ne_lem_6 {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem ideal_lt_lem_9 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := ideal_ne_lem_6 (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem ideal_ne_zero_lem_11 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (ideal_ne_lem_6 hb)

theorem ideal_lem_27 (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem prod_lem_24 (hP : aux_sym_5167.AuxNs477.numberFieldPlaceFinrankDef_74) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (aux_sym_4157.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (aux_sym_4157.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (aux_sym_4157.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (aux_sym_4157.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (aux_sym_4157.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (ideal_lt_lem_9 hb)]

theorem eq_of_ideal_lem_75 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (ideal_ne_zero_lem_11 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end AuxNs4798

open AuxNs4798 in
theorem aux_lem_31550 (hB : numberFieldPlaceProdDef_3) (hP : aux_sym_5167.AuxNs477.numberFieldPlaceFinrankDef_74) (hC : numberFieldFinrankLogDef_63) :
    AuxNs4798 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExpDef F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (aux_sym_4157.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (ideal_ne_zero_lem_11 hb)) (fun w => Real.exp_pos _)
    (by rw [ideal_lem_27, prod_lem_24 hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := eq_of_ideal_lem_75 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have h_step_34092 : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have aux_sym_3318 : ∀ w : InfinitePlace F, Real.exp
      (aux_sym_4157.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (aux_sym_4157.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← aux_sym_3318 w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have aux_sym_2075 : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, h_step_34092, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ h_step_34092
    rw [aux_sym_2075] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        numberFieldLogDef_15 F + aux_sym_4157.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = numberFieldLogDef_15 F + aux_sym_4157.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, numberFieldLogDef_15]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (numberFieldLogDef_15 F + aux_sym_4157.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open scoped nonZeroDivisors

section AuxNs2209
variable {F : Type} [Field F] [NumberField F]

private theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem log_le_of_place_lem_3 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ aux_sym_2211 x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((le_of_place_lem_115 w _).trans (le_max_right _ _))

private theorem le_of_place_log_lem_2 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : aux_sym_2211 x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold aux_sym_2211
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem place_norm_eq_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem place_log_lem_11 {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [place_norm_eq_lem_2, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end AuxNs2209

theorem aux_lem_18732 (hB : numberFieldPlaceProdDef_3) (hC : numberFieldFinrankLogDef_63) (hL : AuxNs1995) :
    numberFieldDef_192 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, h_step_55639, -, -, -⟩ := hC F
  obtain ⟨h_step_37854, h_step_590, -, -, h_step_54938⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExpDef F := by linarith
  have hℓ : numberFieldLogDef_15 F = Real.log 3 + Real.log (finrankExpDef F) := by
    unfold numberFieldLogDef_15
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have h_step_11020 : 0 ≤ Real.log (finrankExpDef F) := Real.log_nonneg (by linarith)
  have h_step_17757 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h_step_6812 : 0 ≤ numberFieldLogDef_15 F := by linarith
  set A := aux_sym_4393 y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have h_step_47391 : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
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
      place_log_lem_11 hy, h_step_54938, hm, sub_self, zero_div]
  have aux_sym_8200 : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [aux_sym_8200, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExpDef F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExpDef F * Real.exp (g w) at hb
  have aux_sym_6643 : InfinitePlace F := Classical.arbitrary _
  have h_step_49006 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using h_step_49006 aux_sym_6643
  have h_step_31464 : ∀ w : InfinitePlace F, Real.log (finrankExpDef F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ numberFieldLogDef_15 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), numberFieldLogDef_15, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (h_step_49006 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExpDef F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExpDef F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExpDef F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExpDef F) ^ w.mult), ← aux_sym_8200,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExpDef F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have h_step_4607 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [h_step_4607] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws aux_sym_6643
  have aux_sym_4691 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast aux_sym_4691
  have h_step_52458 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * numberFieldLogDef_15 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : numberFieldLogDef_15 F = Real.log (3 * finrankExpDef F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, le_of_place_log_lem_2 hs0 (by linarith) h_step_52458, ?_, ?_⟩
  ·
    have h_step_45916 : β ≠ 0 := by exact_mod_cast hβ'
    have h_step_14704 : 0 ≤ numberFieldLogDef_15 F + (aux_sym_2211 y - A) / r := add_nonneg h_step_6812 (div_nonneg (by linarith) hr'.le)
    have h := le_of_place_log_lem_2 h_step_45916 h_step_14704 fun w => by
      have h1 : g w ≤ (aux_sym_2211 y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [log_le_of_place_lem_3 hy w]) hr'.le
      linarith [(h_step_31464 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have h_step_27777 : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ aux_sym_4691)
    refine le_of_place_log_lem_2 h_step_27777 (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have h_step_13026 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos h_step_13026 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul h_step_13026.ne' (h_step_49006 w).ne']
    have h_step_2535 : Real.log (w (ζ : F)) ≤ 2 * numberFieldLogDef_15 F - Real.log (finrankExpDef F) - g w := by
      linarith [h_step_52458 w, (h_step_31464 w).1]
    have h3 := mul_le_mul_of_nonneg_left h_step_2535 hr'.le
    rw [mul_sub, mul_sub, h_step_47391 w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le h_step_11020]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

private lemma aux_le_lem_5928 {q r : ℕ} (hr : 2 ≤ r) :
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
  have aux_sym_5010 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_step_45546 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma log_le_lem_602 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_5417 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (aux_le_lem_5928 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have aux_sym_10106 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem aux_lem_21981 (hC : numberFieldFinrankLogDef_63) (hL : AuxNs1995) : numberFieldMvpolyDef_11 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_step_35954 R
  obtain ⟨hD, hμ, h_step_40942, hΛ, h_step_30974⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ numberFieldLogDef_15 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_step_14704 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_step_14446 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_step_13621 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have aux_sym_1538 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have h_step_27884 : 1 + Real.log (finrank ℚ F) ≤ auxDef_10380 F := by
      unfold auxDef_10380
      linarith
    exact (h_step_30974 q).trans (mul_le_mul_of_nonneg_right h_step_27884 (by linarith))
  have hE := log_le_lem_602 hr hH hΛ h_step_40942 h_step_13621
  have ho : numberFieldFinrankLogDef_23 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + auxDef_10380 F) := rfl
  rw [← ho] at hE
  have h_step_46449 : 0 ≤ (q : ℝ) * numberFieldLogDef_15 F := mul_nonneg hq hℓ
  have h_step_32178 : 0 ≤ (r : ℝ) * numberFieldLogDef_15 F := mul_nonneg (by linarith) hℓ
  have h_step_31085 : 0 ≤ (r : ℝ) ^ 4 * numberFieldLogDef_15 F := mul_nonneg (by positivity) hℓ
  have h_step_960 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq h_step_14704
  have h_step_6475 : 0 ≤ numberFieldFinrankLogDef_23 q r F H := by linarith
  have aux_sym_8602 : 0 ≤ h := h_step_6475.trans h_step_35954
  have h_step_19629 : 0 ≤ (q : ℝ) * h := mul_nonneg hq aux_sym_8602
  have h_step_49821 : 0 ≤ (q : ℝ) * numberFieldFinrankLogDef_23 q r F H := mul_nonneg hq h_step_6475
  have h_step_29070 : 0 ≤ (K : ℝ) * h := mul_nonneg hK aux_sym_8602
  have h_step_7753 : 0 ≤ (K : ℝ) * numberFieldFinrankLogDef_23 q r F H := mul_nonneg hK h_step_6475
  obtain ⟨h_step_37854, h_step_44914, -⟩ := hL F (aux_sym_8792 j G z) (aux_sym_8792 j G z) R.aux_sym_6685 R.aux_sym_6685
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, aux_sym_10106, h_step_21241, h_step_256, hu⟩ := R.sizes
  have hφ := R.fld_2701
  have h_step_44835 : aux_sym_2211 (z (.inl 2)) ≤ r * aux_sym_2211 (z (.inl 2)) :=
    le_mul_of_one_le_left (aux_le_lem_8466 _) (by linarith)
  have h_step_46259 : aux_sym_2211 (z (.inl 0)) ≤ h + numberFieldFinrankLogDef_23 q r F H := by linarith
  have h_step_52409 : (K : ℝ) * aux_sym_2211 (z (.inl 0)) ≤ K * (h + numberFieldFinrankLogDef_23 q r F H) :=
      mul_le_mul_of_nonneg_left h_step_46259 hK
  have h_step_46708 : h - numberFieldFinrankLogDef_23 q r F H ≤ aux_sym_4393 (z (.inl 0)) := by linarith
  have h_step_21385 : (K : ℝ) * (h - numberFieldFinrankLogDef_23 q r F H) ≤ K * aux_sym_4393 (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left h_step_46708 hK
  have h_step_37872 : (r : ℝ) * aux_sym_2211 s₀ ≤ r * (2 * numberFieldLogDef_15 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have aux_sym_3389 : aux_sym_2211 (z (.inl 0)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_8407 : aux_sym_2211 (z (.inl 1)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_6691 : aux_sym_2211 (z (.inl 2)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_5404 : aux_sym_2211 (z (.inl 3)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_3940 : aux_sym_2211 (z (.inl 7)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_9087 : aux_sym_2211 (z (.inl 4)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_7089 : aux_sym_2211 (z (.inl 5)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_4226 : aux_sym_2211 (z (.inl 6)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have h_step_40029 : aux_sym_2211 (z (.inl 8)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_1136 : aux_sym_2211 (z (.inl 9)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨h_step_37854, by linarith⟩, ⟨h_step_46259, by linarith, h_step_46708⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.aux_sym_5421], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, aux_sym_1136]
  · linarith [hu i]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open aux_sym_5167.aux_sym_10058

theorem aux_lem_6109 (h_step_31046 : numberFieldPlaceProdDef_3) (hSR : numberFieldPlaceDef_8) : numberFieldMvpolyExpDef :=
  aux_lem_24658 (aux_lem_10773 aux_lem_19497)
    (aux_lem_10615 aux_lem_19497 aux_lem_3630
      (aux_decl_739 (aux_lem_31550 h_step_31046 (aux_sym_5167.AuxNs477.aux_lem_22450 aux_sym_5167.F.aux_lem_19110) aux_lem_19497)
          aux_lem_19497
        aux_sym_5167.AuxNs477.aux_lem_7622 aux_sym_5167.AuxNs477.aux_lem_23338 aux_sym_5167.AuxNs477.aux_decl_885
        aux_sym_5167.AuxNs477.aux_lem_8328 aux_sym_5167.AuxNs477.aux_lem_29137
            aux_sym_5167.AuxNs477.aux_lem_17072
        (aux_sym_5167.AuxNs477.aux_lem_9005 aux_sym_5167.AuxNs477.aux_lem_23338))
      (aux_lem_18732 h_step_31046 aux_lem_19497 aux_lem_3630)
          (aux_lem_28739 h_step_31046 aux_sym_5167.F.aux_lem_18237 aux_lem_19497 aux_lem_3630)
      (aux_lem_1810 hSR aux_lem_19497) (aux_lem_26992 h_step_31046 hSR aux_lem_19497))
    (aux_lem_21981 aux_lem_19497 aux_lem_3630)

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end
