module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmod6

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Real UpperHalfPlane Corollaries
open scoped Classical

namespace CoreArithmeticNs858

noncomputable def term (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

lemma norm_eq_lem_238 (p : ℕ) [Fact p.Prime] (τ : ℍ) : Summable fun m : ℤ => ‖term p τ m‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ m : ℤ, term p τ m =
      jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    intro m
    simp only [term, jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hs : Summable fun m : ℤ => jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    rw [summable_jacobiTheta₂_term_iff, Complex.im_ofReal_mul, coe_im]
    exact mul_pos (by positivity) τ.im_pos
  simp_rw [key]
  exact summable_norm_iff.mpr hs

noncomputable def abs_exists_lem_108 (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = c ∧ (m : ZMod p) = x then term p τ m else 0

lemma core_arithmetic_prop_of_sum_zmod_lem_2 (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    primeSumZmodDef_4 c τ x = ∑' m : ℤ, abs_exists_lem_108 p c τ x m := rfl

lemma norm_eq_of_prime_zmod_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    Summable fun m : ℤ => ‖abs_exists_lem_108 p c τ x m‖ :=
  (norm_eq_lem_238 p τ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by unfold abs_exists_lem_108; split_ifs <;> simp)

noncomputable def mvpolyPolyDef_94 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p)
    (z : ℤ × ℤ) : ℂ :=
  if (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a then
    term p τ z.1 * starRingEnd ℂ (term p τ z.2) * primeZmodZmodDef_2 (-((z.1 : ZMod p) + (z.2 : ZMod p)) * b)
  else 0

lemma matrix_norm_eq_of_zmod_lem (p : ℕ) [Fact p.Prime] (t : ZMod p) : ‖primeZmodZmodDef_2 t‖ = 1 := by
  simp [primeZmodZmodDef_2, ZMod.stdAddChar_apply]

lemma core_arithmetic_prop_of_prime_sum_lem_2 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    primeSumZmodDef_4 c τ (x + a) * starRingEnd ℂ (primeSumZmodDef_4 c τ x) * primeZmodZmodDef_2 (-(2 * x + a) * b) =
      ∑' z : ℤ × ℤ, abs_exists_lem_108 p c τ (x + a) z.1 * starRingEnd ℂ (abs_exists_lem_108 p c τ x z.2) *
        primeZmodZmodDef_2 (-(2 * x + a) * b) := by
  have h1 := norm_eq_of_prime_zmod_lem p c τ (x + a)
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (abs_exists_lem_108 p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using norm_eq_of_prime_zmod_lem p c τ x
  rw [core_arithmetic_prop_of_sum_zmod_lem_2, core_arithmetic_prop_of_sum_zmod_lem_2, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm h1 h2,
    tsum_mul_right]

lemma core_arithmetic_eq_of_prime_zmod_lem_8 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    Summable fun z : ℤ × ℤ => abs_exists_lem_108 p c τ (x + a) z.1 * starRingEnd ℂ (abs_exists_lem_108 p c τ x z.2) *
      primeZmodZmodDef_2 (-(2 * x + a) * b) := by
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (abs_exists_lem_108 p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using norm_eq_of_prime_zmod_lem p c τ x
  exact (summable_mul_of_summable_norm (norm_eq_of_prime_zmod_lem p c τ (x + a)) h2).mul_right _

lemma zmod_eq_of_prime_sum_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (z : ℤ × ℤ) :
    ∑ x : ZMod p, abs_exists_lem_108 p c τ (x + a) z.1 * starRingEnd ℂ (abs_exists_lem_108 p c τ x z.2) *
      primeZmodZmodDef_2 (-(2 * x + a) * b) = mvpolyPolyDef_94 p c τ a b z := by
  rw [Finset.sum_eq_single (z.2 : ZMod p)]
  · have e : (z.1 : ZMod p) = (z.2 : ZMod p) + a ↔ (z.1 : ZMod p) - (z.2 : ZMod p) = a := sub_eq_iff_eq_add'.symm
    by_cases h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
    · obtain ⟨h1, h2, h3⟩ := h
      have hw : -(2 * (z.2 : ZMod p) + a) * b = -((z.1 : ZMod p) + (z.2 : ZMod p)) * b := by
        rw [← h3]; ring
      rw [hw]
      simp [abs_exists_lem_108, mvpolyPolyDef_94, h1, h2, h3, e]
    · simp only [mvpolyPolyDef_94, h, ↓reduceIte]
      simp only [abs_exists_lem_108, and_true, e]
      by_cases h1 : (z.1 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
      · have h2 : (z.2 : ZMod 48) ≠ c := fun h2 => h ⟨h1.1, h2, h1.2⟩
        simp [h2]
      · simp [h1]
  · intro x _ hx
    simp [abs_exists_lem_108, Ne.symm hx]
  · simp

noncomputable def polynomial_rings_eq_lem_1972 (c : ZMod 48) (k : ℤ × ℤ) : ℤ × ℤ :=
  ((c.val : ℤ) + 48 * k.2 + 48 * k.1, (c.val : ℤ) + 48 * k.2)

lemma inj_zmod_exists_lem_2 (c : ZMod 48) : Function.Injective (polynomial_rings_eq_lem_1972 c) := by
  intro k l h
  simp only [polynomial_rings_eq_lem_1972, Prod.ext_iff] at h
  ext <;> omega

lemma core_arithmetic_eq_of_zmod_lem_58 {m : ℤ} {c : ZMod 48} (h : (m : ZMod 48) = c) :
    ∃ s : ℤ, m = c.val + 48 * s := by
  have h0 : ((m - c.val : ℤ) : ZMod 48) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  exact ⟨s, by push_cast at hs; linarith⟩

lemma supp_subset_of_prime_zmod_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Function.support (mvpolyPolyDef_94 p c τ a b) ⊆ Set.range (polynomial_rings_eq_lem_1972 c) := by
  intro z hz
  have h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a := by
    by_contra h
    exact hz (by simp only [mvpolyPolyDef_94, h, ↓reduceIte])
  obtain ⟨s, hs⟩ := core_arithmetic_eq_of_zmod_lem_58 h.1
  obtain ⟨t, ht⟩ := core_arithmetic_eq_of_zmod_lem_58 h.2.1
  exact ⟨(s - t, t), Prod.ext (by simp only [polynomial_rings_eq_lem_1972]; linarith) (by simp only [polynomial_rings_eq_lem_1972]; linarith)⟩

lemma polynomial_rings_eq_of_mvpoly_poly_lem_992 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Summable (mvpolyPolyDef_94 p c τ a b) := by
  refine Summable.of_norm_bounded
    (Summable.mul_norm (norm_eq_lem_238 p τ) (norm_eq_lem_238 p τ)) fun z => ?_
  unfold mvpolyPolyDef_94
  split_ifs
  · simp [matrix_norm_eq_of_zmod_lem]
  · simp only [norm_zero]
    positivity

lemma zmod_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (u : ℤ) (b : ZMod p) :
    primeZmodZmodDef_2 (-(u : ZMod p) * b) =
      Complex.exp (((-u : ℤ) : ℂ) * (2 * π * Complex.I * ((48 : ZMod p)⁻¹ * b).val / p)) := by
  have e : (48 : ZMod p)⁻¹ * (-(u : ZMod p) * b) = (-u) • ((48 : ZMod p)⁻¹ * b) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [primeZmodZmodDef_2, e, AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    Complex.exp_int_mul]

lemma zmod_eq_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (d j : ℤ) :
    mvpolyPolyDef_94 p c τ a b (polynomial_rings_eq_lem_1972 c (d, j)) =
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0 := by
  have h_le_hyp_4810 : (48 : ZMod 48) = 0 := rfl
  have h1 : (((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_le_hyp_4810, ZMod.natCast_zmod_val]; ring
  have h2 : (((c.val : ℤ) + 48 * j : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_le_hyp_4810, ZMod.natCast_zmod_val]; ring
  have h3 : ((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) - (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = ((48 * d : ℤ) : ZMod p) := by push_cast; ring
  have hu : -((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) + (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = -(((2 * c.val + 48 * d + 96 * j : ℤ)) : ZMod p) := by push_cast; ring
  simp only [mvpolyPolyDef_94, polynomial_rings_eq_lem_1972, h1, h2, h3, true_and]
  split_ifs
  · rw [hu, zmod_eq_of_prime_lem_28, term, term, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hτ : (τ : ℂ) = τ.re + τ.im * Complex.I := by
      rw [← coe_re, ← coe_im, Complex.re_add_im]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat, map_add, hτ]
    push_cast
    linear_combination (2 * π * τ.im * ((((c.val : ℂ) + 48 * j + 48 * d) ^ 2 +
      ((c.val : ℂ) + 48 * j) ^ 2)) / (48 * p)) * Complex.I_sq
  · rfl

end CoreArithmeticNs858

open CoreArithmeticNs858 in
theorem zmod_eq_lem_174 : CoreArithmeticNs858 := by
  intro p _ c τ a b _
  have hs : ∀ x : ZMod p, Summable fun z : ℤ × ℤ => abs_exists_lem_108 p c τ (x + a) z.1 *
      starRingEnd ℂ (abs_exists_lem_108 p c τ x z.2) * primeZmodZmodDef_2 (-(2 * x + a) * b) :=
    core_arithmetic_eq_of_prime_zmod_lem_8 p c τ a b
  rw [sumPrimeZmodDef, Finset.sum_congr rfl fun x _ => core_arithmetic_prop_of_prime_sum_lem_2 p c τ a b x,
    ← Summable.tsum_finsetSum fun x _ => hs x, tsum_congr (zmod_eq_of_prime_sum_lem p c τ a b),
    ← (inj_zmod_exists_lem_2 c).tsum_eq (supp_subset_of_prime_zmod_lem p c τ a b),
    Summable.tsum_prod (f := fun k => mvpolyPolyDef_94 p c τ a b (polynomial_rings_eq_lem_1972 c k)) ((polynomial_rings_eq_of_mvpoly_poly_lem_992 p c τ a b).comp_injective (inj_zmod_exists_lem_2 c))]
  exact tsum_congr fun d => tsum_congr fun j => zmod_eq_of_prime_lem_18 p c τ a b d j

end Arithmetic2.Variants.MatrixLinearNs12
