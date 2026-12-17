module
public import Proofs.Norm.ZmodPrimeComplex3

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real UpperHalfPlane AuxNs3019
open scoped Classical

namespace AuxNs1595

noncomputable def term (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

lemma norm_lem_13 (p : ℕ) [Fact p.Prime] (τ : ℍ) : Summable fun m : ℤ => ‖term p τ m‖ := by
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

noncomputable def aux_sym_2433 (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = c ∧ (m : ZMod p) = x then term p τ m else 0

lemma sum_eq_of_zmod_lem_15 (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    zmodComplexExpDef c τ x = ∑' m : ℤ, aux_sym_2433 p c τ x m := rfl

lemma norm_of_zmod_prime_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    Summable fun m : ℤ => ‖aux_sym_2433 p c τ x m‖ :=
  (norm_lem_13 p τ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by unfold aux_sym_2433; split_ifs <;> simp)

noncomputable def auxDef_713 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p)
    (z : ℤ × ℤ) : ℂ :=
  if (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a then
    term p τ z.1 * starRingEnd ℂ (term p τ z.2) * zmodComplexDef_9 (-((z.1 : ZMod p) + (z.2 : ZMod p)) * b)
  else 0

lemma norm_eq_of_zmod_lem (p : ℕ) [Fact p.Prime] (t : ZMod p) : ‖zmodComplexDef_9 t‖ = 1 := by
  simp [zmodComplexDef_9, ZMod.stdAddChar_apply]

lemma complex_sum_of_zmod_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    zmodComplexExpDef c τ (x + a) * starRingEnd ℂ (zmodComplexExpDef c τ x) * zmodComplexDef_9 (-(2 * x + a) * b) =
      ∑' z : ℤ × ℤ, aux_sym_2433 p c τ (x + a) z.1 * starRingEnd ℂ (aux_sym_2433 p c τ x z.2) *
        zmodComplexDef_9 (-(2 * x + a) * b) := by
  have h1 := norm_of_zmod_prime_lem p c τ (x + a)
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (aux_sym_2433 p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using norm_of_zmod_prime_lem p c τ x
  rw [sum_eq_of_zmod_lem_15, sum_eq_of_zmod_lem_15, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm h1 h2,
    tsum_mul_right]

lemma complex_of_zmod_prime_lem_3 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    Summable fun z : ℤ × ℤ => aux_sym_2433 p c τ (x + a) z.1 * starRingEnd ℂ (aux_sym_2433 p c τ x z.2) *
      zmodComplexDef_9 (-(2 * x + a) * b) := by
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (aux_sym_2433 p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using norm_of_zmod_prime_lem p c τ x
  exact (summable_mul_of_summable_norm (norm_of_zmod_prime_lem p c τ (x + a)) h2).mul_right _

lemma zmod_complex_eq_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (z : ℤ × ℤ) :
    ∑ x : ZMod p, aux_sym_2433 p c τ (x + a) z.1 * starRingEnd ℂ (aux_sym_2433 p c τ x z.2) *
      zmodComplexDef_9 (-(2 * x + a) * b) = auxDef_713 p c τ a b z := by
  rw [Finset.sum_eq_single (z.2 : ZMod p)]
  · have e : (z.1 : ZMod p) = (z.2 : ZMod p) + a ↔ (z.1 : ZMod p) - (z.2 : ZMod p) = a := sub_eq_iff_eq_add'.symm
    by_cases h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
    · obtain ⟨h1, h2, h3⟩ := h
      have hw : -(2 * (z.2 : ZMod p) + a) * b = -((z.1 : ZMod p) + (z.2 : ZMod p)) * b := by
        rw [← h3]; ring
      rw [hw]
      simp [aux_sym_2433, auxDef_713, h1, h2, h3, e]
    · simp only [auxDef_713, h, ↓reduceIte]
      simp only [aux_sym_2433, and_true, e]
      by_cases h1 : (z.1 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
      · have h2 : (z.2 : ZMod 48) ≠ c := fun h2 => h ⟨h1.1, h2, h1.2⟩
        simp [h2]
      · simp [h1]
  · intro x _ hx
    simp [aux_sym_2433, Ne.symm hx]
  · simp

noncomputable def aux_decl_605 (c : ZMod 48) (k : ℤ × ℤ) : ℤ × ℤ :=
  ((c.val : ℤ) + 48 * k.2 + 48 * k.1, (c.val : ℤ) + 48 * k.2)

lemma injective_of_zmod_lem_6 (c : ZMod 48) : Function.Injective (aux_decl_605 c) := by
  intro k l h
  simp only [aux_decl_605, Prod.ext_iff] at h
  ext <;> omega

lemma eq_of_zmod_lem_87 {m : ℤ} {c : ZMod 48} (h : (m : ZMod 48) = c) :
    ∃ s : ℤ, m = c.val + 48 * s := by
  have h0 : ((m - c.val : ℤ) : ZMod 48) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  exact ⟨s, by push_cast at hs; linarith⟩

lemma subset_of_zmod_prime_lem (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Function.support (auxDef_713 p c τ a b) ⊆ Set.range (aux_decl_605 c) := by
  intro z hz
  have h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a := by
    by_contra h
    exact hz (by simp only [auxDef_713, h, ↓reduceIte])
  obtain ⟨s, hs⟩ := eq_of_zmod_lem_87 h.1
  obtain ⟨t, ht⟩ := eq_of_zmod_lem_87 h.2.1
  exact ⟨(s - t, t), Prod.ext (by simp only [aux_decl_605]; linarith) (by simp only [aux_decl_605]; linarith)⟩

lemma aux_lem_24420 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Summable (auxDef_713 p c τ a b) := by
  refine Summable.of_norm_bounded
    (Summable.mul_norm (norm_lem_13 p τ) (norm_lem_13 p τ)) fun z => ?_
  unfold auxDef_713
  split_ifs
  · simp [norm_eq_of_zmod_lem]
  · simp only [norm_zero]
    positivity

lemma zmod_complex_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (u : ℤ) (b : ZMod p) :
    zmodComplexDef_9 (-(u : ZMod p) * b) =
      Complex.exp (((-u : ℤ) : ℂ) * (2 * π * Complex.I * ((48 : ZMod p)⁻¹ * b).val / p)) := by
  have e : (48 : ZMod p)⁻¹ * (-(u : ZMod p) * b) = (-u) • ((48 : ZMod p)⁻¹ * b) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [zmodComplexDef_9, e, AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    Complex.exp_int_mul]

lemma zmod_complex_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (d j : ℤ) :
    auxDef_713 p c τ a b (aux_decl_605 c (d, j)) =
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0 := by
  have h_step_17377 : (48 : ZMod 48) = 0 := rfl
  have h1 : (((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_step_17377, ZMod.natCast_zmod_val]; ring
  have h2 : (((c.val : ℤ) + 48 * j : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_step_17377, ZMod.natCast_zmod_val]; ring
  have h3 : ((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) - (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = ((48 * d : ℤ) : ZMod p) := by push_cast; ring
  have hu : -((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) + (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = -(((2 * c.val + 48 * d + 96 * j : ℤ)) : ZMod p) := by push_cast; ring
  simp only [auxDef_713, aux_decl_605, h1, h2, h3, true_and]
  split_ifs
  · rw [hu, zmod_complex_of_prime_lem_2, term, term, ← Complex.exp_conj, ← Complex.exp_add,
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

end AuxNs1595

open AuxNs1595 in
theorem aux_lem_4914 : AuxNs1595 := by
  intro p _ c τ a b _
  have hs : ∀ x : ZMod p, Summable fun z : ℤ × ℤ => aux_sym_2433 p c τ (x + a) z.1 *
      starRingEnd ℂ (aux_sym_2433 p c τ x z.2) * zmodComplexDef_9 (-(2 * x + a) * b) :=
    complex_of_zmod_prime_lem_3 p c τ a b
  rw [zmodPrimeComplexDef_3, Finset.sum_congr rfl fun x _ => complex_sum_of_zmod_lem p c τ a b x,
    ← Summable.tsum_finsetSum fun x _ => hs x, tsum_congr (zmod_complex_eq_of_prime_lem_3 p c τ a b),
    ← (injective_of_zmod_lem_6 c).tsum_eq (subset_of_zmod_prime_lem p c τ a b),
    Summable.tsum_prod (f := fun k => auxDef_713 p c τ a b (aux_decl_605 c k)) ((aux_lem_24420 p c τ a b).comp_injective (injective_of_zmod_lem_6 c))]
  exact tsum_congr fun d => tsum_congr fun j => zmod_complex_eq_of_prime_lem_2 p c τ a b d j

end aux_sym_5167.AuxNs105.aux_sym_66
