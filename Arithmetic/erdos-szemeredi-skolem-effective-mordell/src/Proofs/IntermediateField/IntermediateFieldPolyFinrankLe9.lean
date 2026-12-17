module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank20

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs6018
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem AuxNs2464.poly_le_of_finrank_alg_hom_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + auxDef_10480 k t (ω l) ≤ D := by
  classical
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  have hω := aux_sym_2099.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => auxDef_10480 k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, auxDef_10480 k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, h_step_20107⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have h_step_10141 : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [h_step_20107]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have h_step_39252 : D < M := lt_of_lt_of_le hcon (hM l h_step_10141)
  obtain ⟨l1, h_step_43105, h_step_45106⟩ := exists_mem_eq_sup T ⟨l, h_step_10141⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have h_step_5648 : l1 ∈ S := mem_filter.2 ⟨h_step_43105, (h_step_20107.trans h_step_45106).symm⟩
  obtain ⟨aux_sym_7933, h_step_24072, h_step_41359⟩ := S.exists_max_image d ⟨l1, h_step_5648⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine aeval_of_poly_lem_8 aux_sym_9449 (hω.integral l) ?_
    rw [hdl]
    by_cases h_step_34078 : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l h_step_34078
      have aux_sym_8919 : r l = (c l).eraseLead := by
        simp only [r, h_step_34078, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [aux_sym_8919]
        omega
      · exact absurd (aux_sym_8919.trans h0) hr0
    · have hrc : r l = c l := by simp [r, h_step_34078]
      by_cases aux_sym_446 : c l = 0
      · exact absurd (hrc.trans aux_sym_446) hr0
      have h_step_54347 : l ∈ T := mem_filter.2 ⟨mem_univ l, aux_sym_446⟩
      have aux_sym_8036 : (c l).natDegree + d l ≠ M := fun he => h_step_34078 (mem_filter.2 ⟨h_step_54347, he⟩)
      have := hM l h_step_54347
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h_step_34078 : l ∈ S
    · simp only [r, h_step_34078, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, h_step_34078]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := aux_lem_9886 h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have aux_sym_1561 : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [aux_sym_1561]
    exact h1.sub h2
  have h_step_14708 : lc aux_sym_7933 ≠ 0 := leadingCoeff_ne_zero.2 (hS aux_sym_7933 h_step_24072).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc aux_sym_7933) * X ^ (d aux_sym_7933 - d l) else 0
  let e : K := algebraMap k K 1 * ω aux_sym_7933 + ∑ l ∈ univ.erase aux_sym_7933, aeval t (q l) * ω l
  have h_step_22505 : AuxNs4343 k t (Function.update ω aux_sym_7933 e) := hω.aux_lem_416 aux_sym_7933 one_ne_zero q
  have h_step_39545 : d aux_sym_7933 ≤ M := by
    have := (hS aux_sym_7933 h_step_24072).2
    omega
  have hM1 : 1 ≤ M := by omega
  have h_step_54199 : algebraMap k K (lc aux_sym_7933) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 h_step_14708
  have he : e * (algebraMap k K (lc aux_sym_7933) * t ^ (M - d aux_sym_7933)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ aux_sym_7933)]
    simp only [h_step_24072, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases h_step_34078 : l ∈ S
      · have hle : d l ≤ d aux_sym_7933 := h_step_41359 l h_step_34078
        simp only [q, h_step_34078, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d aux_sym_7933 - d l) + (M - d aux_sym_7933) by omega, pow_add]
        field_simp
      · simp [q, h_step_34078]
  have h_step_2030 : e * t * t⁻¹ ^ d aux_sym_7933 = algebraMap k K (lc aux_sym_7933)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d aux_sym_7933 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d aux_sym_7933 = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow]
    have aux_sym_5406 : t * t⁻¹ ^ d aux_sym_7933 = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d aux_sym_7933 = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d aux_sym_7933 := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d aux_sym_7933 * t⁻¹ ^ d aux_sym_7933) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, aux_sym_5406]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d aux_sym_7933) := by
    rw [h_step_2030]
    exact (aux_lem_24287 (Subalgebra.algebraMap_mem _ _)).mul hg
  have h_step_39651 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using h_step_22505.integral aux_sym_7933
  have he0 : e ≠ 0 := by
    simpa using (h_step_22505.lin_indep_lem hcard).ne_zero aux_sym_7933
  rcases Nat.eq_zero_or_pos (d aux_sym_7933) with h0 | hpos
  · apply he0
    refine eq_zero_of_alg_hom_lem_16 hK ht h_step_39651 ?_
    simpa [h0] using hint
  · have hle : auxDef_10480 k t e ≤ d aux_sym_7933 - 1 := by
      apply aux_le_lem_6419
      obtain ⟨j, hj⟩ : ∃ j, d aux_sym_7933 = j + 1 := ⟨d aux_sym_7933 - 1, by omega⟩
      have h_step_54970 : e * t * t⁻¹ ^ d aux_sym_7933 = e * t⁻¹ ^ (d aux_sym_7933 - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← h_step_54970]
      exact hint
    have hsum := aux_sym_2099.2 _ h_step_22505
    simp only [hdl] at hsum
    have h_step_28212 : ∑ l, auxDef_10480 k t (Function.update ω aux_sym_7933 e l) + d aux_sym_7933 =
        ∑ l, d l + auxDef_10480 k t e := by
      rw [← add_sum_erase _ _ (mem_univ aux_sym_7933), ← add_sum_erase _ _ (mem_univ aux_sym_7933)]
      have h_step_12352 : ∑ x ∈ univ.erase aux_sym_7933, auxDef_10480 k t (Function.update ω aux_sym_7933 e x) =
          ∑ x ∈ univ.erase aux_sym_7933, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [h_step_12352, Function.update_self]
      omega
    omega

end AuxNs3019.AuxNs6255.AuxNs6018
