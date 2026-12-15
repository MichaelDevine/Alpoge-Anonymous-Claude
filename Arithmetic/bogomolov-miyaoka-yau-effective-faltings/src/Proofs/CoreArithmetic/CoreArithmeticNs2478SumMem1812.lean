import Proofs.CoreArithmetic.ArtinGaloisNs1674ArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2478
open CoreArithmeticNs3662 ArtinGaloisNs1674
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem sum_mem_lem_1812 {P : Place k K} {a b : ℤ} {f : K} (h : P.suppSumProdDef a f) (hb : b ≤ a) : P.suppSumProdDef b f :=
  h.imp id (le_trans hb)

theorem matrix_linear_eq_lem_11100 {P : Place k K} {a : ℤ} {f g : K} (h1 : P.suppSumProdDef a f) (h2 : P.suppSumProdDef a g) :
    P.suppSumProdDef a (f + g) := L.artinGaloisDef_482 k K P a f g h1 h2

theorem matrix_linear_le_lem_176 {P : Place k K} {a b : ℤ} {f g : K} (h1 : P.suppSumProdDef a f) (h2 : P.suppSumProdDef b g) :
    P.suppSumProdDef (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.val_eq_lem_308 k K P f g hf hg]; omega

theorem artin_galois_eq_lem_1500 (P : Place k K) (c : k) : P.suppSumProdDef 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.val_fld_270 k K P c hc]

theorem matrix_linear_eq_lem_5412 (P : Place k K) (m : ℕ) : P.suppSumProdDef 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact artin_galois_eq_lem_1500 L P _

theorem matrix_linear_eq_lem_9004 {P : Place k K} {a : ℤ} {f : K} (h : P.suppSumProdDef a f) : P.suppSumProdDef a (-f) := by
  have h1 : P.suppSumProdDef 0 (algebraMap k K (-1)) := artin_galois_eq_lem_1500 L P (-1)
  have := matrix_linear_le_lem_176 L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem matrix_linear_eq_lem_4472 {P : Place k K} {a : ℤ} {f g : K} (h1 : P.suppSumProdDef a f) (h2 : P.suppSumProdDef a g) :
    P.suppSumProdDef a (f - g) := by
  rw [sub_eq_add_neg]; exact matrix_linear_eq_lem_11100 L h1 (matrix_linear_eq_lem_9004 L h2)

theorem sum_prod_ne_zero_lem_10 {P : Place k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.nat_deg_exists_lem (f / g) = P.nat_deg_exists_lem f - P.nat_deg_exists_lem g := by
  rw [div_eq_mul_inv, L.val_eq_lem_308 k K P f g⁻¹ hf (inv_ne_zero hg), artin_galois_eq_lem_9850 L hg]; ring

theorem artin_galois_eq_lem_18 {P : Place k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.nat_deg_exists_lem (f ^ m) = m * P.nat_deg_exists_lem f := by
  induction m with
  | zero =>
    have := L.val_fld_270 k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.val_eq_lem_308 k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem abs_iff_lem_60 {P : Place k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.suppSumProdDef a f ↔ a ≤ P.nat_deg_exists_lem f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem combinatorics_graph_ne_zero_lem_260 {P : Place k K} {z : K} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  rintro rfl; rw [artin_galois_eq_zero_lem_4] at hz; exact absurd hz (by norm_num)

theorem core_arithmetic_ne_lem_166 {P : Place k K} {z : K} (hz : P.nat_deg_exists_lem z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, artin_galois_eq_zero_lem_4] at hz; exact absurd hz (by norm_num)
  · rw [L.val_fld_270 k K P c hc] at hz; exact absurd hz (by norm_num)

theorem artin_galois_mem_lem_154 {P : Place k K} {z : K} (hz : P.nat_deg_exists_lem z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.suppSumProdDef 0 f) : P.suppSumProdDef 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.val_fld_568 k K P z a 0 hz hc).1
  have matrix_linear_eq_lem_13028 : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr matrix_linear_eq_lem_13028 f ((L.val_fld_892 k K P f).mpr hf)
  exact (L.val_fld_892 k K P _).mp this

theorem core_arithmetic_prop_lem_628 {P : Place k K} {z : K} (hz : P.nat_deg_exists_lem z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.suppSumProdDef (P.nat_deg_exists_lem f - 1) (D f) := by
  have h_step_hyp_21172 := combinatorics_graph_ne_zero_lem_260 L hz
  rcases le_or_gt 0 (P.nat_deg_exists_lem f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.nat_deg_exists_lem f = m := ⟨(P.nat_deg_exists_lem f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact sum_mem_lem_1812 L (artin_galois_mem_lem_154 L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.suppSumProdDef 0 (f / z ^ m) := by
      right; rw [sum_prod_ne_zero_lem_10 L hf (pow_ne_zero _ h_step_hyp_21172), artin_galois_eq_lem_18 L h_step_hyp_21172, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply matrix_linear_eq_lem_11100 L
    · have h1 := matrix_linear_le_lem_176 L hu (matrix_linear_le_lem_176 L (matrix_linear_eq_lem_5412 L P m) (Or.inr (by
        rw [artin_galois_eq_lem_18 L h_step_hyp_21172, hz, mul_one]) : P.suppSumProdDef ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact sum_mem_lem_1812 L h1 (by omega)
    · have h2 := matrix_linear_le_lem_176 L (Or.inr (by rw [artin_galois_eq_lem_18 L h_step_hyp_21172, hz, mul_one]) : P.suppSumProdDef (m : ℤ) (z ^ m))
        (artin_galois_mem_lem_154 L hz D hD hu)
      exact sum_mem_lem_1812 L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.nat_deg_exists_lem f = -m := ⟨(-P.nat_deg_exists_lem f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.suppSumProdDef 0 (f * z ^ m) := by
      right; rw [L.val_eq_lem_308 k K P _ _ hf (pow_ne_zero _ h_step_hyp_21172), artin_galois_eq_lem_18 L h_step_hyp_21172, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have h_step_hyp_12788 : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.suppSumProdDef (-1) (z ^ m * D f) := by
      rw [h_step_hyp_12788]
      apply matrix_linear_eq_lem_4472 L (sum_mem_lem_1812 L (artin_galois_mem_lem_154 L hz D hD hu) (by norm_num))
      have := matrix_linear_le_lem_176 L (Or.inr (le_of_eq hm.symm) : P.suppSumProdDef (-(m : ℤ)) f)
        (matrix_linear_le_lem_176 L (matrix_linear_eq_lem_5412 L P m) (Or.inr (by
        rw [artin_galois_eq_lem_18 L h_step_hyp_21172, hz, mul_one]) : P.suppSumProdDef ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact sum_mem_lem_1812 L this (by omega)
    have h2 : P.suppSumProdDef (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [artin_galois_eq_lem_9850 L (pow_ne_zero _ h_step_hyp_21172), artin_galois_eq_lem_18 L h_step_hyp_21172, hz]; simp
    have := matrix_linear_le_lem_176 L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_step_hyp_21172), mul_one] at this
    exact sum_mem_lem_1812 L this (by omega)

end Arithmetic2.EffectiveForm.CoreArithmeticNs2478
