module
public import Proofs.NumberField.NumberFieldPolyCoeff4
public import Proofs.Polynomial.PolyCoeff5

@[expose] public section

namespace AuxNs3019

open Real Polynomial aux_sym_4157 NumberField

private lemma aux_le_lem_8673 {m : ℕ} (hm : 0 < m) : aux_sym_9553 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma aux_le_lem_2203 {b F : ℤ} (h : b * F ≠ 0) :
    (aux_sym_9553 (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : aux_sym_9553 (b * F).natAbs ≤ (b * F).natAbs := aux_le_lem_8673 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def polyCoeffDef_22 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ aux_sym_9083 : ℕ, 2 ≤ aux_sym_9083 → (∀ i, |f.coeff i| ≤ (aux_sym_9083 : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (aux_sym_9083 : ℝ) ^ A n j * |(aux_decl_911 f a b : ℝ)|

def auxDef_3981 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem aux_lem_31064 {M : ℕ → ℕ → ℕ} (h : polyCoeffDef_9 M) :
    polyCoeffDef_22 (auxDef_3981 M) := by
  intro n j f hsep aux_sym_8921 aux_sym_9083 h_step_13707 h_step_36023 a b hab hF
  subst aux_sym_8921
  have h_step_41445 : (2 : ℝ) ≤ aux_sym_9083 := by exact_mod_cast h_step_13707
  have h_step_29405 : (1 : ℝ) ≤ (aux_sym_9083 : ℝ) ^ auxDef_3981 M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have h_step_44313 : 1 ≤ |(aux_decl_911 f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |aux_decl_911 f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have aux_sym_4153 : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [aux_sym_4153, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le h_step_29405 h_step_44313
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * aux_decl_911 f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep aux_sym_9083 j h_step_13707 h_step_36023 a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have h_step_37044 : |(b : ℝ)| ≤ H := le_max_right _ _
    have h_step_8519 : 0 < H := by linarith
    have h_step_3470 := aux_le_lem_2203 hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (aux_sym_9083 : ℝ) ^ auxDef_3981 M f.natDegree j * |(aux_decl_911 f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (aux_sym_9083 : ℝ) ^ M f.natDegree j * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) := h1
        _ ≤ (aux_sym_9083 : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(aux_decl_911 f a b : ℝ)|) := by
          gcongr
        _ ≤ (aux_sym_9083 : ℝ) ^ M f.natDegree j * (H * |(aux_decl_911 f a b : ℝ)|) := by
          gcongr
        _ = (aux_sym_9083 : ℝ) ^ auxDef_3981 M f.natDegree j * |(aux_decl_911 f a b : ℝ)| * H := by
          rw [auxDef_3981]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add h_step_8519, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 h_step_8519

theorem computable_lem_650 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (auxDef_3981 M) := by
  exact hM

theorem aux_le_lem_9265 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    auxDef_3981 M n j ≤ auxDef_3981 M' n j := by
  exact hMM' n j

theorem aux_lem_8458 {A : ℕ → ℕ → ℕ} (h : polyCoeffDef_22 A) :
    polyCoeffDef_14 := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep aux_sym_8921 aux_sym_9083 h_step_13707 h_step_36023 a b hab hF
  set N : ℕ := ⌈aux_sym_9083⌉₊ with hN
  have h_step_10753 : aux_sym_9083 ≤ N := Nat.le_ceil aux_sym_9083
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans h_step_13707 h_step_10753
    exact_mod_cast this
  have h_step_45973 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (h_step_36023 i) h_step_10753
    exact_mod_cast this
  have h1 := h n j f hsep aux_sym_8921 N hN2 h_step_45973 a b hab hF
  have h_step_6656 : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have aux_sym_4153 : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [aux_sym_4153]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have aux_sym_4200 : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have h_step_41110 : (N : ℝ) ≤ aux_sym_9083 ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < aux_sym_9083 + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have h_step_36387 : (N : ℝ) ^ A n j ≤ aux_sym_9083 ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_41110 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h_step_6656 aux_sym_4200
    _ ≤ (N : ℝ) ^ A n j * |(aux_decl_911 f a b : ℝ)| := h1
    _ ≤ aux_sym_9083 ^ (2 * (A n j : ℝ)) * |(aux_decl_911 f a b : ℝ)| := by
      gcongr

end AuxNs3019
