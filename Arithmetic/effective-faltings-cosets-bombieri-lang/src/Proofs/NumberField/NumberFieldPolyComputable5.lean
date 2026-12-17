module
public import Proofs.NumberField.NumberFieldPolyComputableLe
public import Proofs.Polynomial.PolyCoeff4

@[expose] public section

namespace AuxNs3019

open Real Polynomial aux_sym_4157 NumberField

def polyCoeffDef_43 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ aux_sym_9083 : ℕ, 2 ≤ aux_sym_9083 → (∀ i, |f.coeff i| ≤ (aux_sym_9083 : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → auxDef_426 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (aux_sym_9083 : ℝ) ^ A n j * |((auxDef_426 n f a b : ℤ) : ℝ)|

def auxDef_8266 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  auxDef_3981 M n j + M (n - 1) j

private lemma aux_le_lem_6180 {F : ℤ} (h : F ≠ 0) : (aux_sym_9553 F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : aux_sym_9553 F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma poly_eq_lem_52 (f : ℤ[X]) (a b : ℤ) :
    auxDef_426 f.natDegree f a b = aux_decl_911 f a b := rfl

private lemma poly_eq_lem_107 (f : ℤ[X]) (a b : ℤ) :
    auxDef_426 (f.natDegree + 1) f a b = b * aux_decl_911 f a b := by
  rw [auxDef_426, aux_decl_911, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem aux_lem_26339 {M : ℕ → ℕ → ℕ} (h : polyCoeffDef_9 M) :
    polyCoeffDef_43 (auxDef_8266 M) := by
  intro n j f hsep h1 h2 aux_sym_9083 h_step_13707 h_step_36023 a b hab hF
  have h_step_29405 : (1 : ℝ) ≤ aux_sym_9083 := by exact_mod_cast (by omega : 1 ≤ aux_sym_9083)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [poly_eq_lem_52] at hF ⊢
    have hT := aux_lem_31064 h f.natDegree j f hsep rfl aux_sym_9083 h_step_13707 h_step_36023
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ h_step_29405 (Nat.le_add_right _ _)
  · subst hn
    rw [poly_eq_lem_107] at hF ⊢
    have hR := h f hsep aux_sym_9083 j h_step_13707 h_step_36023 a b hab hF
    have aux_sym_4200 : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [aux_sym_4200] at hR
    refine hR.trans (mul_le_mul ?_ (aux_le_lem_6180 hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ h_step_29405 ?_
    simp only [auxDef_8266, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem computable_lem_688 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (auxDef_8266 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem aux_le_lem_1556 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : auxDef_8266 M n j ≤ auxDef_8266 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem aux_lem_30788 {A : ℕ → ℕ → ℕ}
    (h : polyCoeffDef_43 A) : polyCoeffDef_40 := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 aux_sym_9083 h_step_13707 h_step_36023 a b hab hF
  set H := ⌈aux_sym_9083⌉₊ with hH
  have h_step_21603 : aux_sym_9083 ≤ H := Nat.le_ceil aux_sym_9083
  have h_step_43708 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have h_step_36878 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (h_step_36023 i).trans h_step_21603
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H h_step_43708 h_step_36878 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have h_step_48618 : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ aux_sym_9083 ^ (2 * (A n j : ℝ)) := by
    have h_step_6656 : (H : ℝ) ≤ aux_sym_9083 ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ aux_sym_9083)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_6656 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((auxDef_426 n f a b : ℤ) : ℝ)| := hW
    _ ≤ aux_sym_9083 ^ (2 * (A n j : ℝ)) * |((auxDef_426 n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end AuxNs3019
