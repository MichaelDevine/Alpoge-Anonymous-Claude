import Proofs.WittVector.WittNumberFieldNnreal
import Proofs.NumberField.NumberFieldMvpolyRingHomLe3
import Proofs.NumberField.NumberFieldPlaceMvpolyLe9
import Proofs.NumberField.NumberFieldMvpolyFinrankEq9
import Proofs.NumberField.NumberFieldMvpolyFinrank18
import Proofs.NumberField.NumberFieldFinrankLogLe10
import Proofs.NumberField.NumberFieldMvpolyIdealLe2
import Proofs.MvPolynomial.MvpolyCoeffFinsupp
import Proofs.NumberField.NumberFieldFinrankLt
import Proofs.NumberField.NumberFieldPlaceProd

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open NumberField Module MvPolynomial AuxNs477 AuxNs477.AuxNs306

private lemma mvpoly_finsupp_lem_2 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma mvpoly_exp_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mvpoly_finsupp_lem_2, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem aux_lem_8123 {e₀ n B : ℕ} (aux_sym_4336 : numberFieldMvpolyAlgHomDef_2 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    numberFieldDef_47 (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast aux_sym_989
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (aux_sym_6226 e₀ F).2.2.2.2 B
  have hN := le_of_number_field_lem_37 ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : aux_sym_4157.ht ((a : F) / b) < aux_sym_217 e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using mvpoly_lem_110 F
  have aux_sym_398 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, aux_sym_989, sub_eq_zero, hab]
  have key := aux_sym_4336 F _ 0 hhom hsq le_rfl mvpoly_exp_le_of_number_field_lem a b aux_sym_989 aux_sym_398 (by simpa using hlt)
  have h_step_3470 := le_of_number_field_lem_82 a b ha0 aux_sym_989 hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have h_step_7688 : aux_sym_4157.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * aux_sym_4157.finrankIdealLogDef_6 ((a : F) / b) := calc
    aux_sym_4157.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        aux_sym_4157.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans h_step_3470) (by positivity)
  linarith

private lemma exp_log_le_lem_132 (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem aux_sym_10940 (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    aux_sym_217 e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  set L : ℝ := Real.log |(discr F : ℝ)| with h_step_16739
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [h_step_42880]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have h_step_40507 : d ≤ 2 * (1 + L) := finrank_log_le_of_number_field_lem_50 F
  have aux_sym_5406 := exp_log_le_lem_132 e₀ aux_sym_1538
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold aux_sym_217 numberFieldFinrankLogDef_102
  rw [← h_step_42880, ← h_step_16739]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg aux_sym_1538])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem aux_le_lem_5893 {n : ℕ} (hn : 0 < n) : 1 ≤ auxDef_5922 n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.AuxNs6720.auxDef_154; omega) 2)

variable (slope : AuxNs1676)
include slope

theorem aux_lem_32817 {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    numberFieldCardDef_3 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) (auxDef_5922 n) n a (auxDef_8577 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  aux_lem_16694 (aux_le_lem_5893 hn) aux_lem_30585 hn hna
    (aux_lem_13835 (aux_le_lem_5893 hn) aux_lem_1296 hn h₃
      (aux_sym_10514.AuxNs3032.Over.aux_lem_17319 hn (sq h₃) (aux_lem_11078 slope (sq (sq h₃)))))

theorem aux_lem_4373 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    numberFieldMvpolyAlgHomDef_2 q (1 / (t + 1)) (auxDef_5922 (aux_sym_10907 q t)) (auxDef_795 q t) :=
  aux_lem_1383 (aux_le_lem_5893 (Nat.succ_pos _)) (AuxNs781.AuxStruct29.aux_lem_6109 aux_lem_30585 aux_lem_1296)
    _ _ _ _ q t hq (aux_lem_19435 q)
    (aux_lem_32817 slope (Nat.succ_pos _) (le_max_right _ _))

theorem aux_lem_19353 (t : ℕ) : numberFieldDef_47 (1 / (t + 1)) (auxDef_14140 t) (auxDef_4887 t) :=
  aux_lem_8123 (aux_lem_4373 slope le_rfl (t + 1))

theorem aux_lem_28891 : auxDef_3366 auxDef_10831 := fun t _ F _ _ _ x h0 h1 =>
  (aux_lem_19353 slope t F x h0 h1).trans (add_le_add le_rfl (aux_sym_10940 _ _ F))

end aux_sym_5167.aux_sym_10058.AuxNs21
