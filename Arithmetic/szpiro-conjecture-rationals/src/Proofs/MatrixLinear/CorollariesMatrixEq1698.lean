module
public import Proofs.MatrixLinear.CorollariesMatrixDet32

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups ModularForm

private lemma matrix_eq_lem_1698 {a b d : ℝ} (matrix_det_le_of_cont_lem : a * d ≠ 0) :
    ((matrixDetDef_32 a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; 0, d] := by
  simp only [matrixDetDef_32, matrix_det_le_of_cont_lem, ↓reduceDIte]
  rfl

private lemma det_eq_lem_262 {a b d : ℝ} (matrix_det_le_of_cont_lem : a * d ≠ 0) :
    (matrixDetDef_32 a b d).det.val = a * d := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, matrix_eq_lem_1698 matrix_det_le_of_cont_lem, Matrix.det_fin_two_of]
  ring

private lemma matrix_linear_eq_lem_12144 {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    ((matrixDetDef_32 a b d • τ : ℍ) : ℂ) = (a * τ + b) / d := by
  have matrix_det_le_of_cont_lem : a * d ≠ 0 := (mul_pos ha hd).ne'
  rw [coe_smul_of_det_pos (by rw [det_eq_lem_262 matrix_det_le_of_cont_lem]; positivity)]
  simp [num, denom, matrix_eq_lem_1698 matrix_det_le_of_cont_lem]

private lemma matrix_linear_dvd_lem_34 (G : ℍ → ℂ) {a b d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (τ : ℍ) :
    (G ∣[(2 : ℤ)] matrixDetDef_32 a b d) τ = (a / d : ℂ) * G (matrixDetDef_32 a b d • τ) := by
  have matrix_det_le_of_cont_lem : a * d ≠ 0 := (mul_pos ha hd).ne'
  have diff_det_eq_of_matrix_lem_6 : 0 < (matrixDetDef_32 a b d).det.val := by
    rw [det_eq_lem_262 matrix_det_le_of_cont_lem]; positivity
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ModularForm.slash_apply, σ, ite_eq_left diff_det_eq_of_matrix_lem_6, ContinuousAlgEquiv.refl_apply,
    det_eq_lem_262 matrix_det_le_of_cont_lem, abs_of_pos (mul_pos ha hd)]
  simp only [denom, matrix_eq_lem_1698 matrix_det_le_of_cont_lem]
  simp
  field_simp

private lemma sum_mem_of_prime_lem_18 (h l n : ℕ) (hl : l.Prime) (hlh : ¬ l ∣ h) :
    ∑ j ∈ Finset.range l, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) =
      if l ∣ n then (l : ℂ) else 0 := by
  have h_ne_zero_hyp_608 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  set ζ := cexp (2 * π * Complex.I * (n * h) / l) with hζ
  have h_abs_hyp_36 : ∀ j : ℕ, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [h_abs_hyp_36]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      exact ⟨m * h, by push_cast; field_simp⟩
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hc : ((n * h : ℕ) : ℂ) = ((m * l : ℤ) : ℂ) := by
        push_cast
        have := congrArg (· * ((l : ℂ) / (2 * π * Complex.I))) hm
        field_simp at this
        linear_combination this
      have hz : ((n * h : ℕ) : ℤ) = m * l := by exact_mod_cast hc
      have hdvd : l ∣ n * h := Int.natCast_dvd_natCast.mp ⟨m, by rw [hz]; ring⟩
      rcases (Nat.Prime.dvd_mul hl).mp hdvd with h' | h'
      · exact hn h'
      · exact hlh h'
    have h_step_hyp_1426 : ζ ^ l = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨n * h, by push_cast; field_simp⟩
    rw [geom_sum_eq hζ1, h_step_hyp_1426, sub_self, zero_div]

private lemma has_sum_sum_mem_of_prime_lem (h l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ) (hl : l.Prime)
    (hlh : ¬ l ∣ h)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n) (G τ))
    (τ : ℍ) :
    HasSum (fun n : ℕ ↦ c (l * n) * Function.Periodic.qParam 1 τ ^ n)
      ((∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l) τ) := by
  have h_lt_hyp_852 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have h_ne_zero_hyp_608 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  set A : ℕ → ℂ := fun n ↦
    if l ∣ n then c n * cexp (2 * π * Complex.I * n * τ / l) else 0 with hA
  have hsum : HasSum A
      ((∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l) τ) := by
    rw [Finset.sum_apply]
    have hj : ∀ j ∈ Finset.range l, HasSum
        (fun n : ℕ ↦ (1 / l : ℂ) * (c n * Function.Periodic.qParam 1
          ((matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l • τ : ℍ) : ℂ) ^ n))
        ((G ∣[(2 : ℤ)] matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l) τ) := by
      intro j _
      rw [matrix_linear_dvd_lem_34 G one_pos h_lt_hyp_852]
      simpa using (hG _).mul_left (1 / l : ℂ)
    convert hasSum_sum hj using 1
    funext n
    have hq : ∀ j : ℕ, Function.Periodic.qParam 1
        ((matrixDetDef_32 1 ((h * j : ℕ) : ℝ) l • τ : ℍ) : ℂ) ^ n =
        cexp (2 * π * Complex.I * n * τ / l) *
          cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) := by
      intro j
      rw [matrix_linear_eq_lem_12144 one_pos h_lt_hyp_852, Function.Periodic.qParam,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    calc A n = (1 / l : ℂ) * (c n * cexp (2 * π * Complex.I * n * τ / l)) *
          ∑ j ∈ Finset.range l, cexp (2 * π * Complex.I * ((n : ℂ) * (h * j : ℕ)) / l) := by
          rw [sum_mem_of_prime_lem_18 h l n hl hlh]
          simp only [hA]
          split_ifs
          · field_simp
          · simp
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hq]
          ring
  have hinj : Function.Injective (fun m : ℕ ↦ l * m) := fun _ _ hab ↦
    Nat.eq_of_mul_eq_mul_left hl.pos hab
  rw [← hinj.hasSum_iff] at hsum
  · convert hsum using 1
    funext m
    simp only [Function.comp_apply, hA, dvd_mul_right, ↓reduceIte]
    congr 1
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · intro x hx
    have hx' : ¬ l ∣ x := by
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    simp [hA, hx']

private lemma has_sum_dvd_of_prime_lem (l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ) (hl : l.Prime)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n) (G τ))
    (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if l ∣ n then (l : ℂ) * c (n / l) else 0) *
        Function.Periodic.qParam 1 τ ^ n)
      ((G ∣[(2 : ℤ)] (((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) * matrixDetDef_32 l 0 1)) τ) := by
  have h_lt_hyp_852 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have h1 : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 := by simp
  rw [h1, one_mul, matrix_linear_dvd_lem_34 G h_lt_hyp_852 one_pos]
  have hinj : Function.Injective (fun m : ℕ ↦ l * m) := fun _ _ hab ↦
    Nat.eq_of_mul_eq_mul_left hl.pos hab
  rw [← hinj.hasSum_iff]
  · convert (hG (matrixDetDef_32 l 0 1 • τ)).mul_left (l : ℂ) using 1
    · funext m
      have hq : Function.Periodic.qParam 1 ((matrixDetDef_32 l 0 1 • τ : ℍ) : ℂ) ^ m =
          Function.Periodic.qParam 1 τ ^ (l * m) := by
        rw [matrix_linear_eq_lem_12144 h_lt_hyp_852 one_pos, Function.Periodic.qParam,
          Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ hl.pos, hq]
      ring
    · simp
  · intro x hx
    have hx' : ¬ l ∣ x := by
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    simp [hx']

private lemma matrix_linear_eq_zero_of_has_sum_lem_4 (e : ℕ → ℂ)
    (he : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ e n * Function.Periodic.qParam 1 τ ^ n) 0) :
    e 0 = 0 := by
  have ht := tendsto_atImInfty_of_hasSum_qExpansion (h := 1) (f := fun _ : ℍ ↦ (0 : ℂ))
    one_pos (by simpa only [smul_eq_mul] using he)
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

private lemma convex_measure_eq_zero_of_has_sum_norm_lem (k : ℕ) : ∀ e : ℕ → ℂ,
    (∀ τ : ℍ, HasSum (fun n : ℕ ↦ e n * Function.Periodic.qParam 1 τ ^ n) 0) → e k = 0 := by
  induction k with
  | zero => exact fun e he ↦ matrix_linear_eq_zero_of_has_sum_lem_4 e he
  | succ k ih =>
    intro e he
    apply ih (fun n ↦ e (n + 1))
    intro τ
    have h0 := matrix_linear_eq_zero_of_has_sum_lem_4 e he
    have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    have h1 := ((hasSum_nat_add_iff' 1).mpr (he τ)).mul_left
      (Function.Periodic.qParam 1 (τ : ℂ))⁻¹
    convert h1 using 1
    · funext n
      rw [pow_succ]
      field_simp
    · simp [h0]

theorem matrix_linear_eq_lem_11122 : IsHasSumPrimeDvdPred := by
  refine ⟨fun M h l G c hl hlh hG τ ↦ ?_, fun G c d hc hd ↦ ?_⟩
  · have h1 := has_sum_sum_mem_of_prime_lem h l G c hl hlh hG τ
    unfold sumDef_366
    by_cases hM : l ∣ M
    · simpa [hM] using h1
    · have h2 := has_sum_dvd_of_prime_lem l G c hl hG τ
      simp only [hM, ↓reduceIte, Pi.add_apply]
      convert h1.add h2 using 1
      funext n
      simp only [not_false_eq_true, and_true]
      ring
  · funext k
    exact sub_eq_zero.mp (convex_measure_eq_zero_of_has_sum_norm_lem k (fun n ↦ c n - d n)
      (fun τ ↦ by simpa [sub_mul] using (hc τ).sub (hd τ)))

end Corollaries
