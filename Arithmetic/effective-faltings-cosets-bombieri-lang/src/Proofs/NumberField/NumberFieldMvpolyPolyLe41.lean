module
public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module Polynomial Height aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_3317 (n k : ℕ) (m : Fin 2 →₀ ℕ) :
    ht ((MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k) : MvPolynomial (Fin 2) F).coeff m) ≤
      0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma aux_le_lem_2534 (hF : numberFieldMvpolyFinrankDef_120) (n : ℕ) (w : F) :
    logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) ≤
      finrank ℚ F * ((n : ℝ) + 1) ^ 2 + n * logHeight₁ w := by
  let p : Fin (n + 1) → MvPolynomial (Fin 2) F :=
    fun k ↦ MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (n - k)
  have hom (k : Fin (n + 1)) : (p k).IsHomogeneous n := by
    have h := ((MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow (k : ℕ)).mul
      ((MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow (n - k))
    rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.isLt)] at h
  have hC := hF F (Fin (n + 1)) p n 0 le_rfl (fun k ↦ (hom k).totalDegree_le)
    (fun k m ↦ aux_sym_3317 n k m)
  have h := logHeight_eval_le hom ![w, 1]
  simp only [mul_zero, add_zero, mul_one] at hC
  rw [logHeight₁_eq_logHeight]
  simp only [p, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one] at h
  linarith

private lemma finrank_log_le_of_poly_lem_2 (hT : auxDef_2526) (A B : F[X]) {n g : ℕ}
    (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ n) (h_step_46096 : ∀ k, ht (A.coeff k) ≤ g)
    (hBg : ∀ k, ht (B.coeff k) ≤ g) (z w : F) :
    logHeight₁ (aux_sym_9266 A B z w) ≤
      logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) +
        finrank ℚ F * (Real.log (2 * (n + 1)) + 4 * (n + 1) * g) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  let M : Fin 2 × (Fin 2 × Fin (n + 1)) → F := fun a ↦
    if a.1 = 0 then (if a.2.1 = 0 then A.coeff a.2.2 else B.coeff a.2.2)
    else if a.2 = (1, 0) then 1 else 0
  set v : Fin 2 × Fin (n + 1) → F := fun a ↦ ![z, 1] a.1 * w ^ (a.2 : ℕ)
  have aux_sym_6589 : logHeight v = logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) := by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_fun_mul_eq (x := ![z, 1]) (y := fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) (by simp)
      (Function.ne_iff.mpr ⟨0, by simp⟩)
  have h_step_54861 : (fun j ↦ ∑ a, M (j, a) * v a) = ![aux_sym_9266 A B z w, 1] := by
    funext j
    fin_cases j
    · simp only [aux_sym_9266, eval_eq_sum_range' (Nat.lt_succ_of_le hA),
        eval_eq_sum_range' (Nat.lt_succ_of_le hB), Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ z * (A.coeff k * w ^ k)),
        ← Fin.sum_univ_eq_sum_range (fun k ↦ B.coeff k * w ^ k)]
      simp [M, v, Fintype.sum_prod_type, mul_left_comm]
    · simp [M, v]
  have hM : logHeight M ≤ finrank ℚ F * (4 * (n + 1) * g) := by
    refine (hT F _ M).trans ?_
    calc ∑ a, logHeight₁ (M a)
        ≤ ∑ _a : Fin 2 × (Fin 2 × Fin (n + 1)), (finrank ℚ F * g : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h : ht (M a) ≤ g := by simp only [M]; split_ifs <;> simp [h_step_46096, hBg]
          simp only [ht] at h
          rw [div_le_iff₀ hd] at h
          linarith
      _ = finrank ℚ F * (4 * (n + 1) * g) := by simp; ring
  have h := logHeight_linearMap_apply_le M v
  rw [h_step_54861, aux_sym_6589, ← logHeight₁_eq_logHeight, totalWeight_eq_finrank] at h
  have hcard : (Nat.card (Fin 2 × Fin (n + 1)) : ℝ) = 2 * (n + 1) := by simp
  rw [hcard] at h
  linarith

private lemma log_le_lem_763 {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ} (hn : n ≤ g) :
    ((n : ℝ) + 1) ^ 2 + Real.log (2 * (n + 1)) + 4 * (n + 1) * g ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (hG.aux_sym_117 g) (by norm_num)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h7 : 7 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  have aux_sym_1276 : 7 * (g + 1) ^ 2 ≤ G' g := hL.le (hG.aux_sym_351 h7 (hG.aux_sym_32 h1 h2)) (by norm_num)
  have h_step_38824 : (7 * ((g : ℝ) + 1) ^ 2) ≤ G' g := by exact_mod_cast aux_sym_1276
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have aux_sym_5417 : Real.log (2 * (n + 1)) ≤ 2 * (n + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hng hg]

theorem aux_lem_6445 : auxDef_14096 := by
  intro G G' hL hT hF g n F _ _ A B hn hA hB h_step_46096 hBg z w
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := finrank_log_le_of_poly_lem_2 hT A B hA hB h_step_46096.2 hBg.2 z w
  have hp := aux_le_lem_2534 hF n w
  have hc := mul_le_mul_of_nonneg_left (log_le_lem_763 hL hn) hd.le
  simp only [ht]
  rw [div_le_iff₀ hd]
  have he : (logHeight₁ z / finrank ℚ F + n * (logHeight₁ w / finrank ℚ F) + G' g) *
      finrank ℚ F = logHeight₁ z + n * logHeight₁ w + finrank ℚ F * G' g := by
    field_simp
  rw [he]
  nlinarith

end AuxNs3019.AuxNs1893
