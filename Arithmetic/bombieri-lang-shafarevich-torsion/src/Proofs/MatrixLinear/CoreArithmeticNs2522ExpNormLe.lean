import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixAbs4
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart12

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem exp_norm_le_of_matrix_lem_20 (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (IsIdealCardAbsExistsPred b l)).prod * (ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := exp_norm_abs_le_lem_20 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖IsIdealCardAbsExistsPred b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, diff_exp_norm_eq_lem_2, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem sum_eq_lem_1484 (z : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) M) : matrixDef_362 M Ω z b =
    coreArithmeticDef_2526 b * ∑' l, ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z)) * term Ω (IsConvexMeasureExistsPred2 b) l := by
  rw [matrixDef_362, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l := by
    funext j; simp [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2]
  have e' : 2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2 +
      2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2 := by
    simp only [dotProduct, IsIdealCardAbsExistsPred, artinGaloisDef_132, IsConvexMeasureExistsPred2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [coreArithmeticDef_2526, term, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem has_deriv_sum_eq_of_matrix_lem_2 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : MatrixLinearNs1568 (Fin g) M) : HasDerivAt (fun s : ℂ => matrixDef_362 M (Ω + s • D) (z + s • w) b)
      (coreArithmeticDef_2526 b * (Real.pi * I * ∑' l, (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l + 2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ w)) *
        (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z)) * term Ω (IsConvexMeasureExistsPred2 b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_20 h (IsConvexMeasureExistsPred2 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (IsConvexMeasureExistsPred2 b) l =
      ex (s * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l + 2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ w))) *
        (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z)) * term Ω (IsConvexMeasureExistsPred2 b) l) := by
    simp only [term, ← matrix_linear_eq_lem_4958, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [sum_eq_lem_1484, e]
  refine (has_deriv_sum_eq_of_norm_lem (lt_min one_pos (div_pos hε h0)) (exp_abs_sum_eq_lem_2.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem deriv_eq_lem_880 (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) M) (e : Bool)
    (p : matrixDef_580 g) : deriv (fun s : ℂ => matrixDef_362 M (Ω + s • matrixDef_632 p) z b) 0 / (2 * Real.pi * I) =
      coreArithmeticDef_2526 b * matrixDef_430 e Ω z (IsConvexMeasureExistsPred2 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixDef_632 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixDef_632, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (has_deriv_sum_eq_of_matrix_lem_2 h (matrixDef_632 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, matrixDef_430, matrixAbsDef_4]
  field_simp

theorem norm_eq_lem_302 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : PolynomialRingsStruct196 g) :
    Summable fun l => ‖matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) t * (ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (IsIdealCardAbsExistsPred b l)).prod * (ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_20 h b m ‖z‖
    exact (exp_abs_sum_eq_lem_2.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [matrixAbsDef_4, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [matrixAbsDef_4, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [matrixAbsDef_4]
    · simpa [matrixAbsDef_4] using key [j]
  · simpa [matrixAbsDef_4] using key [p.1.1, p.1.2]

theorem matrix_linear_eq_lem_6692 (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_430 e Ω z (b + polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • matrixDef_430 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, matrixDef_430, matrixDef_430, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    matrixAbsDef_4 e (IsIdealCardAbsExistsPred b n) t * (ex (2 * (IsIdealCardAbsExistsPred b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : IsIdealCardAbsExistsPred (b + polynomial_rings_ne_zero_of_matrix_abs_lem l) n = IsIdealCardAbsExistsPred b (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + polynomial_rings_ne_zero_of_matrix_abs_lem l).1 i) ⬝ᵥ artinGaloisDef_132 (b + polynomial_rings_ne_zero_of_matrix_abs_lem l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (polynomial_rings_ne_zero_of_matrix_abs_lem l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ artinGaloisDef_132 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, matrix_linear_eq_lem_4958 _ (2 * _), sum_prod_mem_lem_78, mul_one,
    add_left_comm, matrix_linear_eq_lem_4958]
  ring

theorem matrix_linear_eq_lem_1226 (h : MatrixLinearNs1282 P.1) (b : MatrixLinearNs1568 (Fin g) M) :
    derivAbsDef_20 M P (.inl b) = coreArithmeticDef_2526 b • matrixDef_430 false P.1 0 (IsConvexMeasureExistsPred2 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4, matrixDef_668, sum_eq_lem_1484]
  · simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4]
  · exact deriv_eq_lem_880 h.2 0 b false p

theorem matrix_linear_eq_lem_2634 (h : MatrixLinearNs1282 P.1) (b : MatrixLinearNs1568 (Fin g) M) :
    derivAbsDef_20 M P (.inr b) = coreArithmeticDef_2526 b • matrixDef_430 true P.1 P.2 (IsConvexMeasureExistsPred2 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4, sum_eq_lem_1484]
  · have h1 := (has_deriv_sum_eq_of_matrix_lem_2 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [derivAbsDef_20, derivAbsDef_14, Sum.elim_inr, h1, matrixDef_430, matrixAbsDef_4, ite_true]
    field_simp
  · exact deriv_eq_lem_880 h.2 P.2 b true p

theorem has_deriv_sum_eq_lem_12 (h : MatrixLinearNs1282 P.1) (b : MatrixLinearNs1568 (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => matrixDef_362 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, derivAbsDef_20 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := has_deriv_sum_eq_of_matrix_lem_2 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_eq_lem_302 h.2 true P.2 (IsConvexMeasureExistsPred2 b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ w * (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ P.2)) * term P.1 (IsConvexMeasureExistsPred2 b) l) =
      ∑ j, matrixDef_430 true P.1 P.2 (IsConvexMeasureExistsPred2 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [matrixAbsDef_4, ite_true]; ring
  simp only [h3, matrix_linear_eq_lem_2634 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end CoreArithmeticNs2522
