import Proofs.Matrix.MatrixDetComplexEq12
import Proofs.Matrix.MatrixDetComplex45

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem matrix_complex_le_of_list_lem (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (aux_sym_4232 b l)).prod * (ex (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := norm_le_lem_176 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖aux_sym_4232 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (aux_sym_4232 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_exp_eq_of_complex_lem_12, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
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

private theorem aux_lem_18598 (z : Fin g → ℂ) (b : aux_sym_6119 (Fin g) M) : aux_sym_3667 M Ω z b =
    complexDef_561 b * ∑' l, ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z)) * term Ω (aux_sym_283 b) l := by
  rw [aux_sym_3667, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = aux_sym_4232 (aux_sym_283 b) l := by
    funext j; simp [aux_sym_4232, aux_sym_283]
  have e' : 2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = aux_sym_822 (aux_sym_283 b).1 ⬝ᵥ aux_sym_822 (aux_sym_283 b).2 +
      2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2 := by
    simp only [dotProduct, aux_sym_4232, aux_sym_822, aux_sym_283, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [complexDef_561, term, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem complex_deriv_of_matrix_lem_16 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : aux_sym_6119 (Fin g) M) : HasDerivAt (fun s : ℂ => aux_sym_3667 M (Ω + s • D) (z + s • w) b)
      (complexDef_561 b * (Real.pi * I * ∑' l, (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ D *ᵥ aux_sym_4232 (aux_sym_283 b) l + 2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ w)) *
        (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z)) * term Ω (aux_sym_283 b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_of_list_lem h (aux_sym_283 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (aux_sym_283 b) l =
      ex (s * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ D *ᵥ aux_sym_4232 (aux_sym_283 b) l + 2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ w))) *
        (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z)) * term Ω (aux_sym_283 b) l) := by
    simp only [term, ← eq_of_complex_lem_376, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [aux_lem_18598, e]
  refine (deriv_sum_of_complex_lem_2 (lt_min one_pos (div_pos hε h0)) (exp_sum_lem_2.mul_left K) fun l s hs => ?_).const_mul _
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

private theorem complex_deriv_lem_212 (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : aux_sym_6119 (Fin g) M) (e : Bool)
    (p : auxDef_8359 g) : deriv (fun s : ℂ => aux_sym_3667 M (Ω + s • matrixComplexDef_129 p) z b) 0 / (2 * Real.pi * I) =
      complexDef_561 b * matrixComplexSumDef_10 e Ω z (aux_sym_283 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixComplexDef_129 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixComplexDef_129, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (complex_deriv_of_matrix_lem_16 h (matrixComplexDef_129 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, matrixComplexSumDef_10, aux_sym_5662]
  field_simp

theorem norm_of_complex_lem_15 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : auxDef_6132 g) :
    Summable fun l => ‖aux_sym_5662 e (aux_sym_4232 b l) t * (ex (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (aux_sym_4232 b l)).prod * (ex (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_of_list_lem h b m ‖z‖
    exact (exp_sum_lem_2.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [aux_sym_5662, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [aux_sym_5662, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [aux_sym_5662]
    · simpa [aux_sym_5662] using key [j]
  · simpa [aux_sym_5662] using key [p.1.1, p.1.2]

theorem eq_of_complex_lem_508 (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexSumDef_10 e Ω z (b + aux_sym_5846 l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (aux_sym_5846 l)) • matrixComplexSumDef_10 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10, matrixComplexSumDef_10, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    aux_sym_5662 e (aux_sym_4232 b n) t * (ex (2 * (aux_sym_4232 b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : aux_sym_4232 (b + aux_sym_5846 l) n = aux_sym_4232 b (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_5846]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + aux_sym_5846 l).1 i) ⬝ᵥ aux_sym_822 (b + aux_sym_5846 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (aux_sym_5846 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ aux_sym_822 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, aux_sym_822, aux_sym_5846, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, eq_of_complex_lem_376 _ (2 * _), aux_eq_lem_6007, mul_one,
    add_left_comm, eq_of_complex_lem_376]
  ring

theorem aux_eq_lem_1515 (h : aux_sym_4990 P.1) (b : aux_sym_6119 (Fin g) M) :
    complexDerivDef_40 M P (.inl b) = complexDef_561 b • matrixComplexSumDef_10 false P.1 0 (aux_sym_283 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662, matrixComplexDef_138, aux_lem_18598]
  · simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662]
  · exact complex_deriv_lem_212 h.2 0 b false p

theorem aux_eq_lem_3299 (h : aux_sym_4990 P.1) (b : aux_sym_6119 (Fin g) M) :
    complexDerivDef_40 M P (.inr b) = complexDef_561 b • matrixComplexSumDef_10 true P.1 P.2 (aux_sym_283 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662, aux_lem_18598]
  · have h1 := (complex_deriv_of_matrix_lem_16 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [complexDerivDef_40, complexDef_294, Sum.elim_inr, h1, matrixComplexSumDef_10, aux_sym_5662, ite_true]
    field_simp
  · exact complex_deriv_lem_212 h.2 P.2 b true p

theorem complex_deriv_lem_203 (h : aux_sym_4990 P.1) (b : aux_sym_6119 (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => aux_sym_3667 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, complexDerivDef_40 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := complex_deriv_of_matrix_lem_16 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_of_complex_lem_15 h.2 true P.2 (aux_sym_283 b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ w * (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ P.2)) * term P.1 (aux_sym_283 b) l) =
      ∑ j, matrixComplexSumDef_10 true P.1 P.2 (aux_sym_283 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [aux_sym_5662, ite_true]; ring
  simp only [h3, aux_eq_lem_3299 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end AuxNs4304
