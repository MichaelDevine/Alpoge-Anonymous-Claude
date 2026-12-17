import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Matrix.MatrixFinrankLinearMap

namespace AuxNs4304

open AuxNs2092.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def aux_sym_4232 (a : V ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : V ν) (l : ν → ℤ) : ℂ :=
  ex (aux_sym_4232 a l ⬝ᵥ Ω *ᵥ aux_sym_4232 a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2)

omit [DecidableEq ν] in
theorem aux_sym_2515 (a : V ν) (j : Option ν) : aux_sym_3864 Ω a j = ∑' l, j.elim 1 (aux_sym_4232 a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_lem_20 (a : V ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i => (l i : ℝ) + a.1 i))) := by
  have e : aux_sym_4232 a l = aux_sym_822 fun i => (l i : ℝ) + a.1 i := by funext i; simp [aux_sym_4232, aux_sym_822]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = aux_sym_822 fun i => 2 * (l i : ℝ) + a.1 i := by funext i; simp [aux_sym_822]
  rw [term, norm_exp_eq_of_complex_lem_12, e, e', complex_eq_lem_224, add_im, ofReal_im, add_zero, eq_of_complex_lem_647, aux_eq_lem_14910]

omit [DecidableEq ν] in
theorem matrix_complex_le_lem_16 (h : (Ω.map im).PosDef) (a : V ν) (R : ℝ) : ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem h
  refine ⟨c / 2, by positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_lem_20, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine sum_le_lem_322 _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact sum_le_lem_322 _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have aux_sym_10106 := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h_step_21241 := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem norm_le_lem_176 (a : V ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (aux_sym_4232 a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖aux_sym_4232 a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ, add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem norm_prod_of_list_lem (h : (Ω.map im).PosDef) (a : V ν) (m : List ν) :
    Summable fun l => ‖(m.map (aux_sym_4232 a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := norm_le_lem_176 a m
  obtain ⟨ε, ε0, K', hK'⟩ := matrix_complex_le_lem_16 h a m.length
  refine (exp_sum_lem_2.mul_left (|K| * K')).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem norm_of_option_lem (h : (Ω.map im).PosDef) (a : V ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (aux_sym_4232 a l) * term Ω a l‖ := by
  simpa using norm_prod_of_list_lem h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem aux_eq_lem_12187 (h : Ω.IsSymm) (a : V ν) : aux_sym_3864 Ω a none = aux_sym_4578 Ω a := by
  rw [aux_sym_2515, aux_sym_4578, aux_sym_153, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : aux_sym_4232 a l = (fun i => (l i : ℂ)) + aux_sym_822 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i => (l i : ℂ)) + aux_sym_822 a.1 := by
    funext i; simp [aux_sym_822, two_mul]
  rw [Option.elim_none, one_mul, term, ← eq_of_complex_lem_376, e, e']
  simp only [aux_sym_5201, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [eq_of_complex_lem_972 h (aux_sym_822 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem aux_lem_22775 (h : Ω.IsSymm) (N : ℕ) (a : V ν) (b : aux_sym_6119 ν N) : aux_sym_296 N Ω a b = aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) a := by
  simp [aux_sym_296, aux_sym_288, aux_sym_79, aux_eq_lem_12187 h]

omit [DecidableEq ν] in
theorem eq_of_option_lem_79 (a : V ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    aux_sym_3864 Ω (a + aux_sym_5846 l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) * aux_sym_3864 Ω a j := by
  rw [aux_sym_2515, aux_sym_2515, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (aux_sym_4232 a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : aux_sym_4232 (a + aux_sym_5846 l) n = aux_sym_4232 a (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_5846]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + aux_sym_5846 l).1 i) ⬝ᵥ aux_sym_822 (a + aux_sym_5846 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, aux_sym_822, aux_sym_5846, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← eq_of_complex_lem_376, ← add_assoc, eq_of_complex_lem_376 _ (2 * _),
    aux_eq_lem_6007, mul_one, add_left_comm]

end AuxNs4304
