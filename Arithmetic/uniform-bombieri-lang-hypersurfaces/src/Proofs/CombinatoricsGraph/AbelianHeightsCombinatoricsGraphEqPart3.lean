module
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem combinatorics_graph_eq_lem_5710 (j : Fin g) (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    matrixDef_272 (j ::ₘ s) u = (u j : ℂ) * matrixDef_272 s u := by
  simp [matrixDef_272]

theorem norm_abs_eq_lem_6 (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    ‖matrixDef_272 s u‖ = (s.map fun j => |u j|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [matrixDef_272]
  | cons j s ih => rw [combinatorics_graph_eq_lem_5710, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons, Complex.norm_real,
      Real.norm_eq_abs]

theorem combinatorics_graph_eq_of_matrix_lem_122 (τ : Matrix (Fin g) (Fin g) ℂ) (z v : Fin g → ℂ) (t : ℂ) (u : Fin g → ℝ) :
    matrixDef_738 τ (z + t • v) u =
      matrixDef_738 τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v) * t) := by
  rw [matrixDef_738, matrixDef_738, ← Complex.exp_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

theorem combinatorics_graph_eq_lem_2806 (p : matrixDef_580 g) (x : Fin g → ℂ) :
    x ⬝ᵥ matrixDef_632 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
  simp [matrixDef_632, add_mulVec, single_mulVec, dotProduct, Function.update_apply]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem combinatorics_graph_eq_of_matrix_lem_16 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p : matrixDef_580 g)
    (t : ℂ) (u : Fin g → ℝ) :
    matrixDef_738 (τ + t • matrixDef_632 p) z u =
      matrixDef_738 τ z u * exp (2 * Real.pi * I * ((u p.1.1 : ℂ) * u p.1.2) * t) := by
  rw [matrixDef_738, matrixDef_738, ← Complex.exp_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    combinatorics_graph_eq_lem_2806, smul_eq_mul]
  congr 1
  ring

theorem has_deriv_sum_eq_of_exp_norm_lem {ι : Type*} (A c : ι → ℂ) (t₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : Summable fun n => ‖A n‖ * ‖c n‖ * Real.exp ((‖t₀‖ + r) * ‖c n‖))
    (h0 : Summable fun n => A n * exp (c n * t₀)) :
    HasDerivAt (fun t => ∑' n, A n * exp (c n * t)) (∑' n, A n * (c n * exp (c n * t₀))) t₀ := by
  refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y => A n * (c n * exp (c n * y))) hu
    Metric.isOpen_ball (convex_ball t₀ r).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr) h0 (Metric.mem_ball_self hr)
  · have := (((hasDerivAt_id' y).const_mul (c n)).cexp).const_mul (A n)
    convert this using 1
    ring
  · have hy' : ‖y‖ ≤ ‖t₀‖ + r := by
      have h1 := norm_sub_norm_le y t₀
      have h2 : ‖y - t₀‖ < r := by simpa [dist_eq_norm] using hy
      linarith
    rw [norm_mul, norm_mul, norm_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    calc (c n * y).re ≤ ‖c n * y‖ := re_le_norm _
      _ = ‖c n‖ * ‖y‖ := norm_mul _ _
      _ ≤ ‖c n‖ * (‖t₀‖ + r) := by gcongr
      _ = (‖t₀‖ + r) * ‖c n‖ := mul_comm _ _

theorem norm_abs_sum_le_lem_6 (u : Fin g → ℝ) (z : Fin g → ℂ) :
    -(u ⬝ᵥ fun j => (z j).im) ≤ ‖z‖ * ∑ j, |u j| := by
  rw [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
    _ = |u j| * |(z j).im| := abs_mul _ _
    _ ≤ |u j| * ‖z‖ := by gcongr; exact (abs_im_le_norm _).trans (norm_le_pi_norm z j)
    _ = ‖z‖ * |u j| := mul_comm _ _

theorem exp_norm_le_of_matrix_sum_lem (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} {δ : ℝ}
    (hY : ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) (z : Fin g → ℂ) (R : ℝ)
    (u : Fin g → ℝ) :
    ‖matrixDef_272 s u‖ * ‖matrixDef_738 τ z u‖ *
        Real.exp (Real.pi * δ / 2 * ∑ j, u j ^ 2 + R * ∑ j, |u j|) ≤
      (s.map fun j => |u j|).prod *
        Real.exp (-(Real.pi * δ / 2) * ∑ j, u j ^ 2 + (2 * Real.pi * ‖z‖ + R) * ∑ j, |u j|) := by
  rw [norm_abs_eq_lem_6, exp_norm_eq_of_matrix_lem_22, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Multiset.prod_nonneg fun x hx => ?_)
  · have h1 := mul_le_mul_of_nonneg_left (hY u) Real.pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left (norm_abs_sum_le_lem_6 u z) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    nlinarith
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _

theorem exp_norm_eq_of_matrix_sum_lem (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hY : ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) (a : Fin g → ℝ) (z : Fin g → ℂ)
    (R : ℝ) :
    Summable fun n : Fin g → ℤ =>
      ‖matrixDef_272 s (fun j => n j + a j)‖ * ‖matrixDef_738 τ z fun j => n j + a j‖ *
        Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 + R * ∑ j, |(n j : ℝ) + a j|) := by
  have key : ∀ (n : Fin g → ℤ) j, a j + 1 * (n j : ℝ) = n j + a j := fun n j => by ring
  have hsum : Summable fun n : Fin g → ℤ => (s.map fun j => |(n j : ℝ) + a j|).prod *
      Real.exp (-(Real.pi * δ / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2 +
        (2 * Real.pi * ‖z‖ + R) * ∑ j, |(n j : ℝ) + a j|) := by
    simpa only [key] using
      exp_abs_sum_eq_lem_4 s (δ := Real.pi * δ / 2) (by positivity) one_ne_zero (2 * Real.pi * ‖z‖ + R) a
  exact hsum.of_nonneg_of_le (fun n => by positivity) fun n => exp_norm_le_of_matrix_sum_lem s hY z R _

theorem abs_sum_le_lem_234 (u : Fin g → ℝ) (j k : Fin g) : |u j| * |u k| ≤ ∑ i, u i ^ 2 := by
  have hj : u j ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hk : u k ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  nlinarith [sq_nonneg (|u j| - |u k|), sq_abs (u j), sq_abs (u k)]

theorem combinatorics_graph_eq_of_matrix_lem_98 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) : matrixDef_362 M τ z c = matrixDef_900 0 M τ z c := by
  rw [matrixDef_362, matrixDef_900, matrixSumMatrixDef_30]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    push_cast
    ring
  simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul, matrixDef_738, hu]

theorem has_deriv_sum_eq_of_matrix_lem_4 (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (a : Fin g → ℝ) (z v : Fin g → ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => matrixSumMatrixDef_30 s τ a (z + t • v))
      (2 * Real.pi * I * ∑ j, v j * matrixSumMatrixDef_30 (j ::ₘ s) τ a (z + t • v)) t := by
  obtain ⟨δ, hδ, hY⟩ := hτ.sum_le_of_matrix_lem_22
  have hf : (fun t : ℂ => matrixSumMatrixDef_30 s τ a (z + t • v)) = fun t => ∑' n : Fin g → ℤ,
      (matrixDef_272 s (fun j => n j + a j) * matrixDef_738 τ z fun j => n j + a j) *
        exp (2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v) * t) := by
    funext t
    refine tsum_congr fun n => ?_
    rw [combinatorics_graph_eq_of_matrix_lem_122]
    ring
  have hc : ∀ u : Fin g → ℝ, ‖2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v)‖ ≤
      2 * Real.pi * ‖v‖ * ∑ j, |u j| := fun u => by
    have h_eq_hyp_2950 : ‖(fun j => (u j : ℂ)) ⬝ᵥ v‖ ≤ ‖v‖ * ∑ j, |u j| := by
      rw [dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (abs_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_two, mul_one]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_2950 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  rw [hf]
  refine (has_deriv_sum_eq_of_exp_norm_lem _ _ t one_pos ?_ ?_).congr_deriv ?_
  · refine (exp_norm_eq_of_matrix_sum_lem s hδ hY a z ((‖t‖ + 1 + 1) * (2 * Real.pi * ‖v‖))).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    have hx := hc fun j => (n j : ℝ) + a j
    set x := ‖2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v)‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hS : 0 ≤ Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 := by positivity
    have h1 : x * Real.exp ((‖t‖ + 1) * x) ≤ Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 +
        (‖t‖ + 1 + 1) * (2 * Real.pi * ‖v‖) * ∑ j, |(n j : ℝ) + a j|) := by
      calc x * Real.exp ((‖t‖ + 1) * x) ≤ Real.exp x * Real.exp ((‖t‖ + 1) * x) := by
            gcongr
            linarith [Real.add_one_le_exp x]
        _ = Real.exp ((‖t‖ + 1 + 1) * x) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ ‖t‖ + 1 + 1)
            nlinarith
    calc _ = ‖matrixDef_272 s fun j => (n j : ℝ) + a j‖ * ‖matrixDef_738 τ z fun j => (n j : ℝ) + a j‖ *
          (x * Real.exp ((‖t‖ + 1) * x)) := by rw [norm_mul]; ring
      _ ≤ _ := by gcongr
  · exact ((norm_eq_of_matrix_lem_6 s hτ a (z + t • v)).of_norm).congr fun n => by
      rw [combinatorics_graph_eq_of_matrix_lem_122]
      ring
  · have hs : ∀ j ∈ Finset.univ, Summable fun n : Fin g → ℤ =>
        v j * (matrixDef_272 (j ::ₘ s) (fun i => n i + a i) * matrixDef_738 τ (z + t • v) fun i => n i + a i) :=
      fun j _ => ((norm_eq_of_matrix_lem_6 (j ::ₘ s) hτ a (z + t • v)).of_norm).mul_left (v j)
    simp only [matrixSumMatrixDef_30, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [combinatorics_graph_eq_lem_5710, combinatorics_graph_eq_of_matrix_lem_122, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem has_deriv_eq_of_matrix_lem_2 (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (p : matrixDef_580 g) :
    HasDerivAt (fun t : ℂ => matrixSumMatrixDef_30 s (τ + t • matrixDef_632 p) a z)
      (2 * Real.pi * I * matrixSumMatrixDef_30 (p.1.1 ::ₘ p.1.2 ::ₘ s) τ a z) 0 := by
  obtain ⟨δ, hδ, hY⟩ := hτ.sum_le_of_matrix_lem_22
  have hf : (fun t : ℂ => matrixSumMatrixDef_30 s (τ + t • matrixDef_632 p) a z) = fun t => ∑' n : Fin g → ℤ,
      (matrixDef_272 s (fun j => n j + a j) * matrixDef_738 τ z fun j => n j + a j) *
        exp (2 * Real.pi * I * ((((n p.1.1 : ℝ) + a p.1.1 : ℝ) : ℂ) * (((n p.1.2 : ℝ) + a p.1.2 : ℝ) : ℂ)) * t) := by
    funext t
    refine tsum_congr fun n => ?_
    rw [combinatorics_graph_eq_of_matrix_lem_16]
    ring
  rw [hf]
  refine (has_deriv_sum_eq_of_exp_norm_lem _ _ 0 (by positivity : (0 : ℝ) < δ / 4) ?_ ?_).congr_deriv ?_
  · refine ((exp_norm_eq_of_matrix_sum_lem (p.1.1 ::ₘ p.1.2 ::ₘ s) hδ hY a z 0).mul_left
      (2 * Real.pi)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hq := abs_sum_le_lem_234 (fun j => (n j : ℝ) + a j) p.1.1 p.1.2
    have hc : ‖2 * Real.pi * I * ((((n p.1.1 : ℝ) + a p.1.1 : ℝ) : ℂ) * (((n p.1.2 : ℝ) + a p.1.2 : ℝ) : ℂ))‖ =
        2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_two, mul_one]
    rw [hc, norm_zero, zero_add, norm_mul, norm_abs_eq_lem_6, norm_abs_eq_lem_6, Multiset.map_cons,
      Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, zero_mul, add_zero]
    have he : Real.exp (δ / 4 * (2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|))) ≤
        Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ Real.pi * δ / 2)
      nlinarith [Real.pi_pos]
    have hP : 0 ≤ (s.map fun j => |(n j : ℝ) + a j|).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
        exact abs_nonneg _
    have hA : 0 ≤ |(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2| := by positivity
    calc _ = 2 * Real.pi * ((|(n p.1.1 : ℝ) + a p.1.1| * (|(n p.1.2 : ℝ) + a p.1.2| *
            (s.map fun j => |(n j : ℝ) + a j|).prod)) * ‖matrixDef_738 τ z fun j => (n j : ℝ) + a j‖ *
            Real.exp (δ / 4 * (2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|)))) := by
          ring
      _ ≤ _ := by gcongr
  · exact ((norm_eq_of_matrix_lem_6 s hτ a z).of_norm).congr fun n => by simp
  · simp only [mul_zero, Complex.exp_zero, mul_one, matrixSumMatrixDef_30, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [combinatorics_graph_eq_lem_5710]
    ring

theorem combinatorics_graph_eq_of_matrix_lem_6 (M : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (c : CoreArithmeticNs3768 g M) (p : matrixDef_580 g) :
    matrixDef_464 M τ c p = matrixDef_900 {p.1.1, p.1.2} M τ 0 c := by
  have h := has_deriv_eq_of_matrix_lem_2 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  have hf : (fun t : ℂ => matrixDef_668 M (τ + t • matrixDef_632 p) c) =
      fun t => matrixSumMatrixDef_30 0 (τ + t • matrixDef_632 p) (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    funext t
    rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
    rfl
  rw [matrixDef_464, hf, h.deriv, mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero]
  rfl

end Arithmetic2.AbelianHeights
