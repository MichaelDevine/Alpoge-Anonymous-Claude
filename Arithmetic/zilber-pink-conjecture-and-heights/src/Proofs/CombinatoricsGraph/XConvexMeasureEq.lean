import Proofs.CoreArithmetic.XMono

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℚ_[p] Λ] {κ κ' : Type} {r s : ℝ}
theorem convex_measure_eq_zero_lem_20 {c : ℚ_[p]} {M : Matrix κ' κ Λ} (hc : ‖c‖ ≤ s) (h : MatrixLinearNs1586 r M) : MatrixLinearNs1586 (s * r) (c • M) := fun i j =>
  (norm_smul_le c (M i j)).trans (mul_le_mul hc (h i j) (norm_nonneg _) ((norm_nonneg _).trans hc))
theorem combinatorics_graph_le_lem_8 (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
theorem witt_subspace_eq_lem_4 {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := le_antisymm (combinatorics_graph_le_lem_8 m) (not_lt.1 fun l => h (by
  have := (Padic.norm_intCast_lt_one_iff (p := p) (k := (m : ℤ))).1 (by simpa using l)
  exact_mod_cast this))
theorem combinatorics_graph_lt_lem : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
theorem core_arithmetic_lt_lem_764 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem matrix_linear_eq_lem_10600 {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (⟨x, h.le⟩ : ℤ_[p])).1 h
  have e : ‖x‖ = ‖(p : ℤ_[p]) * c‖ := by rw [← hc]; rfl
  rw [e, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right combinatorics_graph_lt_lem.le c.2
variable [IsUltrametricDist Λ] [NormOneClass Λ] [Fintype κ] [DecidableEq κ]
theorem tensorPower {X : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h : MatrixLinearNs1586 δ X) (k : ℕ) :
    MatrixLinearNs1586 (δ * δ * δ) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) := by
  induction k with
  | zero => simpa using mvpoly_poly_eq_lem_20 (by positivity)
  | succ k ih =>
    have c : (((k + 1).choose 2 : ℕ) : ℚ_[p]) = k + (k.choose 2 : ℕ) := by
      rw [show (k + 1).choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ k 1]; simp
    have e : (1 + X) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) • X - (((k + 1).choose 2 : ℕ) : ℚ_[p]) • (X * X) =
        ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) * (1 + X) + (k.choose 2 : ℚ_[p]) • (X * X * X) := by
      rw [c, pow_succ, Nat.cast_succ]
      simp only [add_smul, one_smul, mul_add, sub_mul, mul_one, one_mul, smul_mul_assoc]
      abel
    rw [e]
    refine add (matrix_le_lem_126 (by positivity) ih (add mvpoly_poly_eq_lem (mono h h1))) ?_
    simpa using convex_measure_eq_zero_lem_20 (combinatorics_graph_le_lem_8 (p := p) (k.choose 2)) (mul (by positivity) h0 (mul h0 h0 h h) h)
theorem artin_galois_prop_lem_222 {X : Matrix κ κ Λ} {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ t) (h2 : t ≤ 1) (h : MatrixLinearNs1586 δ X) (k : ℕ)
    (hk : ‖(k.choose 2 : ℚ_[p])‖ ≤ t) : MatrixLinearNs1586 (t * (δ * δ)) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X) := by
  have := add (mono (tensorPower (p := p) h0 (h1.trans h2) h k) (s := t * (δ * δ))
    (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_left h1 (by positivity))) (convex_measure_eq_zero_lem_20 hk (mul h0 h0 h h))
  simpa using this
theorem matrixLinearDef_900 [CompleteSpace Λ] (h2 : 2 < p) {U : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ (p : ℝ)⁻¹) (h : MatrixLinearNs1586 δ (U - 1)) :
    ∃ L : Matrix κ κ Λ, MatrixLinearNs1586 δ L ∧ ∀ k : ℕ, MatrixLinearNs1586 ((δ * ‖(k : ℚ_[p])‖) ^ 2) (U ^ k - 1 - (k : ℚ_[p]) • L) := by
  have q0 := combinatorics_graph_lt_lem (p := p)
  have witt_subspace_eq_lem_336 := core_arithmetic_lt_lem_764 (p := p)
  have polynomial_rings_exists_of_coeff_lem_6 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  generalize (p : ℝ)⁻¹ = q at *
  have p0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ch : ‖(p.choose 2 : ℚ_[p])‖ ≤ q := by
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (k := 2) two_ne_zero h2
    have : (p.choose 2 : ℚ_[p]) = p * m := by exact_mod_cast hm
    rw [this, norm_mul, polynomial_rings_exists_of_coeff_lem_6]; exact mul_le_of_le_one_right q0.le (combinatorics_graph_le_lem_8 m)
  have le : ∀ i : ℕ, δ * q ^ i ≤ q := fun i => (mul_le_of_le_one_right h0 (pow_le_one₀ q0.le witt_subspace_eq_lem_336.le)).trans h1
  let X : ℕ → Matrix κ κ Λ := fun i => U ^ p ^ i - 1
  have hs : ∀ i m, (1 + X i) ^ m = U ^ (p ^ i * m) := fun i m => by simp [X, pow_mul]
  have hE : ∀ i, MatrixLinearNs1586 (δ * q ^ i) (X i) → MatrixLinearNs1586 (q * (δ * q ^ i * (δ * q ^ i))) (X (i + 1) - (p : ℚ_[p]) • X i) := fun i x => by
    have := artin_galois_prop_lem_222 (p := p) (by positivity) (le i) witt_subspace_eq_lem_336.le x p ch
    rwa [hs, ← pow_succ] at this
  have hX : ∀ i, MatrixLinearNs1586 (δ * q ^ i) (X i) := fun i => by
    induction i with
    | zero => simpa [X] using h
    | succ i ih =>
      have := add (mono (hE i ih) (s := q * (δ * q ^ i)) (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) ((le i).trans witt_subspace_eq_lem_336.le)) q0.le)) (convex_measure_eq_zero_lem_20 polynomial_rings_exists_of_coeff_lem_6.le ih)
      rw [sub_add_cancel] at this
      exact mono this (le_of_eq (by ring))
  let L : ℕ → Matrix κ κ Λ := fun i => ((p : ℚ_[p]) ^ i)⁻¹ • X i
  have hL : ∀ i, MatrixLinearNs1586 (δ * δ * q ^ i) (L (i + 1) - L i) := fun i => by
    have e : L (i + 1) - L i = ((p : ℚ_[p]) ^ (i + 1))⁻¹ • (X (i + 1) - (p : ℚ_[p]) • X i) := by
      rw [smul_sub, smul_smul, show ((p : ℚ_[p]) ^ (i + 1))⁻¹ * p = ((p : ℚ_[p]) ^ i)⁻¹ by field_simp; ring]
    rw [e]
    refine mono (convex_measure_eq_zero_lem_20 (s := (q ^ (i + 1))⁻¹) (by rw [norm_inv, norm_pow, polynomial_rings_exists_of_coeff_lem_6]) (hE i (hX i))) (le_of_eq ?_)
    field_simp
    ring
  obtain ⟨L', t⟩ := convexMeasureDef_2 L witt_subspace_eq_lem_336 hL
  have IsMatrixLinearExistsPred212 : ∀ i, MatrixLinearNs1586 (δ * δ * q ^ i) (L' - L i) := fun i => by
    have : ∀ n, MatrixLinearNs1586 (δ * δ * q ^ i) (L (n + i) - L i) := fun n => by
      induction n with
      | zero => simpa using mvpoly_poly_eq_lem_20 (by positivity)
      | succ n ih =>
        have := add (mono (hL (n + i)) (s := δ * δ * q ^ i) (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one q0.le witt_subspace_eq_lem_336.le (Nat.le_add_left _ _)) (by positivity))) ih
        rw [sub_add_sub_cancel] at this
        rwa [Nat.add_right_comm]
    exact core_arithmetic_prop_of_matrix_tendsto_lem (((tendsto_add_atTop_iff_nat i).2 t).sub_const (L i)) tendsto_const_nhds (.of_forall this)
  refine ⟨L', ?_, fun k => ?_⟩
  · have := add (mono (IsMatrixLinearExistsPred212 0) (s := δ) (by simpa using mul_le_of_le_one_right h0 (h1.trans witt_subspace_eq_lem_336.le)))
      (show MatrixLinearNs1586 δ (L 0) by simpa [L, X] using h)
    simpa using this
  · rcases eq_or_ne k 0 with rfl | linear_recurrence_eq_lem_476
    · simpa using mvpoly_poly_eq_lem_20 (le_refl (0 : ℝ))
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd linear_recurrence_eq_lem_476 p hp.out.ne_one
    have matrix_eq_lem_630 : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ = q ^ i := by push_cast; rw [norm_mul, norm_pow, polynomial_rings_exists_of_coeff_lem_6, witt_subspace_eq_lem_4 hm, mul_one]
    have e : U ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) • L' =
        ((1 + X i) ^ m - 1 - (m : ℚ_[p]) • X i) - ((p ^ i * m : ℕ) : ℚ_[p]) • (L' - L i) := by
      rw [hs, smul_sub ((p ^ i * m : ℕ) : ℚ_[p]), smul_smul, show ((p ^ i * m : ℕ) : ℚ_[p]) * ((p : ℚ_[p]) ^ i)⁻¹ = m by push_cast; field_simp]
      abel
    rw [e, matrix_eq_lem_630]
    exact core_arithmetic_prop_lem_12 (mono (artin_galois_prop_lem_222 (p := p) (by positivity) ((le i).trans witt_subspace_eq_lem_336.le) le_rfl (hX i) m (combinatorics_graph_le_lem_8 _)) (le_of_eq (by ring)))
      (mono (convex_measure_eq_zero_lem_20 matrix_eq_lem_630.le (IsMatrixLinearExistsPred212 i)) (le_of_eq (by ring)))
theorem IsAbsExistsPred290 (h2 : 2 < p) {z : ℚ_[p]} (h : ‖z - 1‖ < 1) (h1 : z ≠ 1) : ∃ l : ℚ_[p], ‖l‖ = ‖z - 1‖ ∧ ∀ k : ℕ,
    ‖z ^ k - 1 - k * l‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 ∧ ‖z ^ k - 1‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by
  obtain ⟨L, -, hL⟩ := matrixLinearDef_900 (Λ := ℚ_[p]) (U := Matrix.scalar Unit z) h2 (norm_nonneg (z - 1)) (matrix_linear_eq_lem_10600 h) fun i j => by
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have a : ∀ k : ℕ, ‖z ^ k - 1 - k * L () ()‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 := fun k => by
    have := hL k () ()
    rw [← map_pow] at this
    simpa using this
  have u : ∀ x y : ℚ_[p], ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖ := fun x y e => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e.ne
    rwa [sub_add_cancel, max_eq_right e.le] at this
  have matrixLinearDef_216 : ‖L () ()‖ = ‖z - 1‖ := u _ _ (by
    have := a 1
    simp only [pow_one, Nat.cast_one, one_mul, norm_one, mul_one] at this
    rw [norm_sub_rev]; nlinarith)
  refine ⟨L () (), matrixLinearDef_216, fun k => ⟨a k, ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | linear_recurrence_eq_lem_476
  · simp
  have abs_ne_zero_lem_140 : 0 < ‖(k : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast linear_recurrence_eq_lem_476)
  have e : ‖(k : ℚ_[p]) * L () ()‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by rw [norm_mul, matrixLinearDef_216, mul_comm]
  rw [← e]
  refine u _ _ ((a k).trans_lt ?_)
  have := mul_pos d0 abs_ne_zero_lem_140
  have : ‖z - 1‖ * ‖(k : ℚ_[p])‖ < 1 := by nlinarith [combinatorics_graph_le_lem_8 (p := p) k]
  rw [e]; nlinarith
theorem combinatorics_graph_eq_lem_3110 : IsMatrixPrimeNormExistsPred := by
  intro p _ S κ _ _ U z _ h2 hU hz h1
  have q0 := combinatorics_graph_lt_lem (p := p)
  have witt_subspace_eq_lem_336 := core_arithmetic_lt_lem_764 (p := p)
  obtain ⟨L, idealDef_218, hL⟩ := matrixLinearDef_900 h2 q0.le le_rfl hU
  obtain ⟨l, matrixLinearDef_216, hl⟩ := IsAbsExistsPred290 h2 hz h1
  have dq := matrix_linear_eq_lem_10600 hz
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have convexMeasureDef_642 : l ≠ 0 := norm_pos_iff.1 (matrixLinearDef_216 ▸ d0)
  have polynomial_rings_exists_of_coeff_lem_6 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have matrix_linear_mem_lem_1776 : ∀ k : ℕ, ‖z ^ k‖ = 1 := fun k => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by simpa using hz.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hz.le] at this
    rw [norm_pow, this, one_pow]
  generalize (p : ℝ)⁻¹ = q at *
  generalize hδ : ‖z - 1‖ = δ at *
  refine ⟨⟨l⁻¹ • L, ?_, fun k => ?_⟩, fun w ε hw he => ?_⟩
  · exact mono (convex_measure_eq_zero_lem_20 (s := δ⁻¹) (by rw [norm_inv, matrixLinearDef_216]) idealDef_218) (mul_le_of_le_one_right (by positivity) witt_subspace_eq_lem_336.le)
  · have e : U ^ k - 1 - (z ^ k - 1) • l⁻¹ • L = (U ^ k - 1 - (k : ℚ_[p]) • L) - ((z ^ k - 1 - k * l) * l⁻¹) • L := by
      rw [smul_smul, sub_sub (U ^ k - 1), ← add_smul]; congr 2; field_simp; ring
    have linear_recurrence_eq_lem_476 := norm_nonneg (k : ℚ_[p])
    rw [e, (hl k).2, show (δ * ‖(k : ℚ_[p])‖) ^ 2 / δ ^ 2 = ‖(k : ℚ_[p])‖ ^ 2 by field_simp]
    refine core_arithmetic_prop_lem_12 (mono (hL k) ?_) (mono (convex_measure_eq_zero_lem_20 (s := δ * ‖(k : ℚ_[p])‖ ^ 2) ?_ idealDef_218) ?_)
    · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left linear_recurrence_eq_lem_476 witt_subspace_eq_lem_336.le) 2
    · rw [norm_mul, norm_inv, matrixLinearDef_216, ← div_eq_mul_inv, div_le_iff₀ d0]
      exact (hl k).1.trans (le_of_eq (by ring))
    · have : δ * q ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖(k : ℚ_[p])‖]
  · have key : ∀ i : ℕ, ∃ k : ℕ, ‖z ^ k - w‖ ≤ δ * q ^ i := fun i => by
      induction i with
      | zero =>
        exact ⟨0, by rw [norm_sub_rev]; simpa using hw⟩
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        have nd : ‖z ^ k * (p : ℚ_[p]) ^ i * l‖ = δ * q ^ i := by rw [norm_mul, norm_mul, matrix_linear_mem_lem_1776, norm_pow, polynomial_rings_exists_of_coeff_lem_6, matrixLinearDef_216]; ring
        have dp : 0 < δ * q ^ i := by positivity
        have n0 : z ^ k * (p : ℚ_[p]) ^ i * l ≠ 0 := norm_pos_iff.1 (nd ▸ dp)
        have t1 : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)‖ ≤ 1 := by
          rw [norm_div, nd, norm_sub_rev]; exact (div_le_one dp).2 hk
        obtain ⟨m, hm⟩ := (PadicInt.denseRange_natCast (p := p)).exists_dist_lt ⟨_, t1⟩ q0
        have hm' : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m‖ < q := by
          have h' : dist ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)) (((m : ℤ_[p]) : ℚ_[p])) < q := hm
          rwa [dist_eq_norm, PadicInt.coe_natCast] at h'
        refine ⟨k + p ^ i * m, ?_⟩
        have e : z ^ (k + p ^ i * m) - w = z ^ k * (z ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) * l) +
            -(z ^ k * (p : ℚ_[p]) ^ i * l * ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m)) := by
          rw [mul_sub (z ^ k * (p : ℚ_[p]) ^ i * l), mul_div_cancel₀ _ n0, pow_add]; push_cast; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, matrix_linear_mem_lem_1776, one_mul]
          have a : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ ≤ q ^ i := by
            push_cast; rw [norm_mul, norm_pow, polynomial_rings_exists_of_coeff_lem_6]; exact mul_le_of_le_one_right (by positivity) (combinatorics_graph_le_lem_8 m)
          have b : δ * q ^ i ≤ q := (mul_le_of_le_one_right d0.le (pow_le_one₀ q0.le witt_subspace_eq_lem_336.le)).trans dq
          refine (hl _).1.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a d0.le) 2).trans ?_)
          rw [sq, pow_succ, ← mul_assoc δ (q ^ i) q]; exact mul_le_mul_of_nonneg_left b dp.le
        · rw [norm_neg, norm_mul, nd, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hm'.le dp.le
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one he witt_subspace_eq_lem_336
    obtain ⟨k, hk⟩ := key i
    exact ⟨k, hk.trans ((mul_le_of_le_one_left (by positivity) hz.le).trans hi.le)⟩
end PureShimura.MatrixLinearNs1454.X
