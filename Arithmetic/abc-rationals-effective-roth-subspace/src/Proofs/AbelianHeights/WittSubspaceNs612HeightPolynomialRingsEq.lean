import Proofs.WittSubspace.WittSubspaceNs612Frames2

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs612
open _root_.NumberField Height Module AbcStatement MvPolynomial

namespace CoreArithmeticNs62
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 :=
  (polynomial_rings_eq_lem_4206 z z.A.zero_mem).trans (map_zero z.φ)

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 :=
  (polynomial_rings_eq_lem_4206 z z.A.one_mem).trans (map_one z.φ)

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]
  rfl

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]
  rfl

theorem abs_ne_zero_lem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [artin_galois_eq_zero_lem_6]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← artin_galois_mem_lem_24 z hx hx', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]

theorem polynomial_rings_ne_zero_lem_4 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 z hy hy'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

theorem sum_mem_lem (n : ℕ) : z.val (n : K) = n :=
  (polynomial_rings_eq_lem_4206 z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem artin_galois_eq_lem_28 (a : ℤ) : z.val (a : K) = a :=
  (polynomial_rings_eq_lem_4206 z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem polynomial_rings_mem_lem_162 [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := artin_galois_mem_lem_24 z hr (natCast_mem z.A r.den)
  rw [e, artin_galois_eq_lem_28, sum_mem_lem] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem mvpoly_poly_mem_lem_304 {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, artin_galois_eq_lem_28 z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [artin_galois_mem_lem_24 z hp.1 (he i), hp.2]⟩

end CoreArithmeticNs62

section Height
variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem log_height_le_lem_20 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem log_le_lem_392 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [mvpoly_poly_sum_ne_zero_lem_2]
  | succ n ih =>
    have h := log_le_lem_156 (n : F) 1
    rw [log_height_log_eq_zero_lem_2] at h
    push_cast
    linarith

theorem log_height_finrank_le_of_abs_lem_2 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [log_height_le_lem_20] using log_le_lem_392 n

theorem matrix_linear_le_lem_234 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := log_height_le_lem_132 (r.num : F) (r.den : F)⁻¹
  rw [log_height_eq_lem_14, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := log_height_finrank_le_of_abs_lem_2 (F := F) r.num
  have := log_le_lem_392 (F := F) r.den
  linarith

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_height_le_lem_100 (P : Pair) (z : Arithmetic2.V.CoreArithmeticNs62 P.K F) : 0 ≤ wittSubspaceDef_406 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end ExplicitBounds.WittSubspaceNs612
