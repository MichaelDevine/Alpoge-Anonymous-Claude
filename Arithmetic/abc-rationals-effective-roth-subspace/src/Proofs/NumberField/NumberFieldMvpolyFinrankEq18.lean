import Proofs.NumberField.NumberFieldPlaceMvpolyDefs5

section

noncomputable section
namespace aux_sym_4781.aux_sym_5681
open _root_.NumberField Height Module aux_sym_4157 MvPolynomial

namespace AuxStruct13
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_6400 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, hx]

theorem aux_sym_290 : z.val 0 = 0 :=
  (aux_sym_6400 z z.A.zero_mem).trans (map_zero z.φ)

theorem aux_lem_319 : z.val 1 = 1 :=
  (aux_sym_6400 z z.A.one_mem).trans (map_one z.φ)

theorem aux_lem_530 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_add]
  rfl

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_mul]
  rfl

theorem aux_sym_63 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [aux_sym_290]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← aux_lem_585 z hx hx', mul_inv_cancel₀ h0, aux_lem_319]

theorem aux_lem_253 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := aux_lem_585 z hy hy'
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

theorem aux_eq_lem_4 (n : ℕ) : z.val (n : K) = n :=
  (aux_sym_6400 z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem aux_eq_lem_60 (a : ℤ) : z.val (a : K) = a :=
  (aux_sym_6400 z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem aux_eq_lem_4002 [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := aux_lem_585 z hr (natCast_mem z.A r.den)
  rw [e, aux_eq_lem_60, aux_eq_lem_4] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem aux_sym_10227 {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, aux_eq_lem_60 z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [aux_lem_585 z hp.1 (he i), hp.2]⟩

end AuxStruct13

section Height
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_2091 : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem aux_sym_7452 : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem aux_sym_2843 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [aux_sym_2091]
  | succ n ih =>
    have h := aux_le_lem_992 (n : F) 1
    rw [aux_sym_7452] at h
    push_cast
    linarith

theorem aux_le_lem_4174 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [aux_sym_1665] using aux_sym_2843 n

theorem aux_le_lem_967 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := aux_sym_8418 (r.num : F) (r.den : F)⁻¹
  rw [aux_lem_7544, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := aux_le_lem_4174 (F := F) r.num
  have := aux_sym_2843 (F := F) r.den
  linarith

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_le_lem_6579 (P : Pair) (z : aux_sym_5167.V.AuxStruct13 P.K F) : 0 ≤ aux_decl_633 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end aux_sym_4781.aux_sym_5681
