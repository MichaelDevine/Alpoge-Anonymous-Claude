import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix Height

theorem eq_of_number_field_lem_40 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem eq_of_complex_lem_414 (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem eq_of_matrix_complex_lem_154 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : aux_sym_4990 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : aux_sym_6119 ν N) :
    ∃ (n : ℤ) (r : aux_sym_6119 ν M), aux_sym_296 N Ω (aux_decl_185 M l) b = ex (1 / M ^ 2) ^ n * aux_sym_1156 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, aux_sym_283 b = (M : ℝ)⁻¹ • aux_sym_5846 u := ⟨(j : ℤ) • up b, by
    rw [aux_sym_10726, aux_eq_lem_10001, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := aux_sym_27 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : aux_sym_6119 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : aux_decl_185 M l + aux_sym_283 b = aux_sym_283 r + aux_sym_5846 q := by
    rw [aux_decl_185, hu, ← smul_add, ← aux_lem_8507, hq, aux_lem_8507, aux_eq_lem_10001, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← aux_sym_10726]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [aux_eq_lem_13289 h, aux_sym_79, e, complex_eq_lem_355 h, ← aux_lem_5761, ← aux_lem_32162, ← mul_assoc, ← aux_lem_32162, ← eq_of_complex_lem_414, aux_sym_1156]
  congr 2
  rw [hu, aux_sym_10726 r, aux_decl_185, aux_eq_lem_6377, aux_eq_lem_9227, aux_eq_lem_9227, aux_eq_lem_5543, aux_eq_lem_5543]
  push_cast
  field_simp
  ring

theorem aux_lem_23505 : numberFieldDef_16 := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  choose n r hr using eq_of_matrix_complex_lem_154 z.aux_sym_5808 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← eq_of_complex_lem_414, eq_of_complex_lem_13 (t := 0) 1 (by push_cast; field_simp; ring),
      aux_eq_lem_5043])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, aux_sym_6518, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (eq_of_number_field_lem_40 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end AuxNs4304
