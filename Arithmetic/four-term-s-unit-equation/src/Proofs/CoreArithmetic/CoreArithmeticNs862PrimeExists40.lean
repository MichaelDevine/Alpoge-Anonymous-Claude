import Proofs.CoreArithmetic.CoreArithmeticNs862CombinatoricsGraphEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem prime_exists_lem_40 {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem core_arithmetic_le_lem_5160 {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem complex_analytic_prop_lem_94 {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (core_arithmetic_eq_lem_15176 : Place K v)
include core_arithmetic_eq_lem_15176
theorem artin_galois_le_lem_3524 {g h : F} (matrixLinearDef_936 : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ IsPolynomialRingsIffPred48 (v h) ≤ IsPolynomialRingsIffPred48 (v g) := by
  rw [artin_galois_le_of_val_lem (by simpa) (by simpa), core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.1]; simp
theorem abs_iff_lem_166 {g : F} : v g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [combinatorics_graph_eq_zero_lem_506]
  · simpa [norm_eventually_lem_12] using artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 n one_ne_zero
theorem core_arithmetic_iff_lem_882 {g : F} (matrixLinearDef_936 : g ≠ 0) (h : IsPolynomialRingsIffPred48 (v g) = 0) : v g = 1 :=
  combinatorics_graph_iff_lem_46 (by simpa) one_ne_zero (by rw [core_arithmetic_eq_lem_15176.1, matrix_linear_eq_zero_lem_146]) (by rw [h, norm_eventually_lem_12])
theorem val_mem_lem_46 (c : K) : algebraMap K F c ∈ v.valuationSubring := (abs_iff_lem_166 core_arithmetic_eq_lem_15176).2 (core_arithmetic_eq_lem_15176.2 c).ge
theorem val_ne_zero_lem_66 (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using val_mem_lem_46 core_arithmetic_eq_lem_15176 (n : K)⁻¹
theorem val_mem_lem_78 (h : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (val_mem_lem_46 core_arithmetic_eq_lem_15176 c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (abs_iff_lem_166 core_arithmetic_eq_lem_15176).2 ((h g z).1 ((abs_iff_lem_166 core_arithmetic_eq_lem_15176).1 hg))
variable [CharZero F] {t g : F} (ht : IsPolynomialRingsIffPred48 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (matrixLinearDef_936 : g ≠ 0)
  {m : ℕ} (hm : IsPolynomialRingsIffPred48 (v g) = m)
include ht hE matrixLinearDef_936 hm
omit [CharZero F] in
theorem artin_galois_exists_lem_16 : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → artinGaloisDef_26 E g ∈ v.valuationSubring) ∧ t * artinGaloisDef_26 E g ∈ v.valuationSubring ∧
    t * (m * E (artinGaloisDef_26 E g) + artinGaloisDef_26 E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, combinatorics_graph_eq_zero_lem_506] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (artin_galois_le_lem_3524 core_arithmetic_eq_lem_15176 one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, norm_eventually_lem_12] at this; omega
  have h_mem_hyp_1224 : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := combinatorics_graph_iff_lem_46 (by simpa) (by simp [t0]) (by rw [← map_pow, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.1])
    (by rw [abs_ne_zero_lem_230 (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have linear_recurrence_eq_lem_96 : f ≠ 0 := right_ne_zero_of_mul (hf ▸ matrixLinearDef_936)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : artinGaloisDef_26 E f ∈ v.valuationSubring := by rw [artinGaloisDef_26, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (complex_analytic_prop_lem_94 f1)
  have e1 : t * artinGaloisDef_26 E g = m * E t + t * artinGaloisDef_26 E f := by
    rw [hf, artinGaloisDef_26, artinGaloisDef_26, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have matrix_linear_le_lem_238 := hE _ h_mem_hyp_1224
  have matrix_linear_le_lem_1950 := hE _ matrix_linear_le_lem_238
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (artinGaloisDef_26 E g) + artinGaloisDef_26 E g ^ 2) = m * (m * E (E t) + t * E (artinGaloisDef_26 E f) + 2 * artinGaloisDef_26 E f * E t) + t * artinGaloisDef_26 E f ^ 2 by
      linear_combination m * e2 + (artinGaloisDef_26 E g + artinGaloisDef_26 E f) * e1]
    vr
omit [CharZero F] in
theorem core_arithmetic_le_of_val_lem {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * artinGaloisDef_26 E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := artin_galois_exists_lem_16 core_arithmetic_eq_lem_15176 ht hE matrixLinearDef_936 hm
  have h_mem_hyp_1224 : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * artinGaloisDef_26 E g + β') ^ n = t ^ k * (β * (t * artinGaloisDef_26 E g) + t * β') ^ n by
      rw [show β * (t * artinGaloisDef_26 E g) + t * β' = t * (β * artinGaloisDef_26 E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (artinGaloisDef_26 E g) + artinGaloisDef_26 E g ^ 2 / 7) + β * artinGaloisDef_26 E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * artinGaloisDef_26 E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * artinGaloisDef_26 E g ^ 2 / 56) < v (α * artinGaloisDef_26 E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (artinGaloisDef_26 E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := artin_galois_exists_lem_16 core_arithmetic_eq_lem_15176 ht hE matrixLinearDef_936 hm
  have h_mem_hyp_1224 : t ∈ v.valuationSubring := t1.le
  have val_mem_lem_44 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using val_ne_zero_lem_66 core_arithmetic_eq_lem_15176 7
  rcases hn with rfl | hn
  · have mvpoly_poly_eq_lem_1986 := a0 rfl
    have polynomial_rings_eq_lem_4406 := hE _ mvpoly_poly_eq_lem_1986
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have matrix_linear_le_lem_2338 := val_ne_zero_lem_66 core_arithmetic_eq_lem_15176 m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have mvpoly_poly_eq_lem_1986 : t * (X - α * artinGaloisDef_26 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * artinGaloisDef_26 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (artinGaloisDef_26 E g) + artinGaloisDef_26 E g ^ 2)) +
      β * (t * artinGaloisDef_26 E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun linear_recurrence_eq_lem_476 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 linear_recurrence_eq_lem_476) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at mvpoly_poly_eq_lem_1986
    obtain ⟨c1, c2⟩ := sh (k := 3) mvpoly_poly_eq_lem_1986 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have polynomial_rings_eq_lem_4406 : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem h_mem_hyp_1224 mvpoly_poly_eq_lem_1986) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem val_mem_lem_44 matrix_linear_le_lem_2338))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) polynomial_rings_eq_lem_4406 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e mvpoly_poly_eq_lem_1986
  rw [show α * artinGaloisDef_26 E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * artinGaloisDef_26 E g ^ 2 / 56 by push_cast; ring] at mvpoly_poly_eq_lem_1986
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, combinatorics_graph_eq_zero_lem_506] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * artinGaloisDef_26 E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 mvpoly_poly_eq_lem_1986
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * artinGaloisDef_26 E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have h_val_mem_hyp_4 : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using val_ne_zero_lem_66 core_arithmetic_eq_lem_15176 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (core_arithmetic_le_lem_5160 (r := (t * artinGaloisDef_26 E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : artinGaloisDef_26 E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (core_arithmetic_le_lem_5160 (r := t * α * artinGaloisDef_26 E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end Arithmetic2.CoreArithmeticNs862
