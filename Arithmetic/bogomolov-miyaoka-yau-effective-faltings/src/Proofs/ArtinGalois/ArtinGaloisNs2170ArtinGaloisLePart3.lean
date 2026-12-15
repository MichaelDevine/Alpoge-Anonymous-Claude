module
public import Proofs.ArtinGalois.ArtinGaloisNs2170Abs48
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart8

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_le_lem_3282 (P : CoreArithmeticNs226 k F) : P.1 P.u ≤ 1 := by
  rw [P.artin_galois_ne_zero_lem_570.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_le_lem_3252 (P : CoreArithmeticNs226 k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.mvpoly_poly_eq_lem_994 (by simp)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_le_lem_246 (P : CoreArithmeticNs226 k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.artin_galois_ne_zero_lem_570
  have hpos := (P.val_lt_lem_2 hy0).2 hy
  rw [← P.val_eq_zero_lem_16, div_eq_mul_inv, ← zpow_neg_one,
    P.artin_galois_ne_zero_lem_4 hy0 (zpow_ne_zero _ hu.2.2), P.artin_galois_eq_zero_lem_668, hu.2.1]
  omega

private theorem artin_galois_le_lem_2664 (P : CoreArithmeticNs226 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (absDef_48 P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact artin_galois_le_lem_246 P (P.schemes_curves_le_lem_178 ih)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_5194 (P : CoreArithmeticNs226 k F) (g : F) (a b : ℕ) :
    absDef_48 P g (a + b) = absDef_48 P (absDef_48 P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [absDef_48, ih]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem abs_eq_zero_lem_128 (P : CoreArithmeticNs226 k F) (n : ℕ) : absDef_48 P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absDef_48 P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, artin_galois_le_lem_3252]
    simp

private theorem artin_galois_eq_lem_8646 (P : CoreArithmeticNs226 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    absDef_48 P (r * P.u) (n + 1) = absDef_48 P r n := by
  have hu := P.artin_galois_ne_zero_lem_570
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : absDef_48 P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.artin_galois_iff_lem_356 hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, artin_galois_eq_lem_5194, h1]

private theorem artin_galois_eq_lem_620 (P : CoreArithmeticNs226 k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : absDef_48 P (a + b) n = absDef_48 P a n + absDef_48 P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absDef_48 P (a + b) n - _) / P.u =
      (absDef_48 P a n - _) / P.u + (absDef_48 P b n - _) / P.u
    rw [ih, P.matrix_linear_eq_lem_3936 (artin_galois_le_lem_2664 P ha n) (artin_galois_le_lem_2664 P hb n),
      map_add]
    ring

private theorem artin_galois_eq_lem_6972 (P : CoreArithmeticNs226 k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    absDef_48 P (algebraMap k F c * a) n = algebraMap k F c * absDef_48 P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (absDef_48 P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((absDef_48 P a n - _) / P.u)
    rw [ih, P.matrix_linear_prop_lem_644 (abs_le_lem_1042 P c) (artin_galois_le_lem_2664 P ha n), artin_galois_le_lem_3252,
      map_mul]
    ring

private theorem artin_galois_eq_lem_5270 (P : CoreArithmeticNs226 k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    absDef_48 P (g * P.u ^ (N + j + 1)) (N + j) = absDef_48 P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (artin_galois_le_lem_3282 P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, artin_galois_eq_lem_8646 P hreg, ih]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_le_lem_312 (P : CoreArithmeticNs226 k F) (g : F) :
    P.1 (g * P.u ^ ((-P.nat_deg_exists_lem g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.artin_galois_ne_zero_lem_570
  rw [← P.val_eq_zero_lem_16, P.artin_galois_ne_zero_lem_4 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.artin_galois_eq_zero_lem_668,
    hu.2.1]
  omega

private theorem artin_galois_eq_lem_9974 (P : CoreArithmeticNs226 k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    artinGaloisDef_790 P g = P.ev (absDef_48 P (g * P.u ^ (M + 1)) M) := by
  have h0 := artin_galois_le_lem_312 P g
  change P.ev (absDef_48 P (g * P.u ^ ((-P.nat_deg_exists_lem g).toNat + 1)) ((-P.nat_deg_exists_lem g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.nat_deg_exists_lem g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, artin_galois_eq_lem_5270 P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, artin_galois_eq_lem_5270 P h0 j]

private theorem artin_galois_eq_zero_lem_58 (P : CoreArithmeticNs226 k F) {g : F} (hg : P.1 g ≤ 1) :
    artinGaloisDef_790 P g = 0 := by
  have hu := P.artin_galois_ne_zero_lem_570
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [artin_galois_eq_lem_9974 P hlt.le]
  exact (P.artin_galois_iff_lem_356 hlt.le).2 hlt

theorem polynomial_rings_eq_lem_3710 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) (h h' : F) :
    combinatoricsGraphDef_30 k x P (h + h') = combinatoricsGraphDef_30 k x P h + combinatoricsGraphDef_30 k x P h' := by
  set D := matrixLinearDef_196 k P.u x
  set M := max (-P.nat_deg_exists_lem (h * D)).toNat (-P.nat_deg_exists_lem (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := artin_galois_le_lem_312 P (h * D)
    rw [show M + 1 = (-P.nat_deg_exists_lem (h * D)).toNat + 1 + (M - (-P.nat_deg_exists_lem (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (artin_galois_le_lem_3282 P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := artin_galois_le_lem_312 P (h' * D)
    rw [show M + 1 = (-P.nat_deg_exists_lem (h' * D)).toNat + 1 + (M - (-P.nat_deg_exists_lem (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (artin_galois_le_lem_3282 P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change artinGaloisDef_790 P ((h + h') * D) = artinGaloisDef_790 P (h * D) + artinGaloisDef_790 P (h' * D)
  rw [artin_galois_eq_lem_9974 P h1, artin_galois_eq_lem_9974 P h2, artin_galois_eq_lem_9974 P h3, e,
    artin_galois_eq_lem_620 P h1 h2, P.matrix_linear_eq_lem_3936 (artin_galois_le_lem_2664 P h1 M)
      (artin_galois_le_lem_2664 P h2 M)]


theorem artin_galois_mem_lem_782 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) (a : k) (h : F) :
    combinatoricsGraphDef_30 k x P (algebraMap k F a * h) = a * combinatoricsGraphDef_30 k x P h := by
  set D := matrixLinearDef_196 k P.u x
  set M := (-P.nat_deg_exists_lem (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := artin_galois_le_lem_312 P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (abs_le_lem_1042 P a) h1
  change artinGaloisDef_790 P (algebraMap k F a * h * D) = a * artinGaloisDef_790 P (h * D)
  rw [artin_galois_eq_lem_9974 P h1, artin_galois_eq_lem_9974 P h2, e, artin_galois_eq_lem_6972 P a h1,
    P.matrix_linear_prop_lem_644 (abs_le_lem_1042 P a) (artin_galois_le_lem_2664 P h1 M), artin_galois_le_lem_3252]


theorem artin_galois_eq_zero_lem_690 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) {h : F}
    (hh : P.1 (h * matrixLinearDef_196 k P.u x) ≤ 1) : combinatoricsGraphDef_30 k x P h = 0 := by
  exact artin_galois_eq_zero_lem_58 P hh


theorem artin_galois_eq_lem_1112 (P : CoreArithmeticNs226 k F) (n : ℤ) :
    combinatoricsGraphDef_30 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.artin_galois_ne_zero_lem_570
  change artinGaloisDef_790 P (P.u ^ n * matrixLinearDef_196 k P.u P.u) = _
  rw [artin_galois_eq_lem_9070 (artin_galois_exists_lem_894 P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have coeff_ne_zero_of_val_lem : n ≠ -1 := by omega
    simp only [coeff_ne_zero_of_val_lem, ↓reduceIte]
    apply artin_galois_eq_zero_lem_58
    rw [← P.val_eq_zero_lem_16, P.artin_galois_eq_zero_lem_668,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [artin_galois_eq_lem_9974 (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), artin_galois_le_lem_3252]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have coeff_ne_zero_of_val_lem : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [coeff_ne_zero_of_val_lem, ↓reduceIte]
  rw [artin_galois_eq_lem_9974 (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    artin_galois_eq_lem_5194]
  have h1 : absDef_48 P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), artin_galois_le_lem_3252, sub_self, zero_div]
  rw [h1, abs_eq_zero_lem_128, ← map_zero (algebraMap k F), artin_galois_le_lem_3252]

end ArtinGaloisNs2170
