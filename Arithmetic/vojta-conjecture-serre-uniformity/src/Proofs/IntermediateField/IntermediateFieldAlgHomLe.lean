module
public import Proofs.IntermediateField.IntermediateFieldAlgHom8
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq3

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_le_lem_9398 (P : aux_sym_360 k F) : P.1 P.u ≤ 1 := by
  rw [P.exp_ne_zero_lem_2.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem alg_hom_eq_lem_358 (P : aux_sym_360 k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.aux_sym_4299 (by simp)

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_le_lem_785 (P : aux_sym_360 k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.exp_ne_zero_lem_2
  have hpos := (P.aux_lem_281 hy0).2 hy
  rw [← P.aux_lem_29087, div_eq_mul_inv, ← zpow_neg_one,
    P.aux_lem_136 hy0 (zpow_ne_zero _ hu.2.2), P.aux_eq_lem_11419, hu.2.1]
  omega

private theorem aux_le_lem_7498 (P : aux_sym_360 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (algHomDef_20 P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact aux_le_lem_785 P (P.aux_lem_12156 ih)

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_8312 (P : aux_sym_360 k F) (g : F) (a b : ℕ) :
    algHomDef_20 P g (a + b) = algHomDef_20 P (algHomDef_20 P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [algHomDef_20, ih]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_zero_lem_649 (P : aux_sym_360 k F) (n : ℕ) : algHomDef_20 P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algHomDef_20 P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, alg_hom_eq_lem_358]
    simp

private theorem aux_eq_lem_13570 (P : aux_sym_360 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    algHomDef_20 P (r * P.u) (n + 1) = algHomDef_20 P r n := by
  have hu := P.exp_ne_zero_lem_2
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : algHomDef_20 P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.aux_iff_lem_914 hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, aux_eq_lem_8312, h1]

private theorem aux_eq_lem_1078 (P : aux_sym_360 k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : algHomDef_20 P (a + b) n = algHomDef_20 P a n + algHomDef_20 P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algHomDef_20 P (a + b) n - _) / P.u =
      (algHomDef_20 P a n - _) / P.u + (algHomDef_20 P b n - _) / P.u
    rw [ih, P.aux_sym_3258 (aux_le_lem_7498 P ha n) (aux_le_lem_7498 P hb n),
      map_add]
    ring

private theorem alg_hom_eq_lem_266 (P : aux_sym_360 k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    algHomDef_20 P (algebraMap k F c * a) n = algebraMap k F c * algHomDef_20 P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algHomDef_20 P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((algHomDef_20 P a n - _) / P.u)
    rw [ih, P.aux_sym_3137 (alg_hom_le_lem_19 P c) (aux_le_lem_7498 P ha n), alg_hom_eq_lem_358,
      map_mul]
    ring

private theorem aux_eq_lem_8417 (P : aux_sym_360 k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    algHomDef_20 P (g * P.u ^ (N + j + 1)) (N + j) = algHomDef_20 P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (aux_le_lem_9398 P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, aux_eq_lem_13570 P hreg, ih]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_le_lem_966 (P : aux_sym_360 k F) (g : F) :
    P.1 (g * P.u ^ ((-P.aux_sym_61 g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.exp_ne_zero_lem_2
  rw [← P.aux_lem_29087, P.aux_lem_136 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.aux_eq_lem_11419,
    hu.2.1]
  omega

private theorem aux_eq_lem_15718 (P : aux_sym_360 k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    auxDef_6788 P g = P.ev (algHomDef_20 P (g * P.u ^ (M + 1)) M) := by
  have h0 := aux_le_lem_966 P g
  change P.ev (algHomDef_20 P (g * P.u ^ ((-P.aux_sym_61 g).toNat + 1)) ((-P.aux_sym_61 g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.aux_sym_61 g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, aux_eq_lem_8417 P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, aux_eq_lem_8417 P h0 j]

private theorem aux_eq_zero_lem_184 (P : aux_sym_360 k F) {g : F} (hg : P.1 g ≤ 1) :
    auxDef_6788 P g = 0 := by
  have hu := P.exp_ne_zero_lem_2
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [aux_eq_lem_15718 P hlt.le]
  exact (P.aux_iff_lem_914 hlt.le).2 hlt

theorem aux_eq_lem_8275 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) (h h' : F) :
    aux_sym_269 k x P (h + h') = aux_sym_269 k x P h + aux_sym_269 k x P h' := by
  set D := aux_sym_1376 k P.u x
  set M := max (-P.aux_sym_61 (h * D)).toNat (-P.aux_sym_61 (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := aux_le_lem_966 P (h * D)
    rw [show M + 1 = (-P.aux_sym_61 (h * D)).toNat + 1 + (M - (-P.aux_sym_61 (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (aux_le_lem_9398 P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := aux_le_lem_966 P (h' * D)
    rw [show M + 1 = (-P.aux_sym_61 (h' * D)).toNat + 1 + (M - (-P.aux_sym_61 (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (aux_le_lem_9398 P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change auxDef_6788 P ((h + h') * D) = auxDef_6788 P (h * D) + auxDef_6788 P (h' * D)
  rw [aux_eq_lem_15718 P h1, aux_eq_lem_15718 P h2, aux_eq_lem_15718 P h3, e,
    aux_eq_lem_1078 P h1 h2, P.aux_sym_3258 (aux_le_lem_7498 P h1 M)
      (aux_le_lem_7498 P h2 M)]


theorem aux_eq_lem_9274 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) (a : k) (h : F) :
    aux_sym_269 k x P (algebraMap k F a * h) = a * aux_sym_269 k x P h := by
  set D := aux_sym_1376 k P.u x
  set M := (-P.aux_sym_61 (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := aux_le_lem_966 P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (alg_hom_le_lem_19 P a) h1
  change auxDef_6788 P (algebraMap k F a * h * D) = a * auxDef_6788 P (h * D)
  rw [aux_eq_lem_15718 P h1, aux_eq_lem_15718 P h2, e, alg_hom_eq_lem_266 P a h1,
    P.aux_sym_3137 (alg_hom_le_lem_19 P a) (aux_le_lem_7498 P h1 M), alg_hom_eq_lem_358]


theorem aux_eq_zero_lem_1551 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) {h : F}
    (hh : P.1 (h * aux_sym_1376 k P.u x) ≤ 1) : aux_sym_269 k x P h = 0 := by
  exact aux_eq_zero_lem_184 P hh


theorem aux_eq_lem_1886 (P : aux_sym_360 k F) (n : ℤ) :
    aux_sym_269 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.exp_ne_zero_lem_2
  change auxDef_6788 P (P.u ^ n * aux_sym_1376 k P.u P.u) = _
  rw [aux_eq_lem_14274 (aux_lem_28459 P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have aux_sym_8036 : n ≠ -1 := by omega
    simp only [aux_sym_8036, ↓reduceIte]
    apply aux_eq_zero_lem_184
    rw [← P.aux_lem_29087, P.aux_eq_lem_11419,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [aux_eq_lem_15718 (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), alg_hom_eq_lem_358]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have aux_sym_8036 : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [aux_sym_8036, ↓reduceIte]
  rw [aux_eq_lem_15718 (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    aux_eq_lem_8312]
  have h1 : algHomDef_20 P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), alg_hom_eq_lem_358, sub_self, zero_div]
  rw [h1, aux_eq_zero_lem_649, ← map_zero (algebraMap k F), alg_hom_eq_lem_358]

end AuxNs4718
