import Proofs.Matrix.MatrixTraceSubmodule21
import Proofs.Matrix.MatrixDetSubmodule40

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_2281 (aux_sym_280)
open aux_sym_2281.B (aux_sym_3178 aux_sym_10856 aux_eq_lem_9621 aux_injective_lem_357 aux_eq_lem_9753 aux_lem_13279 aux_lem_23420 aux_eq_lem_799 aux_eq_lem_15426)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_822 toR matrixDef_73 aux_sym_2941 aux_lem_18853 aux_lem_29848)
open aux_sym_3620 (aux_sym_6058 E Le)
open aux_sym_3620.U.AuxNs4059 (φ aux_iff_lem_1124 aux_lem_20922 aux_eq_lem_14455 aux_injective_lem_321 aux_mem_lem_1202 aux_eq_lem_10365 e2)
variable {D : AuxStruct54} {g m R : ℕ} (c : aux_sym_280 D.L D.y₀ g m) {x y v : aux_sym_3583 D.n ℝ} {σ : aux_sym_3628 g}

theorem aux_sym_4646 {e : aux_sym_5046 D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ aux_sym_8060 D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := aux_sym_10142 hx
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_10142 hy
    have ha := h x
    have hb := h y
    have t := aux_eq_lem_4474 h
    rw [aux_sym_8060, Set.mem_setOf, aux_sym_5935, aux_eq_lem_5204 h, aux_eq_lem_5204 h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, aux_sym_9261 D.L ℝ = κ at *
    have m : ∀ a b a' b' : aux_sym_5046 D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, aux_sym_8407, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := aux_sym_6691.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : aux_sym_5046 D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ aux_sym_6691.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (aux_eq_lem_12938 hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem aux_sym_138 (hy : y ∈ D.X) (o : c.aux_sym_9773 σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : aux_sym_165 c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, aux_sym_3081⟩ := aux_lem_14089 _ D.L y (aux_sym_10142 hy) v ((aux_lem_31058 D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (aux_sym_165 c ℝ).mulVecLin (a • LinearMap.id),
      Lie.aux_sym_1028 D.L ℝ z x ∈ LinearMap.eqLocus (aux_sym_165 c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : aux_sym_165 c ℝ *ᵥ x = a • x) =>
    show aux_sym_165 c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, aux_eq_lem_10978, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace aux_sym_3081 : aux_sym_165 c ℝ *ᵥ u i = a • u i := aux_sym_3081 _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, aux_sym_8753⟩ := f.pos i
  generalize u i = w at aux_sym_3081 u0 u1 aux_sym_8753
  have j := ((aux_lem_18853 g).1 _ o.1.1).1
  have h1 := aux_sym_2281.U.aux_sym_5344 aux_lem_18853 o w
  have h2 := aux_eq_lem_9753 c y w
  have k := congrArg (aux_sym_3178 ℝ c) aux_sym_8753
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from aux_iff_lem_679.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_9621, aux_eq_lem_9621 c w (_ *ᵥ y), aux_eq_lem_10312, map_neg] at k
  rw [← o.2] at h2
  have aux_sym_5420 : aux_sym_3178 ℝ c w * aux_sym_822 σ = -(aux_sym_822 σ * aux_sym_3178 ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * aux_sym_3178 ℝ c w * aux_sym_822 σ - aux_sym_822 σ * h1
  rw [show aux_sym_3178 ℝ c (ad D.L ℝ y *ᵥ w) = -(aux_sym_3178 ℝ c w * aux_sym_822 σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (aux_sym_5420 - h2), neg_neg] at k
  have aux_sym_6212 : (4 : ℝ) • aux_sym_3178 ℝ c w ^ 3 = aux_sym_3178 ℝ c w := by
    generalize aux_sym_822 σ = J, aux_sym_3178 ℝ c w = A at k j aux_sym_5420
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * aux_sym_5420) - A * aux_sym_5420 * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => aux_injective_lem_357 c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, aux_eq_lem_9621]
    generalize aux_sym_3178 ℝ c w = A, aux_sym_3178 ℝ c x = X at aux_sym_6212
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * aux_sym_6212 * X - aux_sym_6212 * X - (5 : ℝ) • (A * aux_sym_6212 * X * A) - (10 : ℝ) • (A * A * X * aux_sym_6212) +
      (10 : ℝ) • (aux_sym_6212 * X * A * A) + (5 : ℝ) • (A * X * aux_sym_6212 * A) - X * aux_sym_6212 * A * A + X * aux_sym_6212))
  have t0 := aux_eq_lem_12492 c w w
  rw [← aux_eq_lem_11670, ← mulVec_mulVec, aux_sym_3081, mulVec_smul, dotProduct_smul, trace_eq_lem_82, smul_eq_mul] at t0
  have aux_sym_2105 : aux_sym_3178 ℝ c w ≠ 0 := fun z => u0 (aux_injective_lem_357 c (z.trans (map_zero _).symm))
  generalize aux_sym_3178 ℝ c w = A, ad D.L ℝ w = B at aux_sym_6212 β t0 aux_sym_2105
  have t1 := aux_sym_2281.MatrixDetNs56.trace_lem_5 (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (aux_sym_6212 * A))
  have t2 := aux_sym_2281.MatrixDetNs56.trace_lem_5 (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have aux_sym_9222 := aux_sym_2281.MatrixDetNs56.trace_lem_5 (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have aux_sym_6612 : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => aux_sym_2105 (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← aux_sym_6212, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have aux_sym_1252 := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 aux_sym_9222 r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + aux_sym_9222)
  have aux_sym_5270 : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 aux_sym_6612))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 aux_sym_5270), by omega, eq_div_of_mul_eq aux_sym_5270 q⟩

theorem aux_sym_3763 {n : ℕ} {Q T G : aux_sym_5046 n ℝ} (C : aux_sym_6941 Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.aux_eq_lem_14386 ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.aux_sym_1688 ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem aux_lem_5426 {n : ℕ} {A B : aux_sym_5046 n ℚ} (h : aux_sym_4062 A = aux_sym_4062 B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem aux_sym_425 (lin : aux_sym_556) (on : aux_sym_2281.auxDef_3747) (n : aux_sym_7087 D R) (s : auxDef_11244 c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → aux_sym_5046 D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, aux_sym_4062 (ε i) * aux_sym_4062 (ε i) = aux_sym_4062 (ε i) ∧ (∀ x, aux_sym_4062 (ε i) * ad D.L ℝ x = ad D.L ℝ x * aux_sym_4062 (ε i)) ∧ ∀ a b, aux_sym_4554 (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, aux_sym_165 c ℝ *ᵥ aux_sym_4062 (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.aux_decl_256 s.1) (.aux_decl_256 s.1)
  have aux_sym_9368 : Le 1 R (5 * D.n) := .mul .aux_sym_373 (.aux_decl_256 n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : aux_sym_5046 D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ AuxNs643 10 (E 4 R) e ∧
      ∀ y (C : aux_sym_6941 (aux_sym_9137 D.L y) (aux_sym_165 c ℝ)), aux_sym_4062 e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, aux_sym_7635, aux_sym_5270, aux_sym_5336, e⟩ := (aux_sym_1492 a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 aux_sym_7635
    have ν : AuxNs643 13 (E 2 R) (aux_sym_165 c ℚ - a • 1) := (aux_lem_5120 lin n s).aux_sym_60 (AuxNs643.smul (.aux_decl_256 (aux_iff_lem_1300.2 ⟨i, k, Nat.le_add_right_of_le aux_sym_7635, aux_sym_5270,
      Nat.le_add_left_of_le aux_sym_5336, by simpa using e⟩) (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 b (x1.add aux_sym_9368).mono))) .aux_sym_62)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (aux_sym_3620.aux_sym_8093 3 l) (aux_sym_3620.aux_sym_8093 3 l) fun x y => (ν.mul (b.E 2) (aux_sym_3620.aux_sym_8093 2 l) ν x y).aux_sym_302 b
    have ν' : AuxNs643 0 (E 4 R) (aux_sym_165 c ℚ - a • 1) := fun x y => .aux_decl_256 ((ν x y).aux_sym_302 b) (aux_sym_3620.up le_rfl)
    have aux_sym_3731 : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [aux_sym_3620.aux_eq_lem_9873] at g2
    refine ⟨μ * k, 1 - (aux_sym_165 c ℚ - a • 1) * G * (aux_sym_165 c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) aux_sym_5336,
      by simp only [hμ, e]; push_cast; field_simp, AuxNs643.aux_sym_62.aux_sym_60 ((ν'.mul (b.E 4) (aux_sym_3620.aux_sym_8093 4 l) fun x y => .aux_decl_256 (g2 x y) le_rfl).mul (b.E 4)
        (aux_sym_3620.aux_sym_8093 4 l) ν'.mono), fun y C => ?_⟩
    have r : aux_sym_4062 (aux_sym_165 c ℚ - a • 1) = aux_sym_165 c ℝ - (a : ℝ) • 1 := by
      rw [← aux_eq_lem_678]
      ext i j
      simp only [aux_sym_4062, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg aux_sym_4062 g1
    simp only [aux_eq_lem_15563, r] at g1
    rw [← aux_sym_3763 C g1, ← r, ← aux_eq_lem_15563, ← aux_eq_lem_15563, ← aux_eq_lem_4667]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e aux_sym_3731 μ1 μ2 e1 e2 using this
  have e0 : aux_sym_4062 (1 - ∑ a, e a) = 1 - ∑ a, aux_sym_4062 (e a) := by
    rw [← aux_eq_lem_4667]; ext; simp only [aux_sym_4062, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have aux_sym_3081 := fun y (hy : y ∈ D.X) => aux_nonempty_lem_25 (aux_lem_13689 (aux_sym_10142 hy)) (aux_eq_lem_1321 c y)
  obtain ⟨C⟩ := aux_sym_3081 _ aux_sym_10665.P.aux_sym_4150
  have aux_sym_2758 : ∀ a a', aux_sym_4062 (e a) * aux_sym_4062 (e a') = if a = a' then aux_sym_4062 (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.aux_eq_lem_14386 (C.aux_eq_lem_5794 _ v)]
    · rw [C.aux_sym_1688 (C.aux_eq_lem_5794 _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have aux_sym_10896 : ∀ a x, aux_sym_4062 (e a) * ad D.L ℝ x = ad D.L ℝ x * aux_sym_4062 (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.aux_sym_8248 C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, aux_eq_lem_10978, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have aux_sym_8218 : Le 2 R (Fintype.card Q) := (x1.mul aux_sym_9368).aux_sym_224 (by simpa using aux_sym_1323)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, aux_sym_3620.aux_sym_10407 b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    aux_sym_3620.aux_sym_10407 b x1.aux_lem_357.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.aux_sym_39 aux_sym_8218.mono fun a _ => ((x1.aux_lem_357.mul aux_sym_9368.mono).aux_sym_224 (μ1 a)).mono) .aux_sym_373
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (AuxNs643.aux_sym_62.aux_sym_60 (AuxNs643.aux_sym_39 (b.E 4) (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 b aux_sym_8218.mono)) e1) x y).aux_sym_302 b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, aux_sym_2758]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, aux_sym_10896, one_mul, mul_one]
    · exact ⟨(aux_sym_2758 _ _).trans (if_pos rfl), aux_sym_10896 _, fun x y => (e1 _ x y).aux_sym_302 b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, aux_sym_3731 a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := aux_sym_3081 y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have aux_sym_6589 : ∑ a, aux_sym_4062 (e a) *ᵥ v = v := by
    rw [← C.sum_eq_lem_80 v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, aux_sym_7635, aux_sym_5270, aux_sym_5336, r⟩ := aux_sym_138 c hy o (C.aux_sym_472 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨aux_sym_165 c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_10978]⟩) _ v p) z (C.aux_eq_lem_5794 a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (aux_sym_1492 _).2 ⟨i, k, i0, aux_sym_7635, aux_sym_5270, aux_sym_5336, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.aux_sym_1688 (C.aux_eq_lem_5794 _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.aux_eq_lem_14386 (C.aux_eq_lem_5794 _ v)]
  rw [π.sum_comp fun o => aux_sym_165 c ℝ *ᵥ aux_sym_4062 (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, aux_sym_6589, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← aux_sym_6589, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.aux_eq_lem_5794, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem trace_sum_eq_lem_3 {j : ℕ} (A : Fin j → AuxNs196 g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem AuxNs643.φ {j k : ℕ} {A : Fin j → AuxNs196 g ℚ} (h : ∀ i, AuxNs643 k R (A i)) : AuxNs643 k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [aux_eq_lem_14455]
  exact aux_sym_3383.aux_lem_591 _ (h i p q)

theorem aux_lem_81 (on : aux_sym_2281.auxDef_3747) : auxDef_7917 := fun lin aux_sym_5615 D g m c R n s => by
  obtain ⟨j, aux_sym_7167, ε, q, q0, aux_sym_1323, h1, h2, h3⟩ := aux_sym_425 lin on n s
  obtain ⟨y, u, ⟨hy, u1, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_5615 D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 aux_sym_8753
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (aux_sym_4646 (h1 i).1 (h1 i).2.1 aux_sym_10665.P.aux_sym_4150 hy)
  have b := n.1
  have l := aux_sym_3620.aux_sym_8093 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have aux_sym_7635 : ∀ i, ε i * ε i = ε i := fun i => aux_lem_5426 (by rw [aux_eq_lem_15563, (h1 i).1])
  have aux_sym_4725 : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => aux_lem_5426 (by rw [aux_eq_lem_15563, aux_eq_lem_15563, ← aux_eq_lem_11692, (h1 i).2.1])
  have aux_sym_1028 : ∀ (e e' : aux_sym_5046 D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [aux_eq_lem_5204 p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have aux_sym_5959 : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, aux_sym_4725, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, aux_sym_838⟩ : ∃ (P : Fin (m + D.n) → aux_sym_3583 D.n ℚ) (W : Fin (m + D.n) → aux_sym_3583 m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, aux_sym_3383 0 (E 5 R) (P k i)) ∧ ∀ i, aux_sym_3383 0 (E 5 R) (W k i)) ∧
      ∃ t : aux_sym_3583 (m + D.n) ℝ, ∑ k, t k • aux_sym_8218 (P k) = (2 : ℝ) • y ∧ ∑ k, t k • aux_sym_8218 (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [aux_eq_zero_lem_1359, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .aux_lem_591 False .aux_sym_62, fun _ => .aux_lem_591 _ .aux_sym_62⟩, ⟨fun i => .aux_decl_256 (aux_sym_10939 k i) le_rfl, fun _ => .aux_lem_591 False .aux_sym_62⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, aux_sym_8218, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, aux_sym_8218, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := aux_sym_838
  have sp : ∀ x w, aux_sym_2941 (aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w) := fun x w => aux_sym_2281.B.aux_lem_26047 c aux_lem_29848 _ ((aux_sym_2281.B.aux_iff_lem_1141 c _).2 ⟨x, w, rfl⟩)
  have aux_sym_10448 : ∀ x : aux_sym_3583 D.n ℚ, ∑ k, x k • φ ℚ (fun i => aux_sym_3178 ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => aux_sym_3178 ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : aux_sym_3583 D.n ℝ, ∑ k, x k • (φ ℚ fun i => aux_sym_3178 ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => aux_sym_3178 ℝ c (aux_sym_4062 (ε i) *ᵥ x) := fun x => by
    simp only [aux_lem_20922 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (aux_sym_3178 ℚ c z).map Rat.cast = aux_sym_3178 ℝ c (aux_sym_8218 z) from aux_eq_lem_799 c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [aux_sym_8218, aux_sym_4062, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → aux_sym_3583 D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => aux_sym_3178 ℚ c (A i) + aux_sym_10856 ℚ c w) *
      φ ℚ (fun i => aux_sym_3178 ℚ c (B i) + aux_sym_10856 ℚ c w') = φ ℚ (fun i => aux_sym_3178 ℚ c (B i) + aux_sym_10856 ℚ c w') * φ ℚ fun i => aux_sym_3178 ℚ c (A i) + aux_sym_10856 ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((aux_sym_2281.B.aux_eq_lem_2687 c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → AuxNs196 g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, aux_sym_3383 k (E 5 R) (x i)) →
      (∀ i a b, aux_sym_4554 R (A i a b)) → AuxNs643 (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    AuxNs643.aux_sym_39 (b.E 5) l fun i => AuxNs643.smul (p i) fun _ _ => .aux_decl_256 (p' i _ _) (aux_sym_3620.aux_le_lem_6896 _ _)
  have he : ∀ i, AuxNs643 0 (E 5 R) (ε i) := fun i x y => .aux_decl_256 ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => aux_sym_3178 ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => aux_sym_3178 ℚ c ((1 - ε i) *ᵥ P k) + aux_sym_10856 ℚ c (W k), t, aux_sym_3620.U.aux_sym_3452 τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => aux_injective_lem_357 c ((congrFun (aux_injective_lem_321 _ ((aux_sym_10448 x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (aux_iff_lem_1124 _).2 fun i => by simpa using sp _ 0, fun k => (aux_iff_lem_1124 _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [aux_sym_1028 _ _ _ _ (aux_sym_5959 i) (aux_sym_4725 i), sub_mul, one_mul, aux_sym_7635, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [aux_sym_1028 _ _ _ _ (aux_sym_5959 i) (aux_sym_5959 i), p1, mulVec_zero]⟩,
    aux_mem_lem_1202 fun i => (hτ i).1.1, (((aux_lem_18853 _).1 _ (aux_mem_lem_1202 fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, aux_sym_3620.up aux_sym_1323,
    ⟨aux_sym_3620.up (aux_sym_3620.aux_sym_302 b (.mul (.aux_decl_256 aux_sym_7167) (.aux_decl_256 (aux_sym_3620.aux_sym_8093 1 s.1)))), aux_sym_3620.up (aux_sym_3620.aux_sym_10407 b (.add (.aux_decl_256 s.2.1) (.aux_decl_256 n.2.1.1))),
      fun k x y => aux_lem_31587 ((AuxNs643.φ (fun i => hs l (fun x => aux_sym_3383.aux_sym_39 (b.E 5) (.aux_decl_256 l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .aux_lem_591 _ .aux_sym_62)) s.2.2.1) x y).aux_sym_302 b) (aux_sym_3620.up le_rfl),
      fun k x y => aux_lem_31587 ((AuxNs643.φ (fun i => (hs l (fun x => aux_sym_3383.aux_sym_39 (b.E 5) (.aux_decl_256 l) fun z => (AuxNs643.aux_sym_62.aux_sym_60 (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (aux_sym_3620.aux_sym_8093 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).aux_sym_302 b) (aux_sym_3620.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [aux_sym_10448 fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (aux_eq_lem_9621 c _ _).symm.trans (congrArg _ ?_))
    rw [aux_sym_1028 _ _ _ _ (aux_sym_4725 i) (aux_sym_4725 i), aux_sym_7635, aux_eq_lem_15803, aux_sym_5248, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [aux_eq_lem_10365 fun i => (hτ i).1.1, sr]
    simp only [aux_lem_20922 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : aux_sym_4062 (1 - ε i) = 1 - aux_sym_4062 (ε i) := aux_eq_lem_4667 ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, aux_sym_2281.B.aux_eq_lem_5116, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (aux_sym_3178 ℚ c z + aux_sym_10856 ℚ c w).map Rat.cast =
      aux_sym_3178 ℝ c (aux_sym_8218 z) + aux_sym_10856 ℝ c (aux_sym_8218 w) from fun z w => (aux_sym_2281.B.aux_eq_lem_1742 _ _).trans (congrArg₂ (· + ·) (aux_eq_lem_799 c z) (aux_eq_lem_15426 c w)), smul_add,
      Finset.sum_add_distrib, ← eq_of_matrix_lem_481, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [aux_sym_2281.aux_sym_280.aux_sym_7793, sr, sq, ← map_mul, trace_sum_eq_lem_3, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : aux_sym_4062 (ε i) *ᵥ aux_sym_165 c ℝ *ᵥ aux_sym_4062 (ε i) *ᵥ v = aux_sym_165 c ℝ *ᵥ aux_sym_4062 (ε i) *ᵥ v := aux_injective_lem_139 D.mem (by
      rw [aux_eq_lem_5204 (h1 i).2.1, (h1 i).2.1, aux_eq_lem_5204 (aux_eq_lem_10978 c), aux_eq_lem_5204 (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← aux_eq_lem_12492, ← aux_eq_lem_11670, ← mulVec_mulVec, ← vecMul_transpose (aux_sym_4062 (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (aux_sym_9261 D.L ℝ), aux_eq_lem_4474 (h1 i).2.1, ← mulVec_mulVec, e]

end aux_sym_4729.B
