import Proofs.Matrix.MatrixRingHomComplex6

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_6397

theorem eq_of_matrix_zmod_lem_23 {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have aux_sym_7858 := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at aux_sym_7858
  exact ⟨m, hm, aux_sym_7858⟩

def aux_sym_9860 (K : ℕ) (h : AuxNs196 g ℤ) : Prop := AuxNs1940 K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def aux_sym_1951 (K : ℕ) (v : aux_decl_822 g ℤ) (h : AuxNs196 g ℤ) : Prop :=
  ∀ A B, AuxNs1940 K (h * A) (B * h) → AuxNs1940 K (h * aux_sym_387 v A) (aux_sym_387 v B * h)

theorem aux_eq_lem_1393 {K : ℕ} {h : AuxNs196 g ℤ} (s : aux_sym_9860 K h) : ∃ h', aux_sym_3555 K h' * aux_sym_3555 K h = 1 ∧ aux_sym_3555 K h * aux_sym_3555 K h' = 1 := by
  have : aux_sym_3555 K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * aux_sym_3555 K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, aux_sym_918.aux_sym_4059.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem aux_lem_19458 {K : ℕ} {h : AuxNs196 g ℤ} (s : aux_sym_9860 K h) (n : ℕ) : aux_sym_9860 K (h ^ n) := by
  induction n with
  | zero => simpa [aux_sym_9860] using aux_sym_7878 K _
  | succ n ih =>
    have := aux_sym_10467 (aux_sym_10034 (aux_sym_10034 (aux_sym_7878 K hᵀ) ih) (aux_sym_7878 K h)) s
    rw [aux_sym_9860, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem aux_lem_8928 {K : ℕ} {v : aux_decl_822 g ℤ} {h h' : AuxNs196 g ℤ} (c : AuxNs1940 K h h') (m : aux_sym_1951 K v h) : aux_sym_1951 K v h' := by
  simp only [aux_sym_1951, aux_sym_918.aux_sym_4059, map_mul] at *
  rwa [← c]
theorem aux_lem_29544 {K : ℕ} {v : aux_decl_822 g ℤ} {h : AuxNs196 g ℤ} (s : aux_sym_9860 K h) (m : aux_sym_1951 K v h) (n : ℕ) : aux_sym_1951 K v (h ^ n) := by
  obtain ⟨h', aux_sym_7635, aux_sym_4725⟩ := aux_eq_lem_1393 s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact aux_sym_9442 v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [aux_sym_918.aux_sym_4059, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (aux_sym_3555 K h'), aux_sym_7635, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, aux_sym_4725, mul_one]
theorem aux_eq_lem_5425 (v : aux_decl_822 g ℤ) (A B : AuxNs196 g ℤ) (e : ℤ) : aux_sym_387 v (A + e • B) = aux_sym_387 v A + e • aux_sym_387 v B := by
  ext i j
  simp only [aux_sym_387, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_14541 (x A : AuxNs196 g ℤ) : aux_sym_387 (aux_decl_677 x) A = x * A - A * x := by
  have k : ∀ a b : AuxNs196 g ℤ, aux_sym_387 (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [aux_sym_387, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_5336 := k x 1
  have aux_sym_5555 := k 1 x
  rw [transpose_one, mul_one] at aux_sym_5336
  rw [one_mul] at aux_sym_5555
  rw [← aux_sym_5336, ← aux_sym_5555]
  ext i j
  simp only [aux_sym_387, aux_decl_677, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem aux_sym_378 {l : ℕ} (aux_sym_7933 : 0 < l) {P Q X Y : AuxNs196 g ℤ} (c : AuxNs1940 (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : aux_sym_4569 l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem aux_lem_28052 {l : ℕ} (aux_sym_7933 : 0 < l) {v : aux_decl_822 g ℤ} {N : AuxNs196 g ℤ} (s : aux_sym_9860 (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : aux_sym_1951 (2 * l * l) v (1 + (2 * l : ℤ) • N)) : aux_sym_7762 l v N := by
  refine ⟨aux_sym_378 aux_sym_7933 s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, aux_lem_32019 fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [aux_lem_29827, aux_lem_29827, aux_eq_lem_14541, aux_eq_lem_14541]
    refine aux_sym_378 aux_sym_7933 this (Y := -(aux_sym_387 v (N * A - A * N) * N)) ?_
    rw [aux_eq_lem_5425]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem lt_of_ring_hom_complex_lem_3 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem eq_of_ring_hom_complex_lem_60 {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem aux_sym_939 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {l : ℕ} (lp : l.Prime)
    (aux_sym_2124 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (aux_sym_7638 : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (aux_sym_1531 : 0 < D) (aux_sym_6589 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd aux_sym_1531.ne' l lp.ne_one
  have aux_sym_9551 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t aux_sym_9551
  have aux_sym_6612 : r ≠ 0 := by rintro rfl; exact t0 (zero_pow aux_sym_9551.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ aux_sym_6612).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have aux_sym_1112 : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have aux_sym_3731 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at aux_sym_1112
  have aux_sym_4032 : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, aux_sym_2124, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [aux_sym_6612]), ← pow_left_inj₀ zero_le' zero_le' aux_sym_9551.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, aux_sym_6589, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have aux_sym_7635 := (lt_of_ring_hom_complex_lem_3 h ((aux_sym_7638.pow s).mul ((ta.of_pow aux_sym_9551).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU aux_sym_7635
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, eq_of_ring_hom_complex_lem_60 (eq_of_ring_hom_complex_lem_53 h aux_sym_4032 aux_sym_1112) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at aux_sym_7635
  have aux_sym_4725 := aux_eq_lem_4209 O.valuation aux_sym_4032 (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, aux_sym_1112, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) aux_sym_7635
  rw [div_eq_one_iff_eq (by simp [aux_sym_3731])] at aux_sym_4725
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) aux_sym_1112 ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ aux_sym_3731, div_eq_one_iff_eq (zpow_ne_zero _ aux_sym_3731), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← aux_sym_4725]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end aux_sym_9078.AuxNs2418
