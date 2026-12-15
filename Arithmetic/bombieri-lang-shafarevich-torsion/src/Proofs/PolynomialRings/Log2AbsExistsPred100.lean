import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.PolynomialRings.HyperbolicAbsExistsPred100

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Filter Topology

namespace Arithmetic2.Hyperbolic.Log2

namespace PolynomialRingsNs250

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def IsAbsExistsPred100 {N : ℕ} (W : ℕ) (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ AbelianHeightsNs520 k x ξ (W * m) j s ∧ q = j / m}

theorem polynomial_rings_le_lem_1090 {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ AbelianHeightsNs520 k x ξ (W * m) j s) {q : ℝ}
    (hq : q ∈ IsAbsExistsPred100 k W x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, h_step_hyp_7254, rfl⟩ := hq
  have h_le_hyp_3750 : m ≤ j := not_lt.1 fun h => hno m j s h hs h_step_hyp_7254
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast h_le_hyp_3750

theorem polynomial_rings_not_lem_18 {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (IsAbsExistsPred100 k W x ξ)) (hs : s ≠ 0) :
    ¬ AbelianHeightsNs520 k x ξ (W * m) j s := by
  intro h_step_hyp_7254
  have hbdd : BddBelow (IsAbsExistsPred100 k W x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, h_step_hyp_7254, rfl⟩ : (j : ℝ) / m ∈ IsAbsExistsPred100 k W x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (IsAbsExistsPred100 k W x ξ)) (m : ℝ)]

theorem polynomial_rings_not_lem_34 {a τ : ℝ} {n m E r C' : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (h_le_hyp_8702 : 0 < τ) (hτ1 : τ ≤ 1)
    (h_le_hyp_2224 : (E + 2 : ℝ) ≤ m * τ) (hr : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤ r)
    (h_card_hyp_132 : r ≤ C' * (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) *
      (⌈(m : ℝ) * (a + τ)⌉₊ + E + 1) ^ (n - 1)) :
    False := by
  obtain ⟨-, hi, hj1, -⟩ := PolynomialRingsNs484.witt_subspace_le_lem_642 (E := E) ha h_le_hyp_8702 hτ1 h_le_hyp_2224
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg m)
    rw [this, zero_mul] at h_le_hyp_2224
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast h_card_hyp_132
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h_step_hyp_49116 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end PolynomialRingsNs250

open PolynomialRingsNs250 PolynomialRingsNs484 in
theorem polynomial_rings_eq_lem_5196 : IsCoreArithmeticEqPred2816 := by
  intro hSC val_fld_1746 h_step_hyp_48220 h_step_hyp_42946 h_step_hyp_36432 h_step_hyp_47186 k K _ _ _ _ n Y C ω ε ξ D l ζ h hn h_step_hyp_18170 hN hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, Δ, Z, u, h_step_hyp_61474, matrix_linear_exists_lem_288⟩ := h_step_hyp_42946 k K n Y C ω ε ξ D l ζ h h_step_hyp_18170 hN hh
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (n + 1) * (C.k + 1) + 1 = W := ⟨_, rfl⟩
  rw [hW]
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ AbelianHeightsNs520 k Y.x ξ (W * m) j s :=
    fun m j s hjm hs h_step_hyp_7254 => hnot ⟨m, j, s, hjm, hs, h_step_hyp_7254⟩
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have coeff_ne_zero_of_val_lem : (IsAbsExistsPred100 k W Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, h_step_hyp_7254⟩ := hex (W * 1)
    exact ⟨_, 1, j, s, one_pos, hs, h_step_hyp_7254, rfl⟩
  set a := sInf (IsAbsExistsPred100 k W Y.x ξ)
  have polynomial_rings_lt_lem_106 : 1 ≤ a := le_csInf coeff_ne_zero_of_val_lem fun q hq => polynomial_rings_le_lem_1090 hno hq
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.matrix_linear_nonempty_lem_12, MvPolynomial.eval p.1 g ≠ 0 → C.CoreArithmeticNs166 δ' (Z.artin_galois_eq_lem_56 u.num 1 p) := by
    intro δ' prop_fld_1140
    obtain ⟨q, ⟨m, j, s, hm, hs, h_step_hyp_7254, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt coeff_ne_zero_of_val_lem (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact h_step_hyp_36432 k K n Y C ξ t Δ Z u m j s δ' h_step_hyp_18170.1 h_step_hyp_61474 hm hj hs (hW ▸ h_step_hyp_7254)
  have hderiv : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∃ D, ∀ᶠ x in 𝓝 (Z.artin_galois_eq_lem_56 u.num 1 p), C.IsDerivLePred x D :=
    fun p hp => hbound _ (u.basis p hp).1 (matrix_linear_exists_lem_288 p hp)
  obtain ⟨w, A, hw, h_val_hyp_170⟩ := h_step_hyp_48220 Y.M n C Z u (a - 1) hn (by linarith) hderiv polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_log_le_hyp_612 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + a * Real.log (1 + matrixNormSumDef p.1) -
      (W : ℝ) * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p)) := fun p hp => by
    have hp' := h_val_hyp_170 p hp
    rwa [show 1 + (a - 1) = a by ring, hW] at hp'
  have val_fld_5594 : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨h_le_hyp_8702, hτ1⟩, E, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_1746 n Y.M 1 W Z u.num w a A hn (by linarith)
    u.num_zero hw h_log_le_hyp_612 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, h_mem_hyp_3994⟩, hmN⟩ :=
    (matrix_linear_eq_of_mvpoly_poly_lem_12.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have h_le_hyp_2224 : ((E : ℝ) + 2) ≤ m * τ := by
    have h_eq_hyp_6362 := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ h_le_hyp_8702] at h_eq_hyp_6362
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at h_le_hyp_2224
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, h_eq_hyp_9202, h_step_hyp_21330⟩ := h_step_hyp_47186 k K n Y.M Y.x C ξ t Δ Z u (W * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S h_step_hyp_61474 hS h_mem_hyp_3994
  obtain ⟨hle, -, -, hj0⟩ := witt_subspace_le_lem_642 polynomial_rings_lt_lem_106 h_le_hyp_8702 hτ1 h_le_hyp_2224
  have witt_subspace_eq_zero_lem_174 : ∀ t', AbelianHeightsNs520 k Y.x ξ (W * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra matrix_linear_exists_lem_1318
    exact polynomial_rings_not_lem_18 (k := k) (W := W) (x := Y.x) (ξ := ξ) hm0 hj0 matrix_linear_exists_lem_1318 ht'
  have h_card_hyp_132 := hC' (W * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s witt_subspace_eq_zero_lem_174 h_eq_hyp_9202
    (by rw [Nat.add_sub_of_le hle]; exact h_step_hyp_21330)
  rw [Nat.add_sub_of_le hle] at h_card_hyp_132
  rw [Real.coe_toNNReal _ val_fld_5594] at hr
  exact polynomial_rings_not_lem_34 hn polynomial_rings_lt_lem_106 h_le_hyp_8702 hτ1 h_le_hyp_2224 hr h_card_hyp_132

end Arithmetic2.Hyperbolic.Log2
