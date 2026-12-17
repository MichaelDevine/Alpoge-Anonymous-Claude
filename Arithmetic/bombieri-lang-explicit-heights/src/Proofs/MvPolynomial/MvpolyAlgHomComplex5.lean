import Proofs.General.AuxLemmas303

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 Filter Topology

namespace aux_sym_5167.AuxNs5459

namespace MvpolyAlgHomNs5

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def aux_sym_3118 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ AuxNs6166 k x ξ ((n + 2) * m) j s ∧ q = j / m}

theorem aux_le_lem_5945 {N : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ AuxNs6166 k x ξ ((n + 2) * m) j s) {q : ℝ}
    (hq : q ∈ aux_sym_3118 k x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, h_step_6366, rfl⟩ := hq
  have h_step_13601 : m ≤ j := not_lt.1 fun h => hno m j s h hs h_step_6366
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast h_step_13601

theorem aux_lem_16136 {N : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (aux_sym_3118 k x ξ)) (hs : s ≠ 0) :
    ¬ AuxNs6166 k x ξ ((n + 2) * m) j s := by
  intro h_step_6366
  have hbdd : BddBelow (aux_sym_3118 k x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, h_step_6366, rfl⟩ : (j : ℝ) / m ∈ aux_sym_3118 k x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (aux_sym_3118 k x ξ)) (m : ℝ)]

theorem aux_le_lem_5191 {a τ : ℝ} {m E : ℕ} (ha : 1 ≤ a) (h_step_31128 : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : (E + 2 : ℝ) ≤ m * τ) :
    ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) ≤ 2 * m * τ ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ≤ m * (a + 2) ∧
      ((⌈(m : ℝ) * a⌉₊ - 1 : ℕ) : ℝ) < m * a := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h_step_8172 : (m : ℝ) * τ ≤ m := mul_le_of_le_one_right hm0 hτ1
  have hpos : 0 < (m : ℝ) * a := by nlinarith
  have hc1 : 1 ≤ ⌈(m : ℝ) * a⌉₊ := Nat.ceil_pos.2 hpos
  have hmono : ⌈(m : ℝ) * a⌉₊ ≤ ⌈(m : ℝ) * (a + τ)⌉₊ := Nat.ceil_mono (by nlinarith)
  have hle : ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E := by omega
  have h1 : (m : ℝ) * a ≤ ⌈(m : ℝ) * a⌉₊ := Nat.le_ceil _
  have h2 : (⌈(m : ℝ) * (a + τ)⌉₊ : ℝ) < m * (a + τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈(m : ℝ) * a⌉₊ : ℝ) < m * a + 1 := Nat.ceil_lt_add_one hpos.le
  have aux_sym_4200 : (m : ℝ) * (a + τ) = m * a + m * τ := by ring
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, Nat.cast_sub hc1]
    push_cast
    linarith
  · push_cast
    linarith
  · rw [Nat.cast_sub hc1]
    push_cast
    linarith

end MvpolyAlgHomNs5

open MvpolyAlgHomNs5 in
theorem aux_lem_30847 : auxDef_686 := by
  intro h_step_55487 h_step_13020 hSC h_step_37940 h_step_32148 h_step_41706 h_step_42658 aux_sym_3059 k K _ _ _ _ n Y C h hn aux_sym_6778 hcone hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨ξ, D, l, ζ, hN⟩ := h_step_55487 k K n Y aux_sym_6778
  obtain ⟨t, Δ, Z, u, h_step_54397, aux_sym_2202⟩ := h_step_37940 k K n Y C ξ D l ζ h hcone hN hh
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ AuxNs6166 k Y.x ξ ((n + 2) * m) j s :=
    fun m j s hjm hs h_step_6366 => hnot (h_step_13020 k K n Y ξ D l ζ hN m j s hjm hs h_step_6366)
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have aux_sym_8036 : (aux_sym_3118 k Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, h_step_6366⟩ := hex ((n + 2) * 1)
    exact ⟨_, 1, j, s, one_pos, hs, h_step_6366, rfl⟩
  set a := sInf (aux_sym_3118 k Y.x ξ)
  have aux_sym_4153 : 1 ≤ a := le_csInf aux_sym_8036 fun q hq => aux_le_lem_5945 hno hq
  have aux_sym_8976 : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.aux_sym_8060, MvPolynomial.eval p.1 g ≠ 0 → C.AuxNs337 δ' (u.aux_sym_296 p) := by
    intro δ' aux_sym_5513
    obtain ⟨q, ⟨m, j, s, hm, hs, h_step_6366, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt aux_sym_8036 (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact h_step_32148 k K n Y C ξ t Δ Z u m j s δ' hcone h_step_54397 hm hj hs h_step_6366
  have hderiv : ∀ p ∈ Z.aux_sym_8060, ∃ D, ∀ᶠ x in 𝓝 (u.aux_sym_296 p), C.derivDef x D :=
    fun p hp => hbound _ (u.frame p hp).1 (aux_sym_2202 p hp)
  obtain ⟨w, A, hw, h_step_28213⟩ := h_step_42658 Y.M n C Z u (a - 1) hn (by linarith) hderiv aux_sym_8976
  have h_step_31876 : ∀ p ∈ Z.aux_sym_8060, w p ≤ A + a * Real.log (1 + aux_sym_1914 p.1) -
      ((n + 2 : ℕ) : ℝ) * Real.log (aux_sym_1914 (Z.aux_sym_177 (u.num 0) u.e p)) := fun p hp => by
    have hp' := h_step_28213 p hp
    rwa [show 1 + (a - 1) = a by ring] at hp'
  have aux_sym_9176 : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨h_step_31128, hτ1⟩, E, aux_sym_398⟩ := aux_sym_3059 n Y.M u.e (n + 2) Z (u.num 0) w a A hn (by linarith)
    u.num_zero hw h_step_31876 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, h_step_51373⟩, hmN⟩ :=
    (aux_sym_398.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have h_step_8172 : ((E : ℝ) + 2) ≤ m * τ := by
    have h_step_36677 := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ h_step_31128] at h_step_36677
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at h_step_8172
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, h_step_52664, h_step_18852⟩ := h_step_41706 k K n Y.M Y.x C ξ t Δ Z u ((n + 2) * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S h_step_54397 hS h_step_51373
  obtain ⟨hle, hi, hj1, hj0⟩ := aux_le_lem_5191 aux_sym_4153 h_step_31128 hτ1 h_step_8172
  have aux_sym_6647 : ∀ t', AuxNs6166 k Y.x ξ ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra aux_sym_9449
    exact aux_lem_16136 hm0 hj0 aux_sym_9449 ht'
  have h_step_40890 := hC' ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s aux_sym_6647 h_step_52664
    (by rw [Nat.add_sub_of_le hle]; exact h_step_18852)
  rw [Nat.add_sub_of_le hle] at h_step_40890
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast h_step_40890
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [Real.coe_toNNReal _ aux_sym_9176] at hr
  have h_step_43447 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end aux_sym_5167.AuxNs5459
