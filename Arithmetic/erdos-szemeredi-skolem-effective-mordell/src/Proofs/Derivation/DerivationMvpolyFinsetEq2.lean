module
public import Proofs.Derivation.DerivationMatrixDetDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44

theorem aux_eq_lem_4160 (a : ℕ) : aux_sym_4185 a 0 = 1 := by simp [aux_sym_4185]

theorem aux_eq_lem_7540 (a k : ℕ) : aux_sym_4185 a (k + 1) = 1000 * (a + 1) * aux_sym_4185 a k := by
  simp only [aux_sym_4185, pow_succ']

theorem aux_le_lem_9288 (a k : ℕ) : 1 ≤ aux_sym_4185 a k := Nat.one_le_pow _ _ (by omega)

theorem aux_lt_lem_312 (a k : ℕ) : 0 < aux_sym_4185 a k := aux_le_lem_9288 a k

theorem aux_le_lem_2441 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem aux_le_lem_9842 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : aux_sym_4185 a k ≤ aux_sym_4185 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem aux_le_lem_9428 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a' k' :=
  (aux_le_lem_9842 k ha).trans (aux_le_lem_2441 a' hk)

theorem aux_eq_lem_10379 (a j k : ℕ) : aux_sym_4185 a (j + k) = aux_sym_4185 a j * aux_sym_4185 a k := pow_add _ _ _

theorem aux_le_lem_9734 (a k : ℕ) : k ≤ aux_sym_4185 a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem aux_le_lem_10469 {a k : ℕ} (hk : 1 ≤ k) : a ≤ aux_sym_4185 a k := by
  have h1 : a ≤ aux_sym_4185 a 1 := by simp only [aux_sym_4185, pow_one]; omega
  exact h1.trans (aux_le_lem_2441 a hk)

theorem aux_le_lem_4532 (a j k : ℕ) : aux_sym_4185 a j + aux_sym_4185 a k ≤ aux_sym_4185 a (max j k + 1) := by
  have hj := aux_le_lem_2441 a (le_max_left j k)
  have hk := aux_le_lem_2441 a (le_max_right j k)
  rw [aux_eq_lem_7540]
  have : 2 * aux_sym_4185 a (max j k) ≤ 1000 * (a + 1) * aux_sym_4185 a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_le_lem_3984 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem aux_lem_20031 (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') (h : AuxNs302 X L y f) : AuxNs302 X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (aux_sym_7553 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left h_step_26865 _).trans (Nat.pow_le_pow_right (hX.trans h_step_26865) (aux_sym_7553 hL))

theorem aux_lem_10176 (hX : 1 ≤ X) : AuxNs302 X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (aux_le_lem_3984 L)
  · classical
    simp [aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem aux_lem_29880 (hX : 2 ≤ X) : AuxNs302 X L y (1 : K) := by
  classical
  have aux_sym_8036 : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (aux_le_lem_3984 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair aux_sym_8036]
          simp [coeff_X, coeff_one, aux_sym_8036, aux_sym_8036.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := aux_le_lem_3984 L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem aux_lem_32595 (hX : 1 ≤ X) : 𝒢.aux_sym_8954 X L 0 := ⟨𝒢.z.A.zero_mem, aux_lem_10176 hX⟩

theorem aux_lem_16731 (hX : 2 ≤ X) : 𝒢.aux_sym_8954 X L 1 := ⟨𝒢.z.A.one_mem, aux_lem_29880 hX⟩

theorem aux_sym_8761 (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.aux_sym_8954 X L f) : 𝒢.aux_sym_8954 X' L' f :=
  ⟨h.1, aux_lem_20031 hX h_step_26865 hL h.2⟩

theorem of_derivation_lem_215 (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.aux_sym_311 X L v) : 𝒢.aux_sym_311 X' L' v :=
  ⟨h.1, fun b i => aux_sym_8761 hX h_step_26865 hL (h.2 b i)⟩

theorem aux_lem_24913 {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.aux_sym_311 X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.aux_sym_311 X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem aux_lem_209 (hX : 1 ≤ X) (ha : a ≤ a') (h_step_26865 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.AuxNs220 a X L f) : 𝒢.AuxNs220 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨aux_sym_8761 hX h_step_26865 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem aux_lem_7427 {𝒢 : Germ ℚ} (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.AuxNs345 a X L J f) : 𝒢.AuxNs345 a X' L' J f :=
  ⟨aux_lem_209 hX le_rfl h_step_26865 hL h.1, h.2⟩

theorem aux_lem_17508 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (aux_sym_5952 : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.AuxNs345 a X L J f) : 𝒢.AuxNs345 a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) aux_sym_5952)⟩

section Laws
variable [CharZero F]

theorem aux_eq_zero_lem_433 (hR : derivationMvpolyLogDef) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem eq_of_derivation_lem_2 (hR : derivationMvpolyLogDef) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (aux_eq_zero_lem_433 hR 𝒢 _ fun i => by simp [h i])

theorem aux_eq_zero_lem_515 (hR : derivationMvpolyLogDef) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  aux_eq_zero_lem_433 hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem aux_lem_31072 (hR : derivationMvpolyLogDef) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.aux_sym_8954 X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem aux_lem_28120 (hR : derivationMvpolyLogDef) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.aux_sym_311 X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44
