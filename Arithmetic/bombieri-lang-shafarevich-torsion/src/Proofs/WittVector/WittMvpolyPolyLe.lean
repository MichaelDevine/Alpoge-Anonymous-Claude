import Proofs.WittVector.WittMvpolyPoly33

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

lemma AuxNs3263.coeff_le_of_witt_prime_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : AuxNs1362 p K (m + 1) w c u) (hu₁ : AuxNs1362 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      submoduleDef_114 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have h_step_36124 := AuxNs3263.mem_of_witt_prime_lem_2 aux_sym_9614 (m + 1) w (AuxNs3263.coeff_mem_of_witt_prime_lem_2 aux_sym_9614 m c w hu) N
  have h_step_41054 : (δ : S) ∈ submoduleDef_114 p K (m + 1) w 0 := by
    have := AuxNs3263.mem_of_witt_prime_lem_5 aux_sym_9614 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_step_41054 (AuxNs3263.coeff_mem_of_witt_prime_lem_2 aux_sym_9614 m c w hu₁)
  have hrj := AuxNs3263.mem_of_witt_prime_lem_2 aux_sym_9614 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_step_36124
  refine hmono ?_ (hmul _ _ _ _ h_step_36124 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem aux_lem_6319 : auxDef_8696 := by
  intro aux_sym_9614 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu1 aux_sym_8976
    J aux_sym_5952
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, h_step_4437, hUx, -⟩ := h_step_10179
  obtain ⟨R, h_step_52766, hR⟩ := hT
  have h_step_34816 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : AuxNs1362 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_step_16682⟩ := h_step_4437
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (aux_sym_9614 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set aux_sym_6304 := wittOptionDef_2 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_step_29193
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_step_29193]
    simp [Polynomial.eval_finset_sum, AuxNs3263.finset_sum_eq_lem_107 (Nat.succ_pos B)]
  have key := AuxNs3263.poly_ideal_mem_of_witt_lem (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_step_34816
  have h_step_36023 := AuxNs3263.coeff_eq_zero_lem_33 (Ideal.Quotient.eq.mp key) aux_sym_5952
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_step_36023
  have hL := AuxNs3263.poly_coeff_mem_of_witt_lem aux_sym_9614 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF aux_sym_6304 J aux_sym_5952 aux_sym_8976
    (AuxNs3263.coeff_le_of_witt_prime_lem aux_sym_9614 w u u₁ h_step_4437.1 hu₁ h_step_34816)
  have hW := AuxNs3263.coeff_option_mem_of_witt_lem (b := B) (D := D) (θ := θ) h_step_34816 R h_step_52766 u u' t y J
    (lt_of_le_of_lt (AuxNs3263.aux_le_lem_4006 hΓ J) aux_sym_5952)
  rw [h_step_36023] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * aux_sym_6304.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (AuxNs3263.wittPrimeOptionDef_6 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (AuxNs3263.wittPrimeOptionDef_6 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * aux_sym_6304.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((aux_sym_9614 p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end aux_sym_5167.AuxNs1036
