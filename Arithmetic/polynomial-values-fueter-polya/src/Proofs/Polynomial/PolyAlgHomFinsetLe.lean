module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open Polynomial

namespace PolyAlgHomNs

theorem poly_le_lem_19 (p : ℝ[X]) (a : ℝ) : p.rootMultiplicity a ≤ p.natDegree := by
  classical
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans (card_roots' p)

theorem aux_le_lem_5335 {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0) :
    (X ^ q - C (a ^ q)).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 : eval a (derivative (X ^ q - C (a ^ q))) = 0 := h.2
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem le_of_poly_lem_32 {q : ℕ} (hq : 0 < q) {G : ℝ[X]} (hG : G ≠ 0) {a : ℝ}
    (ha : a ≠ 0) : (expand ℝ q G).rootMultiplicity a ≤ G.rootMultiplicity (a ^ q) := by
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG (a ^ q)
  have aux_sym_8036 : (X ^ q - C (a ^ q) : ℝ[X]) ≠ 0 := X_pow_sub_C_ne_zero hq _
  have aux_sym_5406 : ∀ n : ℕ, ((X ^ q - C (a ^ q)) ^ n).rootMultiplicity a ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ aux_sym_8036) aux_sym_8036)]
      have := aux_le_lem_5335 hq ha
      omega
  have aux_sym_4200 : expand ℝ q G = (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H := by
    conv_lhs => rw [hGH]
    simp [map_mul, map_pow, map_sub, expand_X, expand_C]
  have h_step_8519 : (expand ℝ q H).rootMultiplicity a = 0 := by
    refine rootMultiplicity_eq_zero fun hr => hH ?_
    rw [dvd_iff_isRoot]
    simpa [IsRoot, expand_eval] using hr
  have aux_sym_8200 : (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H ≠ 0 := by
    rw [← aux_sym_4200]
    exact (expand_ne_zero hq).2 hG
  rw [aux_sym_4200, rootMultiplicity_mul aux_sym_8200, h_step_8519, add_zero]
  exact aux_sym_5406 _

theorem poly_le_of_coeff_lem_3 {p : ℝ[X]} {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0)
    (h : ∀ n n', p.coeff n ≠ 0 → p.coeff n' ≠ 0 → n ≡ n' [MOD q]) :
    q * p.rootMultiplicity a ≤ p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨t, ht, h_step_40283⟩ : ∃ t, p.coeff t ≠ 0 ∧ ∀ d < t, p.coeff d = 0 :=
    ⟨p.natTrailingDegree, trailingCoeff_eq_zero.not.2 hp,
      fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd⟩
  obtain ⟨p₁, rfl⟩ := X_pow_dvd_iff.2 h_step_40283
  have hp₁ : p₁ ≠ 0 := right_ne_zero_of_mul hp
  have hdvd : ∀ n, p₁.coeff n ≠ 0 → q ∣ n := by
    intro n hn
    have h1 : (X ^ t * p₁).coeff (n + t) ≠ 0 := by rwa [coeff_X_pow_mul]
    have h2 : n + t ≡ 0 + t [MOD q] := by simpa using h _ _ h1 ht
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' t h2)
  have aux_sym_4200 : expand ℝ q (contract q p₁) = p₁ := by
    ext n
    rw [coeff_expand hq, coeff_contract hq.ne']
    split_ifs with aux_sym_5980
    · rw [Nat.div_mul_cancel aux_sym_5980]
    · by_contra aux_sym_8036
      exact aux_sym_5980 (hdvd n (Ne.symm aux_sym_8036))
  have hG : contract q p₁ ≠ 0 := by
    intro h0
    apply hp₁
    rw [← aux_sym_4200, h0, map_zero]
  have hm : (X ^ t * p₁).rootMultiplicity a = p₁.rootMultiplicity a := by
    rw [rootMultiplicity_mul hp, rootMultiplicity_eq_zero (by simp [IsRoot, ha]), zero_add]
  rw [hm, natDegree_mul (pow_ne_zero _ X_ne_zero) hp₁, natDegree_X_pow, ← aux_sym_4200, natDegree_expand]
  calc q * (expand ℝ q (contract q p₁)).rootMultiplicity a
      ≤ q * (contract q p₁).natDegree :=
        Nat.mul_le_mul_left q ((le_of_poly_lem_32 hq hG ha).trans
          (poly_le_lem_19 _ _))
    _ = (contract q p₁).natDegree * q := Nat.mul_comm _ _
    _ ≤ t + (contract q p₁).natDegree * q := Nat.le_add_left _ _

theorem eq_of_coeff_lem_20 {f : aux_sym_3199} {lam μ : ℚ} {n : ℕ}
    (hn : (aux_decl_391 f lam μ).coeff n ≠ 0) : ∃ m : Fin 2 →₀ ℕ, wt lam m = μ ∧ m 0 = n := by
  unfold aux_decl_391 at hn
  rw [finsetSum_coeff] at hn
  obtain ⟨m, hm, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_monomial] at aux_sym_8036
  exact ⟨m, (Finset.mem_filter.1 hm).2, by
    by_contra h
    simp [h] at aux_sym_8036⟩

theorem of_coeff_lem_9 {f : aux_sym_3199} {q : ℕ} (hq : 0 < q) {μ : ℚ} {n n' : ℕ}
    (hn : (aux_decl_391 f (1 / q) μ).coeff n ≠ 0) (hn' : (aux_decl_391 f (1 / q) μ).coeff n' ≠ 0) :
    n ≡ n' [MOD q] := by
  obtain ⟨m, hm, rfl⟩ := eq_of_coeff_lem_20 hn
  obtain ⟨m', hm', rfl⟩ := eq_of_coeff_lem_20 hn'
  have aux_sym_2439 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ((m 0 + q * m 1 : ℕ) : ℚ) = ((m' 0 + q * m' 1 : ℕ) : ℚ) := by
    unfold wt at hm hm'
    have := congrArg (fun x : ℚ => q * x) (hm.trans hm'.symm)
    push_cast
    field_simp at this
    linarith
  have e' : m 0 + q * m 1 = m' 0 + q * m' 1 := by exact_mod_cast e
  unfold Nat.ModEq
  rw [← Nat.add_mul_mod_self_left (m 0) q (m 1), e', Nat.add_mul_mod_self_left]

end PolyAlgHomNs

open PolyAlgHomNs in
theorem aux_sym_6122 : polyDef_90 := by
  intro f q μ a _ hq ha
  have key :=
    poly_le_of_coeff_lem_3 (p := (aux_decl_391 f (1 / q) μ).map (algebraMap ℚ ℝ)) hq ha.ne'
      fun n n' hn hn' => by
        rw [coeff_map] at hn hn'
        exact of_coeff_lem_9 hq (by simpa using hn) (by simpa using hn')
  rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at key

end aux_sym_5167.AuxNs288.AuxNs4518
