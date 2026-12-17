module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma aux_le_lem_292 (aux_sym_6589 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  aux_sym_6589.apply_natCast_le_one (by simp) (map_one v)

private lemma aux_le_lem_6766 (aux_sym_6589 : IsNonarchimedean v) (n : ℕ) (x : K) : v (n * x) ≤ v x := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg x) (aux_le_lem_292 aux_sym_6589 n)

private lemma eq_of_weierstrass_lem_80 [IsAlgClosed K] {W W' : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (h_step_49070 : W'.Δ ≠ 0) (hj : aux_sym_4971 W = aux_sym_4971 W') :
    ∃ C : VariableChange K, C • W = W' := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have : W'.IsElliptic := ⟨h_step_49070.isUnit⟩
  refine exists_variableChange_of_j_eq W W' ?_
  rwa [j_eq, j_eq, inv_mul_eq_div, inv_mul_eq_div]

open Classical in
private lemma eq_of_weierstrass_prime_lem_14 (hV : weierstrassPrimeDef_39) (W : WeierstrassCurve K)
    (C : VariableChange K) {p : ℕ} (hp : p.Prime) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ T' : (C • W).toAffine.Point,
      addOrderOf T' = p ∧ weierstrassFinsetProdDef W p T = weierstrassFinsetProdDef (C • W) p T' := by
  obtain ⟨e, he⟩ := hV K W C
  have hT' : addOrderOf (e.symm T) = p := by rw [AddEquiv.addOrderOf_eq, hT]
  exact ⟨e.symm T, hT', by rw [← he p _ hp hT', e.apply_symm_apply]⟩

private lemma weierstrass_le_lem [CharZero K] (aux_sym_6589 : IsNonarchimedean v) {a b : K}
    (hab : a ^ 3 - b ^ 2 = 1728) (ha : v (a ^ 3) ≤ 1) :
    ∃ W : WeierstrassCurve K, W.Δ = 6 ^ 12 ∧ aux_sym_4971 W = a ^ 3 ∧ v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧
      v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have aux_sym_4153 : v a ≤ 1 := by
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg a) three_ne_zero] at ha
  have hb1 : v b ≤ 1 := by
    have h1728 : v (-1728 : K) ≤ 1 := by
      rw [map_neg_eq_map]
      exact_mod_cast aux_le_lem_292 aux_sym_6589 1728
    have hb : v (b ^ 2) ≤ 1 := by
      rw [show b ^ 2 = a ^ 3 + -1728 by linear_combination -hab]
      exact (aux_sym_6589 _ _).trans (max_le ha h1728)
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg b) two_ne_zero] at hb
  let W : WeierstrassCurve K := ⟨0, 0, 0, -27 * a, -54 * b⟩
  have hΔ : W.Δ = 6 ^ 12 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination 1259712 * hab
  refine ⟨W, hΔ, ?_, by simp [W, b₂], ?_, ?_, ?_⟩
  · rw [aux_sym_4971, hΔ]
    simp only [W, c₄, b₂, b₄]
    ring
  · rw [show W.b₄ = -(54 * a) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact (by exact_mod_cast aux_le_lem_6766 aux_sym_6589 54 a : v (54 * a) ≤ v a).trans aux_sym_4153
  · rw [show W.b₆ = -(216 * b) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact (by exact_mod_cast aux_le_lem_6766 aux_sym_6589 216 b : v (216 * b) ≤ v b).trans hb1
  · rw [show W.b₈ = -(729 * a ^ 2) by simp only [W, b₈]; ring, map_neg_eq_map]
    have h : v ((729 : ℕ) * a ^ 2) ≤ v (a ^ 2) := aux_le_lem_6766 aux_sym_6589 729 _
    rw [Nat.cast_ofNat, map_pow] at h
    refine h.trans ?_
    exact pow_le_one₀ (v.nonneg a) aux_sym_4153

private lemma weierstrass_ne_zero_lem_3 (aux_sym_6589 : IsNonarchimedean v) {j : K} (hj : 1 < v j) :
    ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ aux_sym_4971 W = j ∧ weierstrassDef_52 v W ∧ v W.b₈ = (v j)⁻¹ := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero] at hj
    linarith
  have h_step_20349 : v (j - 1728) = v j := by
    have h : v (-1728 : K) < v j := by
      rw [map_neg_eq_map]
      exact (by exact_mod_cast aux_le_lem_292 aux_sym_6589 1728 : v (1728 : K) ≤ 1).trans_lt hj
    rw [sub_eq_add_neg]
    exact aux_sym_6589.add_eq_left_of_lt v.map_neg h
  have aux_sym_6653 : j - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_20349
    linarith
  obtain ⟨τ, rfl⟩ : ∃ τ : K, τ⁻¹ + 1728 = j := ⟨(j - 1728)⁻¹, by rw [inv_inv, sub_add_cancel]⟩
  have h_step_31128 : τ ≠ 0 := by
    rintro rfl
    simp at aux_sym_6653
  have h_step_4463 : v τ = (v (τ⁻¹ + 1728))⁻¹ := by rw [← h_step_20349, add_sub_cancel_right, map_inv₀, inv_inv]
  have h_step_33209 : v τ < 1 := by
    rw [h_step_4463]
    exact inv_lt_one_of_one_lt₀ hj
  have h_step_3135 : v (1 + 1296 * τ) = 1 := by
    have h : v (1296 * τ) < v 1 := by
      rw [map_one]
      exact (by exact_mod_cast aux_le_lem_6766 aux_sym_6589 1296 τ : v (1296 * τ) ≤ v τ).trans_lt h_step_33209
    exact (aux_sym_6589.add_eq_left_of_lt v.map_neg h).trans (map_one v)
  let W : WeierstrassCurve K := ⟨1, 0, 0, -36 * τ, -τ⟩
  have h_step_54017 : W.b₈ = -τ * (1 + 1296 * τ) := by
    simp only [W, b₈]
    ring
  have h_step_12953 : v W.b₈ = v τ := by rw [h_step_54017, map_mul, map_neg_eq_map, h_step_3135, mul_one]
  have h_step_34390 : (τ⁻¹ + 1728) * τ = 1 + 1728 * τ := by rw [add_mul, inv_mul_cancel₀ h_step_31128]
  have hΔ : W.Δ = (τ⁻¹ + 1728) ^ 2 * τ ^ 3 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination (-τ * ((τ⁻¹ + 1728) * τ + 1 + 1728 * τ)) * h_step_34390
  have hc₄ : W.c₄ = (τ⁻¹ + 1728) * τ := by
    simp only [W, c₄, b₂, b₄]
    linear_combination -h_step_34390
  refine ⟨W, ?_, ?_, ⟨by simp [W, b₂], ?_, ?_, ?_, ?_⟩, h_step_12953.trans h_step_4463⟩
  · rw [hΔ]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ h_step_31128)
  · rw [aux_sym_4971, hΔ, hc₄]
    field_simp
  · rw [h_step_12953, show W.b₄ = -(72 * τ) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact_mod_cast aux_le_lem_6766 aux_sym_6589 72 τ
  · rw [h_step_12953, show W.b₆ = -(4 * τ) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact_mod_cast aux_le_lem_6766 aux_sym_6589 4 τ
  · rwa [h_step_12953]
  · rw [h_step_54017]
    refine mul_ne_zero (neg_ne_zero.mpr h_step_31128) fun h ↦ ?_
    rw [h, map_zero] at h_step_3135
    exact zero_ne_one h_step_3135

theorem aux_lem_9709 : auxDef_2251 := by
  intro hV hN hI K _ _ _ v W aux_sym_6589 hΔ p T hp hp3 hT
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.Δ (by norm_num : 0 < 12)
    have h4 : (u ^ 4) ^ 3 = W.Δ := by rw [← hu]; ring
    have aux_sym_10106 : (u ^ 6) ^ 2 = W.Δ := by rw [← hu]; ring
    have ha : (W.c₄ / u ^ 4) ^ 3 = aux_sym_4971 W := by rw [aux_sym_4971, div_pow, h4]
    have hab : (W.c₄ / u ^ 4) ^ 3 - (W.c₆ / u ^ 6) ^ 2 = 1728 := by
      rw [div_pow, div_pow, h4, aux_sym_10106, div_sub_div_same, ← W.c_relation, mul_div_cancel_right₀ _ hΔ]
    obtain ⟨W', h_step_49070, hj', hb₂, h_step_11590, h_step_44475, h_step_54017⟩ := weierstrass_le_lem aux_sym_6589 hab (by rwa [ha])
    have h_step_45935 : W'.Δ ≠ 0 := by
      rw [h_step_49070]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨C, rfl⟩ := eq_of_weierstrass_lem_80 hΔ h_step_45935 (hj'.trans ha).symm
    obtain ⟨T', hT', hR⟩ := eq_of_weierstrass_prime_lem_14 hV W C hp T hT
    calc v 6 ^ (12 * (p - 1)) = v (C • W).Δ ^ (p - 1) := by rw [h_step_49070, map_pow, ← pow_mul]
      _ ≤ v (weierstrassFinsetProdDef W p T) := hR ▸ hI K v (C • W) aux_sym_6589 h_step_45935 hb₂ h_step_11590 h_step_44475 h_step_54017 p T' hp hp3 hT'
  · obtain ⟨W', h_step_49070, hj', hN', h_step_54017⟩ := weierstrass_ne_zero_lem_3 aux_sym_6589 hj
    obtain ⟨C, rfl⟩ := eq_of_weierstrass_lem_80 hΔ h_step_49070 hj'.symm
    obtain ⟨T', hT', hR⟩ := eq_of_weierstrass_prime_lem_14 hV W C hp T hT
    have hj0 : 0 < v (aux_sym_4971 W) ^ (p - 1) := pow_pos (by linarith) _
    rw [hR]
    rcases hN K v (C • W) aux_sym_6589 hN' p T' hp hp3 hT' with h | h <;> rw [h_step_54017, inv_pow] at h
    · exact Or.inl (by simpa only [one_mul] using (le_mul_inv_iff₀ hj0).mp h)
    · exact Or.inr (by rw [h, inv_mul_cancel₀ hj0.ne'])

end AuxNs3019
