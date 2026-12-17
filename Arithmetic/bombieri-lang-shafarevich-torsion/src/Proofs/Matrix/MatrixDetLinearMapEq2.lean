import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open scoped MatrixGroups

noncomputable section

namespace MatrixDetNs7

theorem aux_eq_lem_3581 (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem aux_lem_3491 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => aux_eq_lem_3581 (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem aux_eq_zero_lem_358 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : AuxNs3026 θ z w = 0) :
    AuxNs5395 θ z w = 0 := by
  unfold AuxNs3026 at h
  have hz : complexDef_647 z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : complexDef_647 w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem lt_of_linear_map_lem_2 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem aux_lem_30204 (h_step_2337 : linearMapDef_111) (h_step_35621 : linearMapComplexDef_8) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • aux_sym_273 a c) (h2 : θ ![0, 0, 1] = mu • aux_sym_273 a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, AuxNs3026 θ z w = 0 → matrixDetComplexDef_46 g w z := by
  have aux_sym_6200 := (h_step_2337 θ lam mu a c a' c' h_step_42392 hl hm h1 h2).1
  have h_step_30850 : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at aux_sym_6200
    norm_num at aux_sym_6200
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' h_step_30850
  obtain ⟨D, g, hD, hg⟩ := aux_lem_3491 !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have h_step_33449 := aux_eq_zero_lem_358 θ z w hz
  rw [h_step_35621 θ lam mu a c a' c' h_step_42392 hl hm h1 h2 z w] at h_step_33449
  have h_step_25284 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have aux_sym_7472 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 h_step_33449).resolve_left h_step_25284)
  have h_step_15425 : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff h_step_15425).1 (sub_eq_zero.1 aux_sym_7472)
  have aux_sym_8786 : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have aux_sym_6395 : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_step_30850))))
    rw [← aux_sym_6395] at hpos
    exact_mod_cast hpos
  · rw [aux_sym_8786, aux_sym_8786, aux_sym_8786, aux_sym_8786]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem aux_eq_lem_15447 (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem aux_eq_lem_10248 (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end MatrixDetNs7

open MatrixDetNs7

theorem aux_lem_1796 (h_step_13057 : finsetDef_161) (h_step_16821 : auxDef_2050) (h_step_37123 : auxDef_13372) {n : ℕ} (X : AuxStruct10 n) : auxDef_7073 X := by
  intro i hi p
  obtain ⟨⟨h_step_37974, aux_sym_918, h_step_6791, hg1, e1, he1, hx1⟩, ⟨h_step_44019, aux_sym_3199, h_step_38745, hg2, e2, aux_sym_5187, hx2⟩⟩ := h_step_37123 n X i hi
  have m1 := h_step_16821 n X h_step_37974 aux_sym_918 h_step_6791 hg1
  have aux_sym_1112 := h_step_16821 n X h_step_44019 aux_sym_3199 h_step_38745 hg2
  obtain ⟨-, aux_sym_1264, aux_sym_2955, h_step_42392⟩ := h_step_13057 n X.α0 X.S0
  refine ⟨(p 0 / e1) • finsetDef_92 h_step_37974 aux_sym_918 X.S0 + ((p 1 / (2 * e1 * e2)) •
      auxDef_6151 (finsetDef_92 h_step_37974 aux_sym_918 X.S0) (finsetDef_92 h_step_44019 aux_sym_3199 X.S0) + (p 2 / e2) • finsetDef_92 h_step_44019 aux_sym_3199 X.S0),
    aux_sym_1264 _ (aux_sym_2955 _ _ m1) _ (aux_sym_1264 _ (aux_sym_2955 _ _ (h_step_42392 _ m1 _ aux_sym_1112)) _ (aux_sym_2955 _ _ aux_sym_1112)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, auxDef_6151, hx1, hx2]
  have h1 := he1.ne'
  have h2 := aux_sym_5187.ne'
  ext j; fin_cases j <;> simp [aux_sym_1028] <;> field_simp

theorem aux_lem_21721 (h_step_13057 : finsetDef_161) (h_step_16821 : auxDef_2050) (h_step_37123 : auxDef_13372) : auxDef_12022 :=
  fun _ X => aux_lem_1796 h_step_13057 h_step_16821 h_step_37123 X

theorem aux_lem_7945 (h_step_13057 : finsetDef_161) (h_step_16821 : auxDef_2050) (h_step_37123 : auxDef_13372) (h_step_2250 : auxDef_7900) (h_step_40515 : linearMapDef_95) (h_step_2337 : linearMapDef_111)
    (h_step_35621 : linearMapComplexDef_8) (aux_sym_10106 : aux_sym_2306) : aux_sym_5475 := by
  intro n C α0 S0 h_step_18509 aux_sym_8036 hsub
  let X : AuxStruct10 n := ⟨C, α0, S0, h_step_18509, aux_sym_8036, hsub⟩
  have h_step_32314 : auxDef_7073 X := aux_lem_1796 h_step_13057 h_step_16821 h_step_37123 X
  by_cases aux_sym_3246 : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (h_step_2250 n X h_step_32314 aux_sym_3246)
  right
  push Not at aux_sym_3246
  obtain ⟨i, hi, k, hk, hik, hz⟩ := aux_sym_3246
  obtain ⟨θ, h_step_422, hθ⟩ := h_step_40515 n X h_step_32314 i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨h_step_37974, aux_sym_918, h_step_6791, hg1, e1, he1, hx1⟩, ⟨h_step_44019, aux_sym_3199, h_step_38745, hg2, e2, aux_sym_5187, hx2⟩⟩ := h_step_37123 n X i hi
  have t1 : ((aux_sym_918.e k : ℕ) : ℚ) • aux_sym_273 (h_step_37974 k 0 0 : ℚ) (h_step_37974 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (h_step_16821 n X h_step_37974 aux_sym_918 h_step_6791 hg1)
    rw [hx1, aux_eq_lem_15447] at this
    exact this
  have t2 : ((aux_sym_3199.e k : ℕ) : ℚ) • aux_sym_273 (h_step_44019 k 0 0 : ℚ) (h_step_44019 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (h_step_16821 n X h_step_44019 aux_sym_3199 h_step_38745 hg2)
    rw [hx2, aux_eq_lem_10248] at this
    exact this
  obtain ⟨hl, h1⟩ := lt_of_linear_map_lem_2 θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := lt_of_linear_map_lem_2 θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 aux_sym_5187 _ t2
  obtain ⟨g, hg⟩ := aux_lem_30204 h_step_2337 h_step_35621 θ _ _ _ _ _ _ h_step_422 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (aux_sym_10106 n X i hi k hk hik θ h_step_422 hθ u hu)⟩

theorem aux_lem_26040 (h_step_13057 : finsetDef_161) (h_step_16821 : auxDef_2050) (h_step_37123 : auxDef_13372) (h_step_2250 : auxDef_7900) (h_step_40515 : linearMapDef_95) (h_step_2337 : linearMapDef_111)
    (h_step_35621 : linearMapComplexDef_8) (aux_sym_10106 : aux_sym_2306) : aux_sym_3060 :=
  aux_lem_7945 h_step_13057 h_step_16821 h_step_37123 h_step_2250 h_step_40515 h_step_2337 h_step_35621 aux_sym_10106

theorem aux_lem_18372 (h_step_55372 : aux_sym_1469) (h1b : aux_sym_4450) (h_step_52498 : complexDef_636) (h_step_26893 : complexDef_548) (h_step_17385 : auxDef_6378) (h2 : aux_sym_10340)
    (h3a : auxDef_5370) (h_step_13057 : finsetDef_161) (h_step_16821 : auxDef_2050) (h_step_37123 : auxDef_13372) (h_step_45048 : submoduleDef_48) (h_step_2250 : auxDef_7900) (h_step_40515 : linearMapDef_95)
    (h_step_2337 : linearMapDef_111) (h_step_35621 : linearMapComplexDef_8) (h_step_20494 : finsetDef_240) (h_step_21370 : linearMapDef_94) (h_step_17707 : linearMapDef_45) (aux_sym_10106 : aux_sym_2306) : auxDef_13989 :=
  ⟨⟨h_step_55372, h1b, h_step_52498, h_step_26893, h_step_17385⟩, h2, ⟨h3a, h_step_13057, h_step_16821, h_step_37123, aux_lem_21721 h_step_13057 h_step_16821 h_step_37123⟩, ⟨h_step_45048, h_step_2250, h_step_40515⟩,
    ⟨h_step_2337, h_step_35621, h_step_20494, h_step_21370, h_step_17707⟩, aux_sym_10106, aux_lem_26040 h_step_13057 h_step_16821 h_step_37123 h_step_2250 h_step_40515 h_step_2337 h_step_35621 aux_sym_10106⟩

end

end aux_sym_1422.I
