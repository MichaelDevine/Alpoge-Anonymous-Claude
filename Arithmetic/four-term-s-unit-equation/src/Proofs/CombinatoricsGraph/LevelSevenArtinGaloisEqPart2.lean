import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs532

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_122 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem artin_galois_eq_lem_9110 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem submodule_inj_eq_lem (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem artin_galois_iff_lem_486 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem exp_norm_eq_lem : (1 : Γ) = mk 0 0 := rfl

theorem combinatorics_graph_ne_zero_lem_250 : matrixLinearDef_900 (1 : Γ) = 0 := by rw [exp_norm_eq_lem, artin_galois_eq_lem_9110]

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_eq_lem_122]; simp only [artin_galois_eq_lem_9110]

theorem card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [combinatorics_graph_ne_zero_lem_250]
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem log_le_lem_1164 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_iff_lem_486] at h; simp only [artin_galois_eq_lem_9110]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem combinatorics_graph_le_lem_2172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) :
    IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_iff_lem_486] at h; simp only [artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem abs_eq_zero_lem_464 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  simp only [artin_galois_eq_lem_9110] at h
  refine not_le.mp fun h' => ?_
  rw [artin_galois_iff_lem_486] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem artin_galois_lt_lem_738 {a : Γ} (ha : a ≠ 0) (h : a < 1) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 a = 0) : matrixLinearDef_900 a < 0 := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  simp only [artin_galois_eq_lem_9110]; simp only [artin_galois_ne_zero_lem_282] at matrix_linear_eq_lem_1488
  have hk : k = 0 := by omega
  subst hk
  rw [exp_norm_eq_lem] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [artin_galois_iff_lem_486] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem combinatorics_graph_prop_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_lt_lem_696 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) : S.polynomial_rings_lt_lem_158 2 < 1 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, artin_galois_lt_lem_738 ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem) h0 (S.prop_fld_810 2)⟩

theorem core_arithmetic_lt_lem_238 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply abs_eq_zero_lem_464 one_ne_zero
  rw [S.size, combinatorics_graph_ne_zero_lem_250]; exact (combinatorics_graph_lt_lem_696 S).2

end CombinatoricsGraphNs532

theorem CombinatoricsGraphNs532 : IsWittSubspaceEqPred1180 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 h_diff_hyp_104 h_le_hyp_4390
  obtain ⟨_, h_step_hyp_38768, h_step_hyp_40530, h_step_hyp_42776, h_step_hyp_19972, _⟩ := hL
  simp only [AbelianHeightsNs112, not_forall, not_lt, exists_prop] at h_le_hyp_4390
  obtain ⟨h_step_hyp_7516, E, hE, hRE⟩ := h_le_hyp_4390
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ h_step_hyp_7516) := CombinatoricsGraphNs532.combinatorics_graph_prop_lem_428 hu h_step_hyp_7516
  obtain ⟨h0, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := CombinatoricsGraphNs532.combinatorics_graph_lt_lem_696 S
  have h_mvpoly_poly_hyp_42 := h_step_hyp_38768 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h0 S.matrix_linear_eq_lem_1908 hF0
  have h_step_hyp_38658 := ((h_step_hyp_42776 K F D (u ∘ h_step_hyp_7516) core_arithmetic_eq_lem_15176 S.polynomial_rings_lt_lem_158 S.δ0 q0 h0 S.matrix_linear_eq_lem_1908 hF0).2 E hE).1
  have h_supp_mem_hyp_58 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ h_step_hyp_7516) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := h_mvpoly_poly_hyp_42.2.1 h_step_hyp_7516
  have h_zmod_eq_hyp_14 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ h_step_hyp_7516) E = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := le_antisymm (h_supp_mem_hyp_58 ▸ h_step_hyp_38658) hRE
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := h_mvpoly_poly_hyp_42.1
  have hy0 : S.polynomial_rings_lt_lem_158 ((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0) ^ 7 = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := h_zmod_eq_hyp_14
  have hy : (∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact h_step_hyp_14068 hy0.symm
  have h_step_hyp_4904 : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => IsPolynomialRingsIffPred48 (S.w d (((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold MatrixLinearNs108
  have hd := CombinatoricsGraphNs532.core_arithmetic_lt_lem_238 S d
  have hSd := h_step_hyp_38768 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (h_diff_hyp_104 d)
  obtain ⟨σ', E', hσ', h_exp_le_hyp_114⟩ :=
    (h_step_hyp_42776 K F D (u ∘ h_step_hyp_7516) core_arithmetic_eq_lem_15176 (S.w d) (S.δ d) (q d) hd (S.ap d) (h_diff_hyp_104 d)).1 0
  have hN' := ((h_step_hyp_42776 K F D ((u ∘ h_step_hyp_7516) ∘ σ') (CombinatoricsGraphNs532.combinatorics_graph_prop_lem_428 core_arithmetic_eq_lem_15176 σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (h_diff_hyp_104 d)).2 E' h_exp_le_hyp_114).1
  have h_step_hyp_33862 : PolynomialRingsNs1248 D (S.w d) (S.δ d) ((u ∘ h_step_hyp_7516) ∘ σ') = PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (h_step_hyp_7516 * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have h_step_hyp_52054 := h_step_hyp_19972 K F D (u ∘ h_step_hyp_7516) core_arithmetic_eq_lem_15176 S q0 q hB hF0 h_diff_hyp_104 d σ' E E' hσ' hE h_exp_le_hyp_114
  rw [h_supp_mem_hyp_58, ← h_zmod_eq_hyp_14] at h_step_hyp_52054
  simp only [nu_2, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at h_step_hyp_52054
  have h_val_hyp_36 : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.polynomial_rings_lt_lem_158 ((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 / (u ∘ h_step_hyp_7516) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => core_arithmetic_eq_lem_15176.ne i))
        (core_arithmetic_eq_lem_15176.ne 0)
    set c := S.polynomial_rings_lt_lem_158 ((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 / (u ∘ h_step_hyp_7516) 0) with h_step_hyp_13634
    have ha : S.polynomial_rings_lt_lem_158 E ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_hyp_4904
    have hb : S.polynomial_rings_lt_lem_158 (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.polynomial_rings_lt_lem_158 2 ≠ 0 := fun h2 => by rw [h2] at polynomial_rings_mem_of_mvpoly_poly_lem_170; simp [matrixLinearDef_900] at polynomial_rings_mem_of_mvpoly_poly_lem_170
    have key := CombinatoricsGraphNs532.log_le_lem_1164 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) h_step_hyp_52054
    rw [CombinatoricsGraphNs532.card_eq_lem_550 (mul_ne_zero hc (pow_ne_zero _ hb)),
      CombinatoricsGraphNs532.artin_galois_le_lem_1172 hc (pow_ne_zero _ hb), CombinatoricsGraphNs532.card_eq_lem_550 hb,
      CombinatoricsGraphNs532.artin_galois_le_lem_1172 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      CombinatoricsGraphNs532.card_eq_lem_550 ht, CombinatoricsGraphNs532.card_eq_lem_550 (mul_ne_zero hc (pow_ne_zero _ ha)),
      CombinatoricsGraphNs532.artin_galois_le_lem_1172 hc (pow_ne_zero _ ha), CombinatoricsGraphNs532.card_eq_lem_550 ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply CombinatoricsGraphNs532.abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).mpr h_step_hyp_4904)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have matrix_linear_le_lem_250 := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at matrix_linear_le_lem_250
  have hp : ∏ i, ((u ∘ h_step_hyp_7516) ∘ σ') i = ∏ i, (u ∘ h_step_hyp_7516) i := Equiv.prod_comp σ' (u ∘ h_step_hyp_7516)
  have h_deriv_hyp_28 : ((u ∘ h_step_hyp_7516) ∘ σ') 0 = (u ∘ h_step_hyp_7516) 0 := by simp [hσ']
  have h_step_hyp_37684 : S.w d ((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0) =
      S.w d ((∏ i, ((u ∘ h_step_hyp_7516) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ h_step_hyp_7516) ∘ σ') 0) := by
    rw [hp, h_deriv_hyp_28]; simp only [map_mul, map_div₀, map_pow, h_val_hyp_36]
  have hle : S.w d (((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0) ^ 7) ≤
      PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    rw [map_pow, h_step_hyp_37684, ← h_step_hyp_33862]; exact hN'
  have hlg : matrixLinearDef_900 (S.w d (((∏ i, (u ∘ h_step_hyp_7516) i) ^ 2 * E ^ 7 / (u ∘ h_step_hyp_7516) 0) ^ 7)) =
      matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (h_step_hyp_40530 K F D u hu S q0 q hB hF0 h_diff_hyp_104 d).symm
  exact CombinatoricsGraphNs532.combinatorics_graph_le_lem_2172 ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end Arithmetic2.LevelSeven
