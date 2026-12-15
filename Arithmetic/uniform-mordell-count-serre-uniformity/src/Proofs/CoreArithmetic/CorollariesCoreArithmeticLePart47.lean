module
public import Proofs.CoreArithmetic.CorollariesDeriv94

@[expose] public section

namespace Corollaries

open PowerSeries

private def IsCoreArithmeticLePred304 (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma core_arithmetic_le_lem_450 (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    IsCoreArithmeticLePred304 N a ≤ IsCoreArithmeticLePred304 N b := by
  unfold IsCoreArithmeticLePred304; split_ifs <;> omega

private lemma core_arithmetic_le_lem_1784 (N : ℕ) (a b : ℤ) :
    IsCoreArithmeticLePred304 N a + IsCoreArithmeticLePred304 N b ≤ IsCoreArithmeticLePred304 N (a + b) := by
  unfold IsCoreArithmeticLePred304; split_ifs <;> omega

private def CoreArithmeticNs348 (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, IsPolyPolyExistsPred2 H (IsCoreArithmeticLePred304 N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def IsPolyLePred4 (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section PolynomialRingsStruct454

variable {H N M : ℕ} (hW : IsPolyLePred6) (hH : 2 ≤ H)
include hW hH

private lemma CoreArithmeticNs348.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : CoreArithmeticNs348 H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    CoreArithmeticNs348 H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := core_arithmetic_le_lem_450 N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma CoreArithmeticNs348.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : CoreArithmeticNs348 H N M d c A)
    (hB : CoreArithmeticNs348 H N M d' c' B) :
    CoreArithmeticNs348 H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_52186, -⟩ := hW H hH
  intro k hk
  have := h_step_hyp_52186 A B (fun i => IsCoreArithmeticLePred304 N ((i : ℤ) - d) + c)
    (fun j => IsCoreArithmeticLePred304 N ((j : ℤ) - d') + c')
    (fun k => IsCoreArithmeticLePred304 N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := core_arithmetic_le_lem_1784 N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma CoreArithmeticNs348.add {dA h_le_hyp_2858 coreArithmeticDef_2748 artinGaloisDef_92 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : CoreArithmeticNs348 H N M dA coreArithmeticDef_2748 A) (hB : CoreArithmeticNs348 H N M h_le_hyp_2858 artinGaloisDef_92 B)
    (h_sum_le_hyp_20 : d ≤ dA) (h_step_hyp_38314 : d ≤ h_le_hyp_2858) (h_step_hyp_61688 : coreArithmeticDef_2748 ≤ c) (h_eq_hyp_5226 : artinGaloisDef_92 ≤ c) :
    CoreArithmeticNs348 H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH h_sum_le_hyp_20 h_step_hyp_61688
  have hB' := hB.mono hW hH h_step_hyp_38314 h_eq_hyp_5226
  obtain ⟨-, -, -, -, -, matrix_linear_le_lem_250, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact matrix_linear_le_lem_250 _ _ _ (hA' n hn) (hB' n hn)

private lemma CoreArithmeticNs348.core_arithmetic_prop_lem_12 {dA h_le_hyp_2858 coreArithmeticDef_2748 artinGaloisDef_92 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : CoreArithmeticNs348 H N M dA coreArithmeticDef_2748 A) (hB : CoreArithmeticNs348 H N M h_le_hyp_2858 artinGaloisDef_92 B)
    (h_sum_le_hyp_20 : d ≤ dA) (h_step_hyp_38314 : d ≤ h_le_hyp_2858) (h_step_hyp_61688 : coreArithmeticDef_2748 ≤ c) (h_eq_hyp_5226 : artinGaloisDef_92 ≤ c) :
    CoreArithmeticNs348 H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH h_sum_le_hyp_20 h_step_hyp_61688
  have hB' := hB.mono hW hH h_step_hyp_38314 h_eq_hyp_5226
  obtain ⟨-, -, -, -, -, matrix_linear_le_lem_250, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact matrix_linear_le_lem_250 _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma CoreArithmeticNs348.IsPolyLePred4 {k : ℤ} (hk : k.natAbs ≤ H) :
    CoreArithmeticNs348 H N M 0 1 (IsPolyLePred4 k) := by
  obtain ⟨-, witt_subspace_eq_zero_lem_174, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [Corollaries.IsPolyLePred4, coeff_C]
  split_ifs with h
  · subst h
    simpa [IsCoreArithmeticLePred304] using hconst k hk
  · exact witt_subspace_eq_zero_lem_174 _

private lemma CoreArithmeticNs348.X : CoreArithmeticNs348 H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, witt_subspace_eq_zero_lem_174, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [IsCoreArithmeticLePred304] using hconst 1 (by omega)
  · exact witt_subspace_eq_zero_lem_174 _

private lemma CoreArithmeticNs348.mvpoly_poly_deriv_mem_lem {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : CoreArithmeticNs348 H N M d c A) (core_arithmetic_eq_lem_15176 : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (h_abs_hyp_8 : N ≤ H) :
    CoreArithmeticNs348 H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, witt_subspace_eq_zero_lem_174, -, -, -, -, -, h_eq_hyp_7226, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [core_arithmetic_eq_lem_15176 _ h, zero_mul]
    exact witt_subspace_eq_zero_lem_174 _
  · have hb := h_eq_hyp_7226 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end PolynomialRingsStruct454

private lemma deriv_coeff_eq_zero_of_poly_lem {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (core_arithmetic_eq_lem_15176 : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, core_arithmetic_eq_lem_15176 (n + 1) (by omega), zero_mul]

private lemma poly_deriv_eq_lem_20 (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    derivDef_94 (j₀ : Polynomial ℚ) ψ =
      (IsPolyLePred4 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          IsPolyLePred4 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (IsPolyLePred4 a + X)) * (X * (IsPolyLePred4 a + X))) *
          ((ψ * (IsPolyLePred4 a + ψ)) * (ψ * (IsPolyLePred4 a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (IsPolyLePred4 1728 * IsPolyLePred4 g + IsPolyLePred4 b * ψ + ψ * ψ) *
          ((X * (IsPolyLePred4 a + X)) * (X * (IsPolyLePred4 a + X))) -
        derivative ψ * derivative ψ *
          (IsPolyLePred4 1728 * IsPolyLePred4 g + IsPolyLePred4 b * X + X * X) *
          ((ψ * (IsPolyLePred4 a + ψ)) * (ψ * (IsPolyLePred4 a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [derivDef_94, IsPolyLePred4] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem core_arithmetic_le_lem_2344 : IsCoreArithmeticEqPred2056 := by
  intro hW H N j₀ φ hj hN hH h_abs_hyp_8 h0 h1 hk
  have h_step_hyp_49376 : 2 ≤ H := by omega
  obtain ⟨hmono, witt_subspace_eq_zero_lem_174, h_le_hyp_11880, -⟩ := hW H h_step_hyp_49376
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with h_step_hyp_45494
  have core_arithmetic_eq_lem_15176 : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [h_step_hyp_45494, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : CoreArithmeticNs348 H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [h_step_hyp_45494, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact witt_subspace_eq_zero_lem_174 _
      · rw [h1]
        simpa [IsCoreArithmeticLePred304] using h_le_hyp_11880
      · have := hk n h2 hnN
        convert this using 2
        unfold IsCoreArithmeticLePred304
        split_ifs <;> omega
    · exact witt_subspace_eq_zero_lem_174 _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have h_mem_hyp_3926 : N ≤ H := by omega
  have h_step_hyp_30480 := hψ.mvpoly_poly_deriv_mem_lem hW h_step_hyp_49376 core_arithmetic_eq_lem_15176 hNM h_mem_hyp_3926
  have hv1 := deriv_coeff_eq_zero_of_poly_lem core_arithmetic_eq_lem_15176
  have h_step_hyp_43548 := h_step_hyp_30480.mvpoly_poly_deriv_mem_lem hW h_step_hyp_49376 hv1 hNM h_mem_hyp_3926
  have h_step_hyp_42088 := h_step_hyp_43548.mvpoly_poly_deriv_mem_lem hW h_step_hyp_49376 (deriv_coeff_eq_zero_of_poly_lem hv1) hNM h_mem_hyp_3926
  obtain ⟨a, b, g, h_step_hyp_10228⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases h_step_hyp_10228 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases h_step_hyp_10228 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases h_step_hyp_10228 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : CoreArithmeticNs348 H N (N + 1) 1 1 X := CoreArithmeticNs348.X hW h_step_hyp_49376
  have hA : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 a) := CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 ha
  have hB : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 b) := CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 hb
  have hG : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 g) := CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 hg
  have h1728 : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 1728) :=
    CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 (by norm_num; omega)
  have h2 : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 2) :=
    CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 (by norm_num; omega)
  have h3 : CoreArithmeticNs348 H N (N + 1) 0 1 (IsPolyLePred4 3) :=
    CoreArithmeticNs348.IsPolyLePred4 hW h_step_hyp_49376 (by norm_num; omega)
  have hD := CoreArithmeticNs348.core_arithmetic_prop_lem_12 hW h_step_hyp_49376 (-2) 7
    (h2.mul hW h_step_hyp_49376 hM (h_step_hyp_30480.mul hW h_step_hyp_49376 hM h_step_hyp_42088))
    (h3.mul hW h_step_hyp_49376 hM (h_step_hyp_43548.mul hW h_step_hyp_49376 hM h_step_hyp_43548)) (by omega) (by omega) (by omega) (by omega)
  have h_eq_hyp_7576 := hXs.mul hW h_step_hyp_49376 hM
    (CoreArithmeticNs348.add hW h_step_hyp_49376 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have h_step_hyp_49020 := hψ.mul hW h_step_hyp_49376 hM
    (CoreArithmeticNs348.add hW h_step_hyp_49376 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have h_eq_hyp_8076 := h_eq_hyp_7576.mul hW h_step_hyp_49376 hM h_eq_hyp_7576
  have h_eq_hyp_7324 := h_step_hyp_49020.mul hW h_step_hyp_49376 hM h_step_hyp_49020
  have val_fld_5822 := (hD.mul hW h_step_hyp_49376 hM h_eq_hyp_8076).mul hW h_step_hyp_49376 hM h_eq_hyp_7324
  have h_cont_hyp_150 := h1728.mul hW h_step_hyp_49376 hM hG
  have h_step_hyp_38968 := CoreArithmeticNs348.add hW h_step_hyp_49376 0 4
    (CoreArithmeticNs348.add hW h_step_hyp_49376 0 3 h_cont_hyp_150 (hB.mul hW h_step_hyp_49376 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW h_step_hyp_49376 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := CoreArithmeticNs348.add hW h_step_hyp_49376 0 4
    (CoreArithmeticNs348.add hW h_step_hyp_49376 0 3 h_cont_hyp_150 (hB.mul hW h_step_hyp_49376 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW h_step_hyp_49376 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have h_step_hyp_13094 := h_step_hyp_30480.mul hW h_step_hyp_49376 hM h_step_hyp_30480
  have val_fld_6406 := ((h_step_hyp_13094.mul hW h_step_hyp_49376 hM h_step_hyp_13094).mul hW h_step_hyp_49376 hM h_step_hyp_38968).mul hW h_step_hyp_49376 hM h_eq_hyp_8076
  have val_fld_5644 := (h_step_hyp_13094.mul hW h_step_hyp_49376 hM hQx).mul hW h_step_hyp_49376 hM h_eq_hyp_7324
  have core_arithmetic_eq_lem_7230 := CoreArithmeticNs348.core_arithmetic_prop_lem_12 hW h_step_hyp_49376 2 27
    (CoreArithmeticNs348.add hW h_step_hyp_49376 2 26 val_fld_5822 val_fld_6406 (by omega) (by omega) (by omega) (by omega))
    val_fld_5644 (by omega) (by omega) (by omega) (by omega)
  rw [poly_deriv_eq_lem_20 j₀ a b g h_step_hyp_10228 ψ]
  refine hmono _ _ _ ?_ (core_arithmetic_eq_lem_7230 (N + 1) le_rfl)
  unfold IsCoreArithmeticLePred304
  split_ifs <;> omega

end Corollaries
