import Proofs.MvPolynomial.MvpolyMatrixDet74

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_956
open aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial

theorem aux_lem_12545 (g M : ℕ) (hM : 0 < M) : matrixRingHomCoprimeDef_3 g M hM := by
  obtain ⟨hdesc, h_step_23765⟩ := aux_lt_lem_1123 aux_lem_20757
    aux_lem_13616 aux_lem_6680 aux_lem_5023
    aux_lem_1790 aux_lem_5988
    (fun g M => aux_lem_15564 (g := g) (M := M)) aux_lem_6401
    aux_lem_11914 (fun g M => aux_lem_32033 (g := g) (M := M))
    aux_lem_5401 aux_lem_32180 aux_lem_17862
  exact aux_lem_15627 aux_lem_28727 g M hM (hdesc g M) (h_step_23765 g M hM)

theorem aux_eq_lem_7901 {L : ℕ} (hL : 0 < L) (y : ℤ) : ∃ (a : Fin L) (p : ℤ), y = (a : ℕ) + L * p := by
  have hz : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_lt_of_pos y hz
  have h2 := Int.emod_nonneg y hz.ne'
  refine ⟨⟨(y % L).toNat, by omega⟩, y / L, ?_⟩
  show y = ((y % L).toNat : ℤ) + _
  rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]

theorem aux_lem_21253 : ringHomComplexDef_12 := by
  intro g
  obtain ⟨M₂, p₂, h₂⟩ := aux_lem_12911 g
  refine ⟨4 * M₂, by positivity, fun L hL hd σ k hk τ hτ => ?_⟩
  have aux_sym_5663 : 4 ∣ L := dvd_trans ⟨M₂, rfl⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, aux_sym_6527⟩ := aux_eq_lem_7901 (L := 2 * L ^ 2) (by positivity) k
  have h_step_38411 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast aux_sym_6527
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, eq_of_complex_lem_256, map_zpow₀, hk, ← eq_of_complex_lem_256, mul_div_assoc]
  have h_step_21305 : σ (complexExpDef_8 L 1) = complexExpDef_8 L k' := by
    have e1 : complexExpDef_8 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [complexExpDef_8, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, complexExpDef_8, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_step_38411]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (complexExpDef_8 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [complexExpDef_8] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : complexExpDef_8 L k' = complexExpDef_8 L 1 ^ k' := by
      rw [complexExpDef_8, complexExpDef_8, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_step_21305, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := aux_lem_23465 g L hL k' hcop
  have hε : ∀ c : aux_sym_10374 g L, complexExpSumDef_5 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := aux_lem_4083 g L hL aux_sym_5663 τ hτ
  have hχ' : ∀ c ∈ T, matrixComplexDef_138 L τ c ≠ 0 := by
    rw [mvpolyComplexFinsetDef_19, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [aux_sym_5297] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := h₂ L hL (dvd_trans ⟨4, by ring⟩ hd)
    (fun c => σ (matrixComplexDef_138 L τ (w.symm c)) / complexExpSumDef_5 L k' (w.symm c))
    (fun P hP => by
      have := aux_lem_12545 g L hL σ k' hcop h_step_21305 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, aux_lem_11605 g L hL k' aux_sym_5663 hcop w hw T hT, by
      rw [mvpolyComplexFinsetDef_19, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (matrixComplexDef_138 L τ c) = complexExpSumDef_5 L k' c * (s * matrixComplexDef_138 L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, aux_sym_5297] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => aux_eq_lem_7901 hL (-y (.inr j))
    choose b q hq using fun j => aux_eq_lem_7901 hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_step_38291 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AuxNs196 g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [aux_eq_lem_7111 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      aux_eq_lem_7111 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_step_38291]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_step_38411),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [complexExpSumDef_5, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_step_38291, yr, hw, auxDef_13416]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end aux_sym_9078.aux_sym_956
