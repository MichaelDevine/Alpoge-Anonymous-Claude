import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearEqPart3
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix
theorem matrix_linear_eq_lem_3078 : MatrixLinearNs180 := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with h_step_hyp_53260
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [h_step_hyp_53260]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have h_le_hyp_11888 : (n : ℤ) ≤ X := by rw [h_step_hyp_53260]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [h_step_hyp_53260]; nlinarith
  have h_step_hyp_27468 : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [h_step_hyp_53260, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_card_eq_hyp_30 : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ h_step_hyp_61424 h_step_hyp_27468 _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have h_step_hyp_23680 : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := h_step_hyp_23680.to_subtype
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' ℚ (fun r : R => submoduleDef_248 (r : IsPolynomialRingsEqPred490 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → IsPolynomialRingsEqPred490 n ℤ := fun k => ((a k : R) : IsPolynomialRingsEqPred490 n ℤ) with h_eq_hyp_2206
  have h_mem_hyp_1526 : ∀ k, rr k ∈ R := fun k => (a k).2
  have h_lin_indep_hyp_58 : LinearIndependent ℚ (fun k => submoduleDef_248 (rr k)) := hli
  have h_card_hyp_152 : Fintype.card κ ≤ n := by
    have := h_lin_indep_hyp_58.fintype_card_le_finrank
    simpa using this
  have h_card_le_hyp_352 : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast h_card_hyp_152 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans h_le_hyp_11888
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← matrix_linear_eq_of_matrix_lem_150 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply matrix_linear_eq_zero_of_lin_indep_sum_lem_8 rr h_lin_indep_hyp_58 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with h_step_hyp_1450
  set v : Fin n → IsPolynomialRingsEqPred490 n ℤ := fun j i => Pm i j with core_arithmetic_eq_lem_15176
  have h_eq_hyp_2550 : A * Pm = 0 := matrix_det_eq_zero_lem_12 A
  have artin_galois_le_lem_3434 : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun h_eq_hyp_2550 k) j
    simpa [Matrix.mul_apply, dotProduct, hA, core_arithmetic_eq_lem_15176] using this
  have h_supp_mem_hyp_58 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : submoduleDef_248 r ∈ Submodule.span ℚ (Set.range (fun k => submoduleDef_248 (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => submoduleDef_248 (r : IsPolynomialRingsEqPred490 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← h_mem_hyp_2074] at h
      exact h
    rw [dotProduct_comm]
    exact matrix_linear_eq_zero_of_submodule_lem_16 rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact artin_galois_le_lem_3434 k j)
  have h_log_hyp_526 : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (h_mem_hyp_1526 k) i).trans (by exact_mod_cast hBX)
  have h_abs_le_hyp_24 : ∀ i k, |Aᵀ i k| ≤ X := fun i k => h_log_hyp_526 k i
  have h_step_hyp_60686 : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := card_abs_le_of_matrix_lem_18 A Aᵀ X X h_log_hyp_526 h_abs_le_hyp_24 k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have h_le_hyp_8760 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          card_abs_le_of_matrix_lem H _ h_le_hyp_8760 h_step_hyp_60686 k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact matrix_linear_le_lem_1922 h_card_hyp_152 h_le_hyp_11888 hX1
      _ ≤ X ^ (n + 3 * n) := deriv_coeff_nat_deg_le_lem_6 n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := det_card_le_of_matrix_lem_32 H _ h_step_hyp_60686
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact matrix_linear_le_lem_1922 h_card_hyp_152 h_le_hyp_11888 hX1
      _ ≤ X ^ (n + 3 * n) := deriv_coeff_nat_deg_le_lem_6 n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          card_abs_le_of_matrix_lem_18 _ _ _ _ h_abs_le_hyp_24 hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          card_abs_le_of_matrix_lem_18 _ _ _ _ hM1 h_log_hyp_526 i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [h_step_hyp_1450, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg h_step_hyp_61424 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => h_supp_mem_hyp_58 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (h_card_eq_hyp_30 (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (h_mem_hyp_1526 k)
      simpa [Matrix.mulVec, dotProduct, hA, matrix_linear_eq_lem_12544, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := matrix_det_eq_lem_318 A x hAx
    have hsum : ∑ j, x j • card_iff_lem_18 (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, matrix_linear_eq_lem_12544, core_arithmetic_eq_lem_15176, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • card_iff_lem_18 (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K h_le_hyp_9416 hK hnd
    obtain ⟨N, val_fld_4070, h_le_hyp_4398, h_step_hyp_62530⟩ := matrix_linear_exists_of_abs_lem_18 R v h_supp_mem_hyp_58 K hK hnd (X ^ (4 * n + 5)) X (by positivity) h_step_hyp_61424
      hvb (fun i j => (h_le_hyp_9416 i j).trans hBX)
    refine ⟨N, val_fld_4070, ?_, h_step_hyp_62530⟩
    have hfin := matrix_linear_le_lem_90 n X hX2 h_le_hyp_11888
    have := (h_le_hyp_4398.trans hfin).trans (h_card_eq_hyp_30 (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this
end PureShimura.CoreArithmeticNs3740
