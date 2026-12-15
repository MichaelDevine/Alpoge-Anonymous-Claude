import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Fintype (card)

private theorem witt_subspace_le_lem_236 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem polynomial_rings_le_lem_1534 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem core_arithmetic_le_lem_6780 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := witt_subspace_le_lem_236 hS.1 y
  have coreArithmeticDef_2274 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (witt_subspace_le_lem_236 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (polynomial_rings_le_lem_1534 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem polynomial_rings_le_lem_1680 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := core_arithmetic_le_lem_6780 hS y
  nlinarith

private theorem matrix_linear_le_lem_2 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have prop_fld_1940 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have matrix_linear_eq_lem_9940 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [matrix_linear_eq_lem_9940]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have matrix_linear_eq_lem_662 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [matrix_linear_eq_lem_662, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem witt_subspace_le_lem_258 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (matrix_linear_le_lem_2 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (core_arithmetic_le_lem_6780 hS y)))

private theorem polynomial_rings_eq_zero_lem_354 (F : Type) [Field F] [NumberField F] : logNorm (0 : 𝓞 F) = 0 := by
  simp [logNorm, Arithmetic2.artinGaloisDef]

theorem polynomial_rings_eq_lem_180 : IsWittSubspaceEqPred780 := by
  intro h_eq_hyp_9320 a G G' hS h_eq_hyp_5490 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_step_hyp_61354
  set b := y + k with h_step_hyp_47810
  set c := 4 * k with h_step_hyp_13634
  have hc : 0 < c := by omega
  have abs_eq_lem_1206 : k ≤ b := by omega
  have h_le_hyp_14978 : k ≤ c * b := abs_eq_lem_1206.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_hyp_17542 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := witt_subspace_le_lem_258 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with h_step_hyp_17932
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M polynomial_rings_eq_lem_5442 hz hr hg hM h_matrix_hyp_10
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_step_hyp_28838⟩ := h_eq_hyp_9320 F
  have val_fld_5668 : 1 ≤ mvpolyPolyIdealDef_30 (G y) F := (h_step_hyp_28838 (G y)).1
  have hmono : mvpolyPolyIdealDef_30 (G y) F ≤ mvpolyPolyIdealDef_30 (G' y) F := (h_step_hyp_28838 (G y)).2.2 _ (polynomial_rings_le_lem_1680 hS y)
  have h_le_hyp_7098 := scale _ polynomial_rings_eq_lem_5442
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_step_hyp_13634]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_le_hyp_4674 : J ≤ c * J := by nlinarith
  have h_le_hyp_774 : (k : ℝ) ≤ b := by exact_mod_cast abs_eq_lem_1206
  have h_le_hyp_3118 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_finrank_le_hyp_52 : ((c * b + 2 : ℕ) : ℝ) ^ G y * mvpolyPolyIdealDef_30 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_step_hyp_17932]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_eq_hyp_5490 F ι κ n s y (c * b) (c * J) le_rfl h_step_hyp_17542 hn (by exact_mod_cast h_finrank_le_hyp_52)
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, h_step_hyp_34084⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_le_hyp_14978, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHeightFinrankDef_2 ((r i).coeff a) := Arithmetic2.WittSubspaceNs70.log_height_ne_zero_lem_4 _
      have h2 : (Q : ℝ) * logHeightFinrankDef_2 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_le_hyp_4674)
    (fun j hj => by
      obtain ⟨hg1, h_le_hyp_8336, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_le_hyp_14978, fun h0 => ?_, div_nonneg h_le_hyp_8336 hcpos.le, ?_⟩
      · rw [h0, polynomial_rings_eq_zero_lem_354, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm (z (u j)) / (c * J)) = (g j * (logNorm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_le_hyp_3118]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_le_hyp_774 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_le_hyp_3118]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_le_hyp_4674 h_lt_hyp_1466.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_not_hyp_164, lt_of_le_of_lt h_le_hyp_14978 hkp, fun P hP =>
    h_step_hyp_34084 P (Arithmetic2.WittSubspaceWeightNs10.Core.matrix_linear_le_of_prime_lem_30 p _ n h_le_hyp_14978 hcpos _ _ γ _ s hP)⟩

end Arithmetic2.RelativeForm
