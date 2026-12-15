module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.MatrixLinear.CoreMvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [discrLogAbsDef_6]
  linarith

private theorem log_height_ne_zero_lem_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem finrank_le_lem_26 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * logHeightFinrankDef_2 x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc artinGaloisDef (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * logHeightFinrankDef_2 x := by rw [Real.log_pow]; rfl

private theorem core_arithmetic_le_lem_1650 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b d k : ℕ} (hb : 2 ≤ b) (hd : d ≤ b)
    (hk : k ≤ b) : 5 * k * (d + 1) * b ≤ G b := by
  have h4 : (b + 2) ^ 4 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 5 * k * (d + 1) * b ≤ (b + 2) ^ 4 := by
    have h1 : 5 * k * (d + 1) * b ≤ 5 * b * (b + 1) * b := by gcongr
    have e1 : 5 * b * (b + 1) * b = 5 * b ^ 3 + 5 * b ^ 2 := by ring
    have e2 : (b + 2) ^ 4 = b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16 := by ring
    omega
  exact hp.trans (h4.trans (hG.2 b))

private theorem witt_subspace_le_lem_676 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b K : ℕ} (hK : K ≤ G b) :
    G K + 1 ≤ G^[99] b := by
  have hlt : ∀ x, x < G x := fun x => (Nat.lt_succ_self x).trans_le
    ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 x)))
  have coreArithmeticDef_2274 : id ≤ G := fun x => (hlt x).le
  calc G K + 1 ≤ G (G K) := hlt _
    _ ≤ G^[3] b := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact hG.1 (hG.1 hK)
    _ ≤ G^[96] (G^[3] b) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 96 _
    _ = G^[99] b := (Function.iterate_add_apply G 96 3 b).symm

theorem witt_subspace_eq_lem_1614 : IsWittSubspaceEqPred1278 := by
  intro G G' hL h_eq_hyp_5490 d ι κ _ _ n s k hn hk
  set b := d + card ι + card κ + n + s + k with h_step_hyp_47810
  set c := 5 * k * (d + 1) with h_step_hyp_13634
  have hc : 0 < c := by positivity
  have abs_eq_lem_1206 : k ≤ b := by omega
  have hK : c * b ≤ G b := core_arithmetic_le_lem_1650 hL.1 (by omega) (by omega) abs_eq_lem_1206
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have h_le_hyp_14978 : k ≤ c * b := hcb k abs_eq_lem_1206
  have hC := h_eq_hyp_5490 d ι κ n s (c * b) (hcb _ (by omega)) (hcb _ (by omega)) (hcb _ (by omega)) hn
    (hcb _ (by omega)) (hcb _ (by omega))
  set Q : ℝ := (G (c * b) : ℝ)
  have h_ne_zero_hyp_604 : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    have h : ((G (c * b) : ℕ) : ℝ) + 1 ≤ G' b := by
      exact_mod_cast (witt_subspace_le_lem_676 hL.1 hK).trans (hL.2 b)
    exact h
  intro F _ _ hd J z r u g τ γ M h_le_hyp_15032 hz hr hg hM h_matrix_hyp_10
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := discr_abs_le_lem_18 F
  have h_eq_hyp_2196 := scale _ h_le_hyp_15032
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_step_hyp_13634]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_4674 : J ≤ c * J := by nlinarith
  have h_le_hyp_774 : (k : ℝ) ≤ b := by exact_mod_cast abs_eq_lem_1206
  have h_le_hyp_3118 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * discrLogAbsDef_6 F ≤ (Q + 1) * discrLogAbsDef_6 F := by nlinarith
      have e : discrLogAbsDef_6 F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_le_hyp_14978, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := log_height_ne_zero_lem_4 ((r i).coeff a)
      have h2 : Q * logHeightFinrankDef_2 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_le_hyp_4674)
    (fun j hj => by
      obtain ⟨hg1, h_le_hyp_8336, hγ⟩ := hg j hj
      have hn1 : artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ d * logHeightFinrankDef_2 (z (u j)) := by
        have := finrank_le_lem_26 (z (u j))
        rwa [hd] at this
      have matrix_linear_eq_lem_13028 : logHeightFinrankDef_2 (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_le_hyp_14978, ?_, div_nonneg h_le_hyp_8336 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left matrix_linear_eq_lem_13028 core_arithmetic_exists_lem_828]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) / c := by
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
  exact ⟨p, hp, σ, h_not_hyp_164, lt_of_le_of_lt h_le_hyp_14978 hkp, hnorm, fun Q hQ' =>
    hG Q (Arithmetic2.WittSubspaceWeightNs10.Core.matrix_linear_le_of_prime_lem_30 p _ n h_le_hyp_14978 hcpos _ _ γ _ s hQ')⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
