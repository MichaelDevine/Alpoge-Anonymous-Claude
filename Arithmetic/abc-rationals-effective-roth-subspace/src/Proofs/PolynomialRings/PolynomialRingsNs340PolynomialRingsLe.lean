import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem polynomial_rings_le_lem_1450 {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(polynomialRingsDef_386 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (polynomialRingsDef_386 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold polynomialRingsDef_386; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem polynomial_rings_le_lem_142 (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (h_le_hyp_8336 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (mvpolyPolyDef_168 n k γ i : ℝ) ≤ polynomialRingsDef_386 n k * γ i + (n + 1) * k ∧
      mvpolyPolyDef_168 n k γ i ≤ 3 * k ^ 5 := by
  have hc := polynomial_rings_le_lem_1450 (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold mvpolyPolyDef_168
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (polynomialRingsDef_386 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold mvpolyPolyDef_168
    omega

theorem polynomial_rings_le_of_mvpoly_poly_lem_156 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {IsAbsExistsPred382 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (matrix_eq_zero_lem_168 : 0 < J) (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (mvpolyPolyDef_696 n k τ l : ℝ) ≤ polynomialRingsDef_386 n k * τ l + 1 ∧
      mvpolyPolyDef_696 n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (polynomialRingsDef_386 n k : ℝ) * γ i + n
      * k ≤ mvpolyPolyDef_168 n k γ i ∧
      n * k + mvpolyPolyDef_168 n k γ i ≤ wittSubspaceDef_180 n k ∧
      mvpolyPolyAbsDef_38 n k * mvpolyPolyDef_168 n k γ i ≤ polynomialRingsDef_254 k γ i) ∧
    4 * wittSubspaceDef_180 n k + 2 * k ≤ polynomialRingsDef_1110 k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (polynomialRingsDef_386 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold polynomialRingsDef_386; push_cast; ring
  have hE : wittSubspaceDef_180 n k = 12 * ((n + 1) * k ^ 5) := by unfold wittSubspaceDef_180 polynomialRingsDef_386; ring
  have h_step_hyp_51584 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h_log_height_finrank_le_hyp, hτ⟩ := hC.1 l
    have combinatorics_graph_ne_zero_lem_98 : 0 ≤ Arithmetic2.artinGaloisDef (z l) := Real.log_nonneg (le_max_left _ _)
    have h_le_hyp_8702 : 0 ≤ τ l := by nlinarith
    refine ⟨h_le_hyp_8702, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (polynomialRingsDef_386 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, h_le_hyp_8336, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (Arithmetic2.artinGaloisDef (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have combinatorics_graph_ne_zero_lem_98 : 0 ≤ Arithmetic2.artinGaloisDef (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ matrix_eq_zero_lem_168]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h_le_hyp_5806 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, val_fld_5152⟩ := polynomial_rings_le_lem_142 hk hnk h_le_hyp_8336 h_le_hyp_5806
    refine ⟨h_le_hyp_8336, h_le_hyp_5806, ?_, ?_, ?_⟩
    · unfold mvpolyPolyDef_168
      push_cast
      linarith [Nat.le_ceil ((polynomialRingsDef_386 n k : ℝ) * γ i)]
    · have hc := polynomial_rings_le_lem_1450 (n := n) h_le_hyp_5806
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold mvpolyPolyDef_168
      omega
    · have val_fld_3162 : (mvpolyPolyDef_168 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast val_fld_5152
      have hA : 1 / (polynomialRingsDef_386 n k : ℝ) * mvpolyPolyDef_168 n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (mvpolyPolyDef_168 n k γ i : ℝ) ≤ polynomialRingsDef_386 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * polynomialRingsDef_386 n k := by rw [hr]; field_simp
      have hB : polynomialRingsDef_998 k * mvpolyPolyDef_168 n k γ i ≤ 1 / (4 * k) :=        by
        calc polynomialRingsDef_998 k * mvpolyPolyDef_168 n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold polynomialRingsDef_998; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold mvpolyPolyAbsDef_38 polynomialRingsDef_254
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold polynomialRingsDef_464; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold polynomialRingsDef_1110
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end ExplicitBounds.PolynomialRingsNs340
