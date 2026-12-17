module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Height AuxNs1303

private theorem of_prime_finset_lem_3 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (finsetProdDef_21 S A : ℤ) ∣ A := by
  unfold finsetProdDef_21
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' aux_sym_8036
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr aux_sym_8036)).pow

private theorem lt_of_prime_finset_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < finsetProdDef_21 S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem aux_le_lem_1096 {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    aux_sym_5167.aux_sym_17 x ≤ 2 * Real.log N + 1 := by
  unfold aux_sym_5167.aux_sym_17
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have aux_sym_5417 : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at aux_sym_5417
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem le_of_prime_finset_lem_5 (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = finsetProdDef_21 S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, aux_sym_5167.aux_sym_17 (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (finsetProdDef_21 S A : ℤ) with hu
  have h_step_51935 : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have h_step_35682 : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have h_step_4220 : 0 < u := by rw [hu]; exact_mod_cast lt_of_prime_finset_lem hS A
  have h_step_16750 : u ∣ A := of_prime_finset_lem_3 hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := h_step_16750
  have aux_sym_1520 : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := aux_sym_1520
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have h_step_20222 : l * B + m * u = 1 := by
    have aux_sym_2075 : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * aux_sym_2075
  have h_step_17229 : 0 ≤ l := Int.emod_nonneg b h_step_4220.ne'
  have hlu : l < u := Int.emod_lt_of_pos b h_step_4220
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have h_step_44549 : A₁ ≠ 0 := by
    rintro rfl
    exact h_step_51935 (by rw [hA₁, mul_zero])
  have h_step_24733 : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos h_step_4220]
  have h_step_42387 : 1 ≤ |A₁| := Int.one_le_abs h_step_44549
  have h_step_33724 : u ≤ |A| := by nlinarith
  have h_step_50383 : |A₁| ≤ |A| := by nlinarith
  have h_step_9677 : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos h_step_4220]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], h_step_35682, hcop, ?_, rfl, hA₁, h_step_20222, h_step_17229, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have aux_sym_3389 : |A| ≤ 2 * (N : ℤ) := by linarith
    have aux_sym_8407 : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_step_35682]; linarith
    have aux_sym_6691 : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_step_4220]; linarith
    have aux_sym_5404 : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have aux_sym_9087 : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg h_step_17229]; linarith
    have aux_sym_7089 : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine aux_le_lem_1096 hN1 ?_
    fin_cases i
    exacts [aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089]

theorem aux_lem_7761 : primeFinsetDef_2 := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ := le_of_prime_finset_lem_5 X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, h_step_256⟩⟩
  unfold finsetDef_112
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩

end aux_sym_5167.aux_sym_6953
