module
public import Proofs.AbelianHeights.DataWittPoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Height SharpForm

private theorem witt_subspace_dvd_of_prime_lem_6 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (padicValProdDef S A : ℤ) ∣ A := by
  unfold padicValProdDef
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' coeff_ne_zero_of_val_lem
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr coeff_ne_zero_of_val_lem)).pow

private theorem witt_subspace_lt_of_prime_lem_2 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < padicValProdDef S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem log_le_of_abs_lem_2 {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    Arithmetic2.artinGaloisDef x ≤ 2 * Real.log N + 1 := by
  unfold Arithmetic2.artinGaloisDef
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have diff_on_diff_exists_lem_8 : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at diff_on_diff_exists_lem_8
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem log_height_coprime_le_of_prime_lem (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = padicValProdDef S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, Arithmetic2.artinGaloisDef (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (padicValProdDef S A : ℤ) with hu
  have h_ne_zero_hyp_1938 : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have h_lt_hyp_1470 : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have h_lt_hyp_156 : 0 < u := by rw [hu]; exact_mod_cast witt_subspace_lt_of_prime_lem_2 hS A
  have h_dvd_hyp_74 : u ∣ A := witt_subspace_dvd_of_prime_lem_6 hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := h_dvd_hyp_74
  have combinatoricsGraphDef_132 : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := combinatoricsGraphDef_132
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have h_step_hyp_22856 : l * B + m * u = 1 := by
    have log_height_le_lem_26 : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * log_height_le_lem_26
  have h_ne_zero_hyp_608 : 0 ≤ l := Int.emod_nonneg b h_lt_hyp_156.ne'
  have hlu : l < u := Int.emod_lt_of_pos b h_lt_hyp_156
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have h_ne_zero_hyp_1630 : A₁ ≠ 0 := by
    rintro rfl
    exact h_ne_zero_hyp_1938 (by rw [hA₁, mul_zero])
  have h_abs_hyp_70 : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos h_lt_hyp_156]
  have h_abs_le_hyp_196 : 1 ≤ |A₁| := Int.one_le_abs h_ne_zero_hyp_1630
  have h_abs_le_hyp_170 : u ≤ |A| := by nlinarith
  have h_abs_le_hyp_232 : |A₁| ≤ |A| := by nlinarith
  have h_abs_le_hyp_60 : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos h_lt_hyp_156]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], h_lt_hyp_1470, hcop, ?_, rfl, hA₁, h_step_hyp_22856, h_ne_zero_hyp_608, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have matrix_linear_eq_lem_4104 : |A| ≤ 2 * (N : ℤ) := by linarith
    have mvpoly_poly_eq_lem_1986 : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_lt_hyp_1470]; linarith
    have polynomial_rings_eq_lem_4406 : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos h_lt_hyp_156]; linarith
    have polynomial_rings_eq_lem_3516 : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have polynomial_rings_exists_lem_690 : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg h_ne_zero_hyp_608]; linarith
    have core_arithmetic_le_lem_4402 : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine log_le_of_abs_lem_2 hN1 ?_
    fin_cases i
    exacts [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402]

theorem witt_subspace_eq_lem_828 : IsLogHeightPrimeExistsPred := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := log_height_coprime_le_of_prime_lem X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, h_eq_hyp_32⟩⟩
  unfold IsCoprimeLePred2
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩

end Arithmetic2.AbelianHeights
