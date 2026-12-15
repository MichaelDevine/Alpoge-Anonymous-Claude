module
public import Proofs.WittSubspace.PrimeExistsFinrank
public import Proofs.CoreArithmetic.IdealMemPrime
public import Proofs.MatrixLinear.MatrixLinearMem
public import Proofs.ArtinGalois.CardLeSum
public import Proofs.ArtinGalois.InfPlaceSqrt

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def artinGaloisDef_454 (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def IsIdealNormIdealFinrankExistsPred (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * artinGaloisDef_454 d S₀ B) ^ d

theorem artin_galois_mem_of_ideal_norm_ideal_lem_2 (θ : 𝓞 K) {B : ℝ} (h_prod_mem_hyp_38 : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (matrix_linear_eq_lem_5150 : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (h_eq_hyp_2056 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ IsIdealNormIdealFinrankExistsPred (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := artinGaloisDef_454 d S₀ B with h_step_hyp_57466
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans h_prod_mem_hyp_38
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have h_step_hyp_20084 : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have val_fld_4070 : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, h_mem_hyp_2646, hdvd⟩ := prime_exists_of_finrank_log_lem θ h_prod_mem_hyp_38 hS h_eq_hyp_2056 hsum h1 h2
  have hb := finrank_abs_le_lem_8 θ h_prod_mem_hyp_38 h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := ideal_mem_of_prime_lem_22 hl hdvd
  have h_le_hyp_1510 : ¬ l ∣ RingOfIntegers.exponent θ := fun h => h_mem_hyp_2646 (matrix_linear_eq_lem_5150 l hl h)
  exact ⟨l, hl, h_mem_hyp_2646, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    ideal_norm_ideal_eq_of_prime_lem θ hl hlq h_le_hyp_1510 hxq, n, hxq⟩

theorem artin_galois_mem_of_ideal_norm_ideal_lem (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (h_prod_mem_hyp_38 : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (h_eq_hyp_2056 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ IsIdealNormIdealFinrankExistsPred (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, h_log_hyp_228⟩ := finrank_log_le_lem_26 θ hθ hB h_prod_mem_hyp_38
  set S' := S ∪ m.primeFactors with h_step_hyp_11308
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have matrix_linear_eq_lem_5150 : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have mvpoly_poly_tot_deg_le_lem_206 : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [mvpoly_poly_tot_deg_le_lem_206]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have h_exists_hyp_82 : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have h_log_le_hyp_468 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, h_log_height_hyp_4, hlb, h_prod_mem_hyp_4⟩ :=
    artin_galois_mem_of_ideal_norm_ideal_lem_2 θ h_prod_mem_hyp_38 hS' matrix_linear_eq_lem_5150 h_log_le_hyp_468 hsum'
  refine ⟨l, hl, fun h => h_log_height_hyp_4 (Finset.mem_union_left _ h), fun h => h_log_height_hyp_4 (matrix_linear_eq_lem_5150 l hl h), hlb, h_prod_mem_hyp_4⟩

theorem ideal_norm_ideal_mem_of_discr_finrank_lem {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (h_eq_hyp_2056 : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ IsInfPlaceSqrtLePred (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ IsIdealNormIdealFinrankExistsPred (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * IsInfPlaceSqrtLePred (discr K).natAbs))
          (IsInfPlaceSqrtLePred (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, h_prod_mem_hyp_38⟩ := discr_le_lem_6 (K := K)
  have hB : 1 ≤ IsInfPlaceSqrtLePred (discr K).natAbs := by
    rw [IsInfPlaceSqrtLePred, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, h_prod_mem_hyp_38, artin_galois_mem_of_ideal_norm_ideal_lem θ hθ hB h_prod_mem_hyp_38 hS h_eq_hyp_2056 hsum⟩
