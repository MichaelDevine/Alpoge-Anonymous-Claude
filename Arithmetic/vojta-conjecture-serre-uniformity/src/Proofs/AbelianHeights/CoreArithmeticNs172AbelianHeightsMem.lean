module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem abelian_heights_mem_lem_92 (L : PeriodPair) (z₁ z₂ : ℂ) (h₁ : z₁ ∉ L.lattice)
    (h₂ : z₂ ∉ L.lattice) (h : L.weierstrassP z₁ = L.weierstrassP z₂) :
    z₁ - z₂ ∈ L.lattice ∨ z₁ + z₂ ∈ L.lattice :=
  (deriv_eq_lem_500 L).2 z₁ h₁ z₂ h₂ h

private lemma zmod_iff_lem_64 (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma complex_analytic_eq_of_zmod_lem_2 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    polynomialRingsDef_88 p v τ = ((((v 0).val : ℤ) : ℂ) * (abelianHeightsDef_192 τ).ω₁ +
      ((-((v 1).val : ℤ) : ℤ) : ℂ) * (abelianHeightsDef_192 τ).ω₂) / p := by
  simp only [polynomialRingsDef_88, abelianHeightsDef_192]
  push_cast
  ring

private lemma core_arithmetic_prop_lem_3934 {p : ℕ} [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_ne_zero_lem_38 {p : ℕ} {v : Fin 2 → ZMod p} (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h₀, h₁]

theorem matrix_linear_ne_of_prime_zmod_lem_4 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hab' : a ≠ -b) (τ : ℍ) : zmodZmodDef_50 p a τ ≠ zmodZmodDef_50 p b τ := by
  have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
  set L := abelianHeightsDef_192 τ
  have hnot : ∀ v : Fin 2 → ZMod p, v ≠ 0 → polynomialRingsDef_88 p v τ ∉ L.lattice := by
    intro v core_arithmetic_eq_lem_15176 hmem
    rw [complex_analytic_eq_of_zmod_lem_2, zmod_iff_lem_64] at hmem
    simp only [Int.cast_neg, core_arithmetic_prop_lem_3934, neg_eq_zero] at hmem
    exact core_arithmetic_eq_lem_15176 (zmod_ne_zero_lem_38 hmem.1 hmem.2)
  intro h
  rcases abelian_heights_mem_lem_92 L _ _ (hnot a ha) (hnot b hb) h with hm | hm
  · have e : polynomialRingsDef_88 p a τ - polynomialRingsDef_88 p b τ =
        (((((a 0).val : ℤ) - (b 0).val : ℤ) : ℂ) * L.ω₁ +
          (((b 1).val - ((a 1).val : ℤ) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [complex_analytic_eq_of_zmod_lem_2, complex_analytic_eq_of_zmod_lem_2]; push_cast; ring
    rw [e, zmod_iff_lem_64] at hm
    simp only [Int.cast_sub, core_arithmetic_prop_lem_3934, sub_eq_zero] at hm
    exact hab (funext fun i ↦ by fin_cases i; exacts [hm.1, hm.2.symm])
  · have e : polynomialRingsDef_88 p a τ + polynomialRingsDef_88 p b τ =
        (((((a 0).val : ℤ) + (b 0).val : ℤ) : ℂ) * L.ω₁ +
          ((-(((a 1).val : ℤ) + (b 1).val) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [complex_analytic_eq_of_zmod_lem_2, complex_analytic_eq_of_zmod_lem_2]; push_cast; ring
    rw [e, zmod_iff_lem_64] at hm
    simp only [Int.cast_add, Int.cast_neg, core_arithmetic_prop_lem_3934, neg_eq_zero] at hm
    exact hab' (funext fun i ↦ by
      fin_cases i
      exacts [eq_neg_of_add_eq_zero_left hm.1, eq_neg_of_add_eq_zero_left hm.2])

end Corollaries.CoreArithmeticNs172
