import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def finrankMatrixFinrankDef (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) : Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def finrankMatrixFinrankDef_2 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem artin_galois_ne_lem_104 (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem artin_galois_eq_lem_926 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) : (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem prime_eq_lem_276 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) : Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem artin_galois_prop_lem_1566 (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem card_lt_lem_16 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f := by
  have := artin_galois_eq_lem_926 (artin_galois_ne_lem_104 P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := prime_eq_lem_276 (artin_galois_ne_lem_104 P τ)
  have := artin_galois_prop_lem_1566 P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem artin_galois_exists_of_card_lem_2 (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := artin_galois_eq_lem_926 (artin_galois_ne_lem_104 P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := prime_eq_lem_276 (artin_galois_ne_lem_104 P τ)
  have := artin_galois_prop_lem_1566 P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have coeff_ne_zero_of_val_lem := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ) (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots coeff_ne_zero_of_val_lem).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144
