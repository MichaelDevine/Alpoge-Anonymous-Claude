module
public import Proofs.WittVector.WittMvpolyRingHom16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs4758

abbrev aux_sym_1010 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_of_prime_lem_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) :
    auxDef_8307 p K r m y = X (aux_sym_1010 r m y) ^ p ^ m := by
  simp [auxDef_8307, aux_sym_2528, aux_sym_3790, auxDef_994, aux_sym_1010]

theorem finsupp_eq_of_prime_lem_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) (N : ℕ) :
    auxDef_8307 p K r m y ^ N = monomial (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N)) 1 := by
  rw [eq_of_prime_lem_25, ← pow_mul, X_pow_eq_monomial]

theorem finsupp_eq_lem_4 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : AuxNs4792 r) (N : ℕ) (ω : AuxNs4792 r → ℝ) :
    aux_sym_377 p ω (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, auxDef_994]
  push_cast
  field_simp
  ring

end AuxNs4758

open AuxNs4758 in
theorem aux_lem_16363 : AuxNs4758 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [submoduleDef_45, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (aux_sym_1010 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, finsupp_eq_of_prime_lem_7, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have aux_sym_8921 : aux_sym_377 p ω (Finsupp.single (aux_sym_1010 r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [aux_lem_25787, finsupp_eq_lem_4] at aux_sym_8921
  show aux_sym_377 p ω a ≤ γ - N * ω y
  linarith

end aux_sym_5167.AuxNs477.aux_sym_9507
