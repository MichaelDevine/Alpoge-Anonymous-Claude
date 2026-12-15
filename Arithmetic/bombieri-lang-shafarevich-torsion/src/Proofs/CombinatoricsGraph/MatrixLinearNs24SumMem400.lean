module

public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open Finset

private theorem sum_mem_lem_400 {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (D : Derivation R K K) (n : ℕ) (a b : K) :
    D^[n] (a * b) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • (D^[mvpolyPolyAbsDef_78.1] a * D^[mvpolyPolyAbsDef_78.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, ← sum_add_distrib]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, ← smul_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (D^[mvpolyPolyAbsDef_78.2] b)]

theorem combinatorics_graph_eq_lem_1222 : IsPrimeExistsPred154 := by
  intro p hp R K _ _ _ _ D
  refine ⟨Derivation.mk' ((D : K →ₗ[R] K) ^ p) fun a b => ?_, fun z => ?_⟩
  · simp only [Module.End.coe_pow, Derivation.coeFn_coe, sum_mem_lem_400, smul_eq_mul]
    rw [sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp) (by simp [hp.out.ne_zero])]
    · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id_eq]
      ring
    · rintro ⟨i, j⟩ hij coeff_ne_zero_of_val_lem
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem.1 (Prod.ext rfl (by omega))
      have hip : i < p := (by omega : i ≤ p).lt_of_ne fun h => coeff_ne_zero_of_val_lem.2 (Prod.ext h (by omega))
      rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_self hi hip), zero_mul]
  · simp [Module.End.coe_pow]

end Arithmetic2.AbelianHeights.MatrixLinearNs24
