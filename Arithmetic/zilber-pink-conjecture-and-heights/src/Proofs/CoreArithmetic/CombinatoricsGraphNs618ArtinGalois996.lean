module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666

variable {A : MatrixLinearNs110}

def artinGaloisDef_996 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : MatrixLinearNs110.ConvexMeasureNs A where
  supp := Ps
  n := fun P => (A.pl P).nu_2 (if P ∈ Ps then x P else 0)
  convex_measure_eq_lem_7024 := fun P => ((A.pl P).abs_eq_zero_lem_218 _ 0).2.1

theorem artin_galois_mem_lem_232 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (artinGaloisDef_996 Ps x).supp = Ps := rfl

theorem artin_galois_eq_lem_8168 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (artinGaloisDef_996 Ps x).n P = (A.pl P).nu_2 (x P) := by
  simp [artinGaloisDef_996, hP]

theorem sum_le_lem_366 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, norm_integral_eq_of_measurable_lem (x P).matrix_linear_eq_lem_3254 ≤ M P) : logSumDef_12 (artinGaloisDef_996 Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold logSumDef_12
  rw [artin_galois_mem_lem_232]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [artin_galois_eq_lem_8168 x hP, (A.pl P).abs_eq_zero_lem_38]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end AnalyticZeroFree
