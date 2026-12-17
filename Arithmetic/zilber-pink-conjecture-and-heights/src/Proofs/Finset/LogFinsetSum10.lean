module
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_10020

variable {A : aux_sym_279}

def finsetDef_274 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : aux_sym_279.AuxNs3 A where
  supp := Ps
  n := fun P => (A.pl P).aux_sym_344 (if P ∈ Ps then x P else 0)
  aux_sym_10069 := fun P => ((A.pl P).dist_nnreal_eq_zero_lem _ 0).2.1

theorem eq_of_finset_lem_71 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (finsetDef_274 Ps x).supp = Ps := rfl

theorem eq_of_finset_lem_337 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (finsetDef_274 Ps x).n P = (A.pl P).aux_sym_344 (x P) := by
  simp [finsetDef_274, hP]

theorem sum_le_of_finset_lem_30 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, aux_sym_2804 (x P).aux_sym_2728 ≤ M P) : distSumDef (finsetDef_274 Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold distSumDef
  rw [eq_of_finset_lem_71]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [eq_of_finset_lem_337 x hP, (A.pl P).dist_eq_lem_21]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end aux_sym_9833
