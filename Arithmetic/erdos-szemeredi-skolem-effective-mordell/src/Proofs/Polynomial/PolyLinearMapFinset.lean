module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

open Polynomial

variable {F : Type} [Field F]

private noncomputable def aux_sym_4075 : Module.End F (ℕ → F) :=
  LinearMap.funLeft F F fun k : ℕ => k + 1

private theorem aux_eq_lem_15663 (n : ℕ) (s : ℕ → F) (k : ℕ) :
    ((aux_sym_4075 : Module.End F (ℕ → F)) ^ n) s k = s (k + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [aux_sym_4075, LinearMap.funLeft_apply, add_assoc]

private def auxDef_1750 (a : F) (j : ℕ) : ℕ → F := fun k => (k : F) ^ j * a ^ k

private theorem finset_aeval_mem_lem_3 (a : F) (j : ℕ) :
    aeval (aux_sym_4075 : Module.End F (ℕ → F)) (X - C a) (auxDef_1750 a j) =
      ∑ i ∈ Finset.range j, (a * (j.choose i : F)) • auxDef_1750 a i := by
  funext k
  have h1 := aux_eq_lem_15663 (F := F) 1 (auxDef_1750 a j) k
  rw [pow_one] at h1
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_apply]
  have hsum : ∑ i ∈ Finset.range j, a * (j.choose i : F) * auxDef_1750 a i k =
      a ^ (k + 1) * ∑ i ∈ Finset.range j, (k : F) ^ i * (j.choose i : F) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [auxDef_1750]
    ring
  rw [hsum]
  simp only [auxDef_1750, Nat.cast_add, Nat.cast_one]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
  simp only [one_pow, mul_one, Nat.cast_one]
  ring

private theorem aeval_eq_zero_lem_6 (a : F) (m : ℕ) :
    ∀ j < m, aeval (aux_sym_4075 : Module.End F (ℕ → F)) ((X - C a) ^ m) (auxDef_1750 a j) = 0 := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro j hj
    rw [pow_succ, map_mul, Module.End.mul_apply, finset_aeval_mem_lem_3, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, ih i (by simp at hi; omega), smul_zero]

private theorem of_aeval_lem_10 (N : ℕ) (c : Fin N → ℤ) (s : ℕ → F)
    (h : aeval (aux_sym_4075 : Module.End F (ℕ → F))
      ((polySumDef_9 N c).map (Int.castRingHom F)) s = 0) : sumDef_21 N c s := by
  intro k
  have hk := congrFun h k
  simp only [polySumDef_9, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_sub, map_pow, aeval_X,
    map_sum, map_mul, aeval_C, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hk
  simp only [eq_intCast, aux_eq_lem_15663, sub_eq_zero] at hk
  exact hk

theorem aux_lem_19801 : auxDef_6753 := by
  intro F _ N c a m _ hdvd j hj
  obtain ⟨g, hg⟩ := hdvd
  apply of_aeval_lem_10
  rw [hg, mul_comm, map_mul, Module.End.mul_apply]
  rw [show (fun k : ℕ => (k : F) ^ j * a ^ k) = auxDef_1750 a j from rfl,
    aeval_eq_zero_lem_6 a m j hj, map_zero]

end aux_sym_5167.AuxNs191.AuxNs380
