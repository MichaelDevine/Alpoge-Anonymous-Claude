module
public import Proofs.WittVector.WittNumberFieldMvpoly27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem coeff_sum_of_witt_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittRingHomAlgHomDef_4 p K ι d n c ((aux_sym_3790 p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (aux_sym_3790 p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (aux_sym_3790 p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [aux_sym_3790]
    simp [h0]
  · have hX : (aux_sym_3790 p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : aux_sym_384 fun _ : ι × Fin d => n) := by
      simp [aux_sym_3790, hn]
      try rfl
    rw [hX, wittRingHomAlgHomDef_4, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem aux_lem_28581 : wittPrimeCoeffDef_25 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, aux_sym_2528 p (fun _ : ι × Fin d => n) K (X m) =
      (aux_sym_3790 p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [aux_sym_2528, aeval_X]
  rw [hb, map_pow, coeff_sum_of_witt_lem, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, aux_sym_2528, aeval_C, algebraMap_eq, map_pow]

end aux_sym_5167
