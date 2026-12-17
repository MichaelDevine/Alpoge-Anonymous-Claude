module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

private theorem coeff_eq_lem_109 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : aux_sym_3628 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem coeff_ne_zero_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ}
    {a : Fin d → WittVector p K} {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N)
    (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

theorem aux_lem_14714 : wittNumberFieldRingHomDef_2 := by
  intro F _ _ p _ d r m σ z e hσ hp
  have hc := coeff_ne_zero_lem (hσ (z AuxNs4792.aux_sym_1845)) hp
  simp only [map_prod, map_pow, coeff_eq_lem_109]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pow_ne_zero _ (hc i))

end aux_sym_5167.AuxNs477
