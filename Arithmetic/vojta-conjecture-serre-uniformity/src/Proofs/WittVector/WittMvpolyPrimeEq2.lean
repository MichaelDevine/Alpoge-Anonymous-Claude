import Proofs.NumberField.NumberFieldMvpolyPoly25

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4888

theorem coeff_eq_lem_109 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : aux_sym_3628 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end AuxNs4888

theorem aux_lem_10785 : AuxNs4888 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, AuxNs4888.coeff_eq_lem_109]
  exact pow_ne_zero _ (pow_ne_zero _ (AuxNs4888.coeff_ne_zero_of_witt_lem ha))

end aux_sym_5167.aux_sym_10058.AuxNs781
