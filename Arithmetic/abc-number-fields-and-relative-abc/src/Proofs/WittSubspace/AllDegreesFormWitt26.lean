import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

namespace Arithmetic2.AllDegreesForm

open PlacedTensorLiouville

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev wittDef_26 : WittSubspaceNs46 p →+* WittSubspaceNs46 p :=
  (WittVector.frobeniusEquiv p (MatrixLinearNs370.AlgClosureLoc6 p)).symm

variable (p) in
noncomputable def wittDef_2 (n : ℕ) (τ : R →+* WittSubspaceNs46 p) : R →+* WittSubspaceNs46 p :=
  (((WittVector.frobeniusEquiv p (MatrixLinearNs370.AlgClosureLoc6 p)).symm : WittSubspaceNs46 p →+* WittSubspaceNs46 p) ^ (n - 1)).comp τ

theorem witt_subspace_prop_lem_608 {n : ℕ} {τ : R →+* WittSubspaceNs46 p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittDef_2 p n τ x) :=
  h.map (wittDef_26 p ^ (n - 1))

private theorem witt_eq_lem_232 (k : ℕ) (z : WittSubspaceNs46 p) :
    WittVector.frobenius^[k] ((wittDef_26 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (MatrixLinearNs370.AlgClosureLoc6 p)).apply_symm_apply k z

theorem witt_eq_lem_56 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* WittSubspaceNs46 p) (q e : ℕ) (x : R) (y : WittSubspaceNs46 p)
    (h : (q : WittSubspaceNs46 p) ^ e * y = WittVector.frobenius^[n - d] (wittDef_2 p n τ x)) :
    (q : WittSubspaceNs46 p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittDef_2,
    RingHom.comp_apply, witt_eq_lem_232] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end Arithmetic2.AllDegreesForm
