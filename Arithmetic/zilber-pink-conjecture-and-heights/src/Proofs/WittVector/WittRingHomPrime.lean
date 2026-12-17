import Proofs.WittVector.WittNumberFieldMatrix3

namespace aux_sym_5167.aux_sym_10058

open aux_sym_4249

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev wittRingHomDef_6 : AuxNs265 p →+* AuxNs265 p :=
  (WittVector.frobeniusEquiv p (aux_sym_1256.aux_sym_7932 p)).symm

variable (p) in
noncomputable def wittRingHomDef (n : ℕ) (τ : R →+* AuxNs265 p) : R →+* AuxNs265 p :=
  (((WittVector.frobeniusEquiv p (aux_sym_1256.aux_sym_7932 p)).symm : AuxNs265 p →+* AuxNs265 p) ^ (n - 1)).comp τ

theorem of_ring_hom_lem_139 {n : ℕ} {τ : R →+* AuxNs265 p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittRingHomDef p n τ x) :=
  h.map (wittRingHomDef_6 p ^ (n - 1))

private theorem witt_eq_lem_36 (k : ℕ) (z : AuxNs265 p) :
    WittVector.frobenius^[k] ((wittRingHomDef_6 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (aux_sym_1256.aux_sym_7932 p)).apply_symm_apply k z

theorem witt_eq_of_ring_hom_lem_6 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* AuxNs265 p) (q e : ℕ) (x : R) (y : AuxNs265 p)
    (h : (q : AuxNs265 p) ^ e * y = WittVector.frobenius^[n - d] (wittRingHomDef p n τ x)) :
    (q : AuxNs265 p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittRingHomDef,
    RingHom.comp_apply, witt_eq_lem_36] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end aux_sym_5167.aux_sym_10058
