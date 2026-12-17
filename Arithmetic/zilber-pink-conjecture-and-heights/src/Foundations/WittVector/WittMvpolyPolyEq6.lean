module
public import Foundations.WittVector.WittMvpolyPoly8

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem aux_lem_23598 (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem aux_eq_lem_16167 (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem witt_lem_55 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (aux_sym_3790 p k i) = z i := by
  ext j
  simp [aux_sym_3790, ev, WittVector.map_coeff]
theorem witt_ring_hom_eq_of_alg_hom_lem (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (aux_sym_2745 p k S c) = aux_sym_2745 p k S' c := by
  ext j
  simp [aux_sym_2745, WittVector.map_coeff]
theorem aux_lem_148 (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (aux_sym_47 B z i) =
      aux_sym_47 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [aux_sym_47, Matrix.mulVec, dotProduct, map_sum, witt_ring_hom_eq_of_alg_hom_lem]
theorem witt_eq_of_ring_hom_lem (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (aux_sym_3211 p y) = aux_sym_3211 p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [aux_sym_3211, hj, WittVector.map_coeff]
theorem eq_of_ring_hom_lem_72 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (aux_sym_7565 p e i0 y i) = aux_sym_7565 p e i0 (fun v => φ (y v)) i := by
  simp only [aux_sym_7565, map_mul, map_pow, WittVector.map_teichmuller, witt_eq_of_ring_hom_lem]
  split_ifs <;> simp [witt_eq_of_ring_hom_lem]
theorem aux_sym_2966 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    aux_sym_47 B' (aux_sym_47 B z) = aux_sym_47 (B' * B) z := by
  unfold aux_sym_47
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem aux_sym_324 (z : Fin n → WittVector p S) :
    aux_sym_47 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold aux_sym_47
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem aux_eq_lem_4112 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    aux_sym_47 B (fun i => z i + z' i) = fun i => aux_sym_47 B z i + aux_sym_47 B z' i := by
  unfold aux_sym_47
  exact Matrix.mulVec_add _ z z'
theorem aux_eq_lem_5603 (P : MvPolynomial (V n) k) : ev k (aux_sym_3790 p k) P = P := by
  have hX : (fun v : V n => (aux_sym_3790 p k v.1).coeff v.2) = X := by
    funext v
    simp [aux_sym_3790]
  simp only [ev, hX, aeval_X_left_apply]
theorem aux_eq_lem_8218 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, aux_sym_6589⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le aux_sym_6589⟩) (h v.1)
theorem witt_eq_of_matrix_lem {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (aux_sym_47 B z i) = WittVector.truncate m (aux_sym_47 B z' i) := by
  simp only [aux_sym_47, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end aux_sym_6310
