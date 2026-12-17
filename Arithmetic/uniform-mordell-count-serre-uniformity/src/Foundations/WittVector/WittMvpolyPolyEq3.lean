module
public import Foundations.WittVector.WittMvpolyPoly2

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
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem witt_lem_55 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (aux_sym_3790 p k i) = z i := by
  ext j; simp [ev, aux_sym_3790]
theorem witt_ring_hom_eq_of_alg_hom_lem (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (aux_sym_2745 p k S c) = aux_sym_2745 p k S' c := by
  ext j; simp [aux_sym_2745]
theorem aux_lem_148 (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (aux_sym_47 B z i) =
      aux_sym_47 B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [aux_sym_47, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, witt_ring_hom_eq_of_alg_hom_lem]
theorem witt_eq_of_ring_hom_lem (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (aux_sym_3211 p y) = aux_sym_3211 p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [aux_sym_3211, h]
theorem eq_of_ring_hom_lem_72 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (aux_sym_7565 p e i0 y i) = aux_sym_7565 p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [aux_sym_7565, h, witt_eq_of_ring_hom_lem]
theorem aux_sym_2966 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    aux_sym_47 B' (aux_sym_47 B z) = aux_sym_47 (B' * B) z := by
  simp only [aux_sym_47, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem aux_sym_324 (z : Fin n → WittVector p S) :
    aux_sym_47 (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [aux_sym_47]
theorem aux_eq_lem_4112 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    aux_sym_47 B (fun i => z i + z' i) = fun i => aux_sym_47 B z i + aux_sym_47 B z' i :=
  Matrix.mulVec_add _ z z'
theorem aux_eq_lem_5603 (P : MvPolynomial (V n) k) : ev k (aux_sym_3790 p k) P = P := by
  have : ev k (aux_sym_3790 p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, aux_sym_3790]
  rw [this]; rfl
theorem aux_eq_lem_8218 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v aux_sym_6589 _
    simpa [ev] using witt_coeff_iff_lem_4.1 (h v.1) v.2 (hP aux_sym_6589)
theorem witt_eq_of_matrix_lem {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (aux_sym_47 B z i) = WittVector.truncate m (aux_sym_47 B z' i) := by
  simp only [aux_sym_47, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end aux_sym_6310
