module
public import Proofs.PolynomialRings.PolynomialRingsNs2204Matrix244

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hg

theorem polynomial_rings_prop_lem_396 {s s' ρ b : ℕ} {ι α β γ K : Type} [Field K] [CharZero K] {w : ι → K} {θ : α → ι}
    {u : β → ι} {v : γ → ι} (h : IsMatrixLinearPropPred64 s ρ b w θ u v) (hs : s ≤ s') : IsMatrixLinearPropPred64 s' ρ b w θ u v :=
  fun p _ hp => h p (lt_of_le_of_lt hs hp)

section Maps
variable {R S Q : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
  (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

theorem det_eq_lem_192 : (matrixDef_244 A col σ).map φ = matrixDef_244 (fun j q => φ (A j q)) col σ := by
  ext i j
  simp [matrixDef_244]

theorem matrix_det_eq_lem_288 : φ (matrixDef_244 A col σ).det = (matrixDef_244 (fun j q => φ (A j q)) col σ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, det_eq_lem_192]

theorem polynomial_rings_eq_lem_2652 (i : Fin (g - k)) (j : Fin g) :
    φ (polynomialRingsDef_566 A col σ i j) = polynomialRingsDef_566 (fun j q => φ (A j q)) col σ i j := by
  unfold polynomialRingsDef_566
  rcases σ.symm j with i' | s
  · simp only [Sum.elim_inl]
    split_ifs
    · exact matrix_det_eq_lem_288 φ A col σ
    · exact map_zero φ
  · have h : (matrixDef_244 (fun j q => φ (A j q)) col σ).adjugate = (matrixDef_244 A col σ).adjugate.map φ := by
      rw [← det_eq_lem_192, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    simp [h, vecMul, dotProduct, map_sum]

end Maps

theorem matrix_det_eq_lem_110 {K : Type} [Field K] {r k g : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) (ν : Fin r → Fin g → K)
    (C : Fin k → Fin g → K) {μ : K} (hμ : μ ≠ 0) :
    (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)).det * μ ^ r =
      (Matrix.of fun a b => Sum.elim ν C a (σ b)).det := by
  have h : (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)) =
      Matrix.diagonal (Sum.elim (fun _ => μ⁻¹) fun _ => 1) * Matrix.of fun a b => Sum.elim ν C a (σ b) := by
    ext a b
    rcases a with i | i <;> simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [h, det_mul, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const_one,
    mul_one]
  rw [one_pow, mul_one, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ, one_pow, one_mul]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204
