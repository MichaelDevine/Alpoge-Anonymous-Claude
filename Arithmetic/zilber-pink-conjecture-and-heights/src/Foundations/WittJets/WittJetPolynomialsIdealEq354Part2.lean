module
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ideal_eq_lem_354 (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem witt_eq_lem_238 (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem witt_mvpoly_poly_prop_lem_12 (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (threeSiteGhzOrWittVar p k i) = z i := by
  ext j
  simp [threeSiteGhzOrWittVar, ev, WittVector.map_coeff]
theorem witt_eq_lem_80 (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (IsAbelianHeightsLePred24 p k S c) = IsAbelianHeightsLePred24 p k S' c := by
  ext j
  simp [IsAbelianHeightsLePred24, WittVector.map_coeff]
theorem matrix_linear_eq_lem_50 (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (arithmeticAction B z i) =
      arithmeticAction B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [arithmeticAction, Matrix.mulVec, dotProduct, map_sum, witt_eq_lem_80]
theorem witt_eq_lem_6 (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (core_arithmetic_eq_lem_7168 p y) = core_arithmetic_eq_lem_7168 p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [core_arithmetic_eq_lem_7168, hj, WittVector.map_coeff]
theorem witt_eq_lem_38 (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (artin_galois_eq_lem_7100 p e i0 y i) = artin_galois_eq_lem_7100 p e i0 (fun v => φ (y v)) i := by
  simp only [artin_galois_eq_lem_7100, map_mul, map_pow, WittVector.map_teichmuller, witt_eq_lem_6]
  split_ifs <;> simp [witt_eq_lem_6]
theorem core_arithmetic_eq_lem_6568 (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    arithmeticAction B' (arithmeticAction B z) = arithmeticAction (B' * B) z := by
  unfold arithmeticAction
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem core_arithmetic_eq_lem_248 (z : Fin n → WittVector p S) :
    arithmeticAction (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold arithmeticAction
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem matrix_eq_zero_lem_80 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    arithmeticAction B (fun i => z i + z' i) = fun i => arithmeticAction B z i + arithmeticAction B z' i := by
  unfold arithmeticAction
  exact Matrix.mulVec_add _ z z'
theorem witt_subspace_eq_lem_1172 (P : MvPolynomial (V n) k) : ev k (threeSiteGhzOrWittVar p k) P = P := by
  have hX : (fun v : V n => (threeSiteGhzOrWittVar p k v.1).coeff v.2) = X := by
    funext v
    simp [threeSiteGhzOrWittVar]
  simp only [ev, hX, aeval_X_left_apply]
theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le core_arithmetic_eq_lem_15176⟩) (h v.1)
theorem witt_eq_of_matrix_lem {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (arithmeticAction B z i) = WittVector.truncate m (arithmeticAction B z' i) := by
  simp only [arithmeticAction, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end WittJetPolynomials
