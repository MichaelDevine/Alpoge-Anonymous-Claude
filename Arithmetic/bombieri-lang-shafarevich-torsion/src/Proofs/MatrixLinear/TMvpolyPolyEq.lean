import Proofs.MatrixLinear.TPolyNatDeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}

theorem mvpoly_poly_eq_lem_1048 {σ : K →+* ArtinGaloisStruct462} (C : ConvexMeasureNs1122 σ m) {G : Fin 3 → MatrixLinearNs70 ArtinGaloisStruct462 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : ArtinGaloisStruct462, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := PolynomialRingsNs.mvpoly_poly_sum_exists_lem _ m (fun i => (C.hom.1 i).map σ) fun y a => C.matrix_linear_eq_zero_lem_812 y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← core_arithmetic_exists_lem_182, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := artin_galois_ne_lem_114 C 0 0
  obtain ⟨t, ht⟩ := (ArtinGaloisNs82.tensorPower ArtinGaloisStruct462 1 (n + m)).polynomial_rings_eq_lem_86 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (witt_subspace_eq_lem_336 i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem matrix_linear_lt_lem_318 (s : K →+* L) (μ) : map s (mvpolyPolySumDef_62 K N m μ) = mvpolyPolySumDef_62 L N m μ := by unfold mvpolyPolySumDef_62; split_ifs <;> simp
abbrev MatrixLinearNs1568 (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def matrix_linear_eq_lem_10438 (c : MatrixLinearNs1568 m → L) (i : Fin 3) : MatrixLinearNs70 L 1 := ∑ μ, c (i, μ) • mvpolyPolySumDef_62 L 1 m μ
theorem submodule_eq_lem_140 (c : MatrixLinearNs1568 m → L) (i) : (matrix_linear_eq_lem_10438 c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (abelian_heights_eq_lem_2062 μ)
theorem matrix_linear_eq_lem_6878 (s : K →+* L) (c : MatrixLinearNs1568 m → K) (i) : map s (matrix_linear_eq_lem_10438 c i) = matrix_linear_eq_lem_10438 (s ∘ c) i := by
  simp [matrix_linear_eq_lem_10438, smul_eq_C_mul, matrix_linear_lt_lem_318]

end ArtinGaloisNs2890.T
