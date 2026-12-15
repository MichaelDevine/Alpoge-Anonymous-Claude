import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace MatrixLinearNs1862

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem matrix_linear_eq_lem_4 (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : ConvexMeasureNs256 d a)
    (c : k) (f : F) : sum_eq_lem_6 X n a (c • f) = c • sum_eq_lem_6 X n a f + d c • f := by
  rw [sum_eq_lem_6, sum_eq_lem_6, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem sum_eq_lem_10 (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : ConvexMeasureNs256 d a)
    (c : Fin r → k) (q : Fin r → F) : sum_eq_lem_6 X n a (∑ j, c j • q j) = ∑ j, (c j • sum_eq_lem_6 X n a (q j) + d (c j) • q j) := by
  have matrix_linear_le_lem_250 : ∀ f g, sum_eq_lem_6 X n a (f + g) = sum_eq_lem_6 X n a f + sum_eq_lem_6 X n a g := fun f g => by
    simp only [sum_eq_lem_6, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (sum_eq_lem_6 X n a) matrix_linear_le_lem_250) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => matrix_linear_eq_lem_4 X n h (c j) (q j)

theorem sum_eq_of_matrix_lem_252 (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [MatrixLinearNs232 k F]

theorem matrix_linear_eq_lem_13664 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, coeff_eq_lem_6 X n z P l f = L f := by
  obtain ⟨matrix_linear_le_lem_250, supp_deg_mem_lem, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := coeff_eq_lem_6 X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [coeff_eq_lem_6, add_div]
    exact matrix_linear_le_lem_250 _ _ _
  · simp only [coeff_eq_lem_6, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact supp_deg_mem_lem _ _ _

theorem matrix_linear_eq_zero_lem_810 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : coeff_eq_lem_6 X n z P (matrix_linear_eq_lem_8260 j) f = 0 := by
  obtain ⟨L, hL⟩ := matrix_linear_eq_lem_13664 hC X P hz n (matrix_linear_eq_lem_8260 j)
  obtain ⟨-, -, -, -, IsSumExistsPred28, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.suppSumProdDef 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (IsSumExistsPred28 0 _).mp h0 _ (by simp [matrix_linear_eq_lem_8260]; omega)

end MatrixLinearNs1862

open MatrixLinearNs1862

theorem matrix_linear_eq_lem_12892 : PolynomialRingsNs720 := by
  intro _ hC matrix_eq_zero_lem_168 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, artin_galois_le_lem_3434, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at artin_galois_le_lem_3434 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := matrix_linear_eq_lem_13664 hC X x (hz x hx) n (matrix_linear_eq_lem_8260 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (matrix_linear_eq_zero_lem_810 hC X x (hz x hx) n j (hq l))
      simp only [hL, sum_eq_lem_10 X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • sum_eq_lem_6 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (artin_galois_le_lem_3434 l)
    rw [hp, sum_eq_of_matrix_lem_252, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sum_eq_lem_10 X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_eq_of_matrix_lem_252 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, matrix_eq_zero_lem_168 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
