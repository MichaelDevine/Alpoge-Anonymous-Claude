import Proofs.ArtinGalois.ProjectiveHeightsMatrixDetExists

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open IntermediateField Module

section ArtinGaloisNs2974

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def matrixLinearDef_1460 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem matrix_linear_prop_lem_2010 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : matrixLinearDef_1460 L δ h a = δ a := rfl

theorem artin_galois_eq_zero_lem_914 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def constants_2 (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem matrix_linear_eq_zero_lem_1152 [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := constants_2 δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using artin_galois_eq_zero_lem_914 (matrixLinearDef_1460 _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end ArtinGaloisNs2974

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def matrixDetDef_58 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem det_ne_zero_lem_22 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (matrixDetDef_58 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply matrix_linear_eq_zero_lem_1152 hz
    intro j
    have := congrFun core_arithmetic_eq_lem_15176 j
    simpa [matrixDetDef_58, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def det_sum_exists_lem (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (matrixDetDef_58 b z)⁻¹ i l • b l

theorem artin_galois_eq_lem_2214 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    matrixDetDef_58 (det_sum_exists_lem b z) u = (matrixDetDef_58 b z)⁻¹ * matrixDetDef_58 b u := by
  ext i j
  simp [matrixDetDef_58, det_sum_exists_lem, Matrix.mul_apply]

theorem artin_galois_eq_lem_2830 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : matrixDetDef_58 (det_sum_exists_lem b z) z = 1 := by
  rw [artin_galois_eq_lem_2214]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_lem_22 b hz))

theorem det_eq_lem_96 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (matrixDetDef_58 (det_sum_exists_lem b z) u).det = ((matrixDetDef_58 b z).det)⁻¹ * (matrixDetDef_58 b u).det := by
  rw [artin_galois_eq_lem_2214, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end Arithmetic2.ProjectiveHeights
