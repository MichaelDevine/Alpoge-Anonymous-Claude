import Proofs.IntermediateField.IntermediateFieldDerivationMatrix13

noncomputable section

namespace aux_sym_5167.AuxNs4873

open IntermediateField Module

section AuxNs6495

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivationDef_124 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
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
theorem eq_of_derivation_lem_623 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : derivationDef_124 L δ h a = δ a := rfl

theorem eq_zero_of_derivation_lem_113 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def aux_sym_391 (δ : Derivation F K K) : IntermediateField F K where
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

theorem eq_zero_of_derivation_lem_77 [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := aux_sym_391 δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using eq_zero_of_derivation_lem_113 (derivationDef_124 _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end AuxNs6495

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def derivationMatrixDef_2 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem det_ne_zero_of_derivation_lem (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (derivationMatrixDef_2 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, aux_sym_6589⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply eq_zero_of_derivation_lem_77 hz
    intro j
    have := congrFun aux_sym_6589 j
    simpa [derivationMatrixDef_2, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def aux_decl_343 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (derivationMatrixDef_2 b z)⁻¹ i l • b l

theorem eq_of_derivation_lem_153 (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    derivationMatrixDef_2 (aux_decl_343 b z) u = (derivationMatrixDef_2 b z)⁻¹ * derivationMatrixDef_2 b u := by
  ext i j
  simp [derivationMatrixDef_2, aux_decl_343, Matrix.mul_apply]

theorem eq_of_derivation_lem_200 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : derivationMatrixDef_2 (aux_decl_343 b z) z = 1 := by
  rw [eq_of_derivation_lem_153]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_derivation_lem b hz))

theorem det_eq_of_derivation_lem (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (derivationMatrixDef_2 (aux_decl_343 b z) u).det = ((derivationMatrixDef_2 b z).det)⁻¹ * (derivationMatrixDef_2 b u).det := by
  rw [eq_of_derivation_lem_153, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end aux_sym_5167.AuxNs4873
