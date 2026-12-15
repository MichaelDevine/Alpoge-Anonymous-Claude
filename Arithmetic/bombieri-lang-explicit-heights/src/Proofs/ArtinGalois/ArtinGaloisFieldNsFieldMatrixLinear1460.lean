module
public import Proofs.PolynomialRings.ArtinGaloisNs1686PolynomialRingsEventually

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.ArtinGaloisFieldNs
open CoreArithmeticNs144

section Field
variable {K : Type} [Field K] [CharZero K]

def matrixLinearDef_1460 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) (d : Derivation ℚ K K)
    (h : ∀ a ∈ A, d a = 0) : Derivation A K K where
  toFun := d
  map_add' := d.map_add
  map_smul' a x := by
    change d ((a : K) * x) = (a : K) * d x
    rw [d.leibniz, h _ a.2, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' a b := d.leibniz a b

theorem matrix_linear_eq_zero_lem_1062 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) (hκ : ∀ x ∈ κ, d x = 0)
    (S : Set K) (hS : ∀ x ∈ S, d x = 0) : ∀ x ∈ Algebra.adjoin κ S, d x = 0 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact hκ _ r.2
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem sum_eq_lem_1534 {ι : Type} (s : Finset ι) (c : ι → K) (d : ι → Derivation ℚ K K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem artin_galois_prop_lem_1794 {ι : Type} [DecidableEq ι] (κ : IntermediateField ℚ K)
    {E : ι → Derivation ℚ K K} {ξ : ι → K} (h : IsArtinGaloisPropPred130 κ E ξ) : AlgebraicIndependent κ ξ := by
  have hξ : ∀ i, ξ i ≠ 0 := fun i hi => by
    have h1 := h.2 i i
    rw [hi, div_zero] at h1
    simp at h1
  have hE : ∀ i j, E i (ξ j) = if i = j then ξ j else 0 := fun i j => by
    have h1 := h.2 i j
    rw [div_eq_iff (hξ j)] at h1
    rw [h1]
    split_ifs <;> simp
  refine algebraicIndependent_of_finite_type' (algebraMap κ K).injective fun t _ _ i hi matrix_linear_ne_zero_lem_686 => ?_
  have hA : ∀ x ∈ Algebra.adjoin κ (ξ '' t), E i x = 0 :=
    matrix_linear_eq_zero_lem_1062 κ (E i) (h.1 i) _ (by
      rintro _ ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun e => hi (by rw [e]; exact hj)
      simp [hE, hij])
  let d := matrixLinearDef_1460 (Algebra.adjoin κ (ξ '' t)) (E i) hA
  have hd : d (ξ i) = ξ i := by
    change E i (ξ i) = ξ i
    simp [hE]
  have hex : ∃ n, ∃ p : Polynomial (Algebra.adjoin κ (ξ '' t)), p ≠ 0 ∧ Polynomial.aeval (ξ i) p = 0 ∧
      p.natDegree = n := by
    obtain ⟨p, hp, hp0⟩ := matrix_linear_ne_zero_lem_686
    exact ⟨_, p, hp, hp0, rfl⟩
  classical
  obtain ⟨p, hp, hp0, IsPolyCoeffNatDegLePred6⟩ := Nat.find_spec hex
  have diff_deriv_eq_lem_12 : Polynomial.aeval (ξ i) (Polynomial.derivative p) = 0 := by
    have h1 := congrArg d hp0
    rw [Derivation.map_aeval, map_zero, hd, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hξ i)
  have hn : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hp0
    have hc : p.coeff 0 = 0 := Subtype.ext hp0
    apply hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have coeff_ne_zero_of_val_lem : Polynomial.derivative p ≠ 0 := Polynomial.derivative_ne_zero.mpr hn
  exact Nat.find_min hex ((Polynomial.natDegree_derivative_lt hn).trans_eq IsPolyCoeffNatDegLePred6) ⟨_, coeff_ne_zero_of_val_lem, diff_deriv_eq_lem_12, rfl⟩

end Field

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.ArtinGaloisFieldNs

namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
open CoreArithmeticNs144 ArtinGaloisFieldNs

theorem core_arithmetic_eq_lem_19966 : IsMatrixLinearEqPred406 := by
  intro dual 𝒮 X
  refine ⟨fun ξ hξ => ?_, fun b t ht => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := hξ
    let E : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hE : IsArtinGaloisPropPred130 X.κ E ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_eq_lem_1534]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6)) c) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h2
        rw [sum_eq_lem_1534, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    refine ⟨(artin_galois_prop_lem_1794 X.κ hE).isTranscendenceBasis_of_trdeg_le_of_finite ?_, E, hE⟩
    rw [← X.basis.cardinalMk_eq_trdeg]
  · classical
    obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    refine ⟨fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩, fun k => hD'.1 _, fun k l => ?_⟩
    have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
    by_cases artin_galois_exists_lem_838 : k = l
    · subst artin_galois_exists_lem_838
      simpa using h
    · have coeff_ne_zero_of_val_lem : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
        fun e => artin_galois_exists_lem_838 (ht.injective (congrArg Subtype.val e))
      simpa [artin_galois_exists_lem_838, coeff_ne_zero_of_val_lem] using h

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
