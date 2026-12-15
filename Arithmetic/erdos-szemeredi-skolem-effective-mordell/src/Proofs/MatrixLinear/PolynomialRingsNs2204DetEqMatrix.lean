module
public import Proofs.PolynomialRings.PolynomialRingsNs2204MapsWittSubspaceMvpoly
public import Proofs.MatrixLinear.WittSubspaceNs836MvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204

open Matrix

theorem det_eq_of_matrix_lem_112 {K : Type} [CommRing K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K) (r : Fin k → K) :
    r ᵥ* M.adjugate ᵥ* M = M.det • r := by
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]

public theorem sum_eq_lem_528 : IsDetSumExistsPred := by
  intro K Q E _ g k A C E₀ P col hP hdiag hrank
  classical
  have artin_galois_le_lem_3434 : ∀ i q, P⁻¹ * ∑ j, C (E₀ i) j * A j q = A i q := by
    intro i q
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  obtain ⟨I, hI⟩ : ∃ I, IsSubmoduleMatrixDetExistsPred2 (fun e q => P⁻¹ * ∑ j, C e j * A j q) col I ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrank.1 (funext h)
  have hI' : ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)).det ≠ 0 := by
    intro h0
    apply hI
    have h : (Matrix.of fun a b => P⁻¹ * ∑ j, C (I a) j * A j (col b)) =
        P⁻¹ • ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)) := by
      ext a b
      simp [Matrix.mul_apply]
    rw [IsSubmoduleMatrixDetExistsPred2, h, det_smul, h0, mul_zero]
  have hind : LinearIndependent K fun b : Fin k => fun j : Fin g => A j (col b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_step_hyp_34548 : (Matrix.of fun j b => A j (col b)) *ᵥ c = 0 := by
      ext j
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := Matrix.eq_zero_of_mulVec_eq_zero hI' (by rw [← mulVec_mulVec, h_step_hyp_34548, mulVec_zero])
    exact congrFun h
  obtain ⟨polynomial_rings_eq_lem_4394, hrows⟩ := WittSubspaceNs836.matrix_linear_eq_lem_1372 K (Fin g) k _ hind
  have hinj : Function.Injective polynomial_rings_eq_lem_4394 := by
    intro a a' h
    by_contra coeff_ne_zero_of_val_lem
    exact hrows (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun i => by simp [h])
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective polynomial_rings_eq_lem_4394 hinj
  have hcard : Fintype.card {j // j ∉ Set.range polynomial_rings_eq_lem_4394} = g - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    have h := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at h
    convert h using 1
  let σ : Fin (g - k) ⊕ Fin k ≃ Fin g := (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective polynomial_rings_eq_lem_4394 hinj)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range polynomial_rings_eq_lem_4394)))
  have h_step_hyp_59072 : ∀ i, σ (.inr i) = polynomial_rings_eq_lem_4394 i := fun i => rfl
  have h_step_hyp_48218 : matrixDef_244 A col σ = (Matrix.of fun i i' => A (polynomial_rings_eq_lem_4394 i') (col i))ᵀ := by
    ext i j
    simp [matrixDef_244, h_step_hyp_59072]
  have hμ : (matrixDef_244 A col σ).det ≠ 0 := by
    rw [h_step_hyp_48218, det_transpose]
    exact hrows
  refine ⟨hk, σ, hμ, ?_, ?_⟩
  · intro i q
    haveI : Invertible (matrixDef_244 A col σ) := (matrixDef_244 A col σ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hμ)
    have hN : (Matrix.fromBlocks (matrixDef_244 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
        (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
        (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q)).det = 0 := by
      let e : Fin k ⊕ Unit ≃ Fin (k + 1) := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      let matrixLinearDef_1332 : Fin k ⊕ Unit → Fin g := Sum.elim (fun s => σ (.inr s)) fun _ => σ (.inl i)
      let cN : Fin k ⊕ Unit → Q := Sum.elim col fun _ => q
      have h0 := congrFun (hrank.2 (cN ∘ e.symm)) (E₀ ∘ matrixLinearDef_1332 ∘ e.symm)
      have hfb : Matrix.fromBlocks (matrixDef_244 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
          (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
          (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q) = Matrix.of fun a b => A (matrixLinearDef_1332 a) (cN b) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> rfl
      rw [hfb, ← det_reindex_self e]
      rw [IsSubmoduleMatrixDetExistsPred2, Pi.zero_apply] at h0
      rw [← h0]
      congr 1
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, artin_galois_le_lem_3434]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hN
    have h1 := (mul_eq_zero.mp hN).resolve_left hμ
    rw [det_unique] at h1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul] at h1
    have hd := sub_eq_zero.mp h1
    rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
    simp only [polynomialRingsDef_566, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, vecMul, dotProduct]
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ t, A (σ (.inl i)) (col t) * ((matrixDef_244 A col σ).det⁻¹ * (matrixDef_244 A col σ).adjugate t s) =
        (matrixDef_244 A col σ).det⁻¹ * ∑ t, A (σ (.inl i)) (col t) * (matrixDef_244 A col σ).adjugate t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]
    field_simp
    ring
  · intro I
    set MatrixLinearNs540 : Matrix (Fin (g - k)) (Fin k) K :=
      Matrix.of fun i s => polynomialRingsDef_566 A col σ i (σ (.inr s)) / (matrixDef_244 A col σ).det with val_fld_3706
    set CoreArithmeticNs782 : Matrix (Fin k) (Fin (g - k)) K := Matrix.of fun a i => C (I a) (σ (.inl i)) with prop_fld_2190
    set AbelianHeightsNs490 : Matrix (Fin k) (Fin k) K := Matrix.of fun a s => C (I a) (σ (.inr s)) with h_eq_hyp_8532
    have h_sum_hyp_6 : (Matrix.of fun a b => Sum.elim (fun i j => polynomialRingsDef_566 A col σ i j / (matrixDef_244 A col σ).det)
        (fun i => C (I i)) a (σ b)) = Matrix.fromBlocks 1 MatrixLinearNs540 CoreArithmeticNs782 AbelianHeightsNs490 := by
      ext a b
      rcases a with i | a <;> rcases b with i' | s
      · simp only [Matrix.of_apply, Sum.elim_inl, polynomialRingsDef_566, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        split_ifs
        · exact div_self hμ
        · exact zero_div _
      · rfl
      · rfl
      · rfl
    have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_lem_110 σ (polynomialRingsDef_566 A col σ) (fun i => C (I i)) hμ
    rw [h_sum_hyp_6, det_fromBlocks_one₁₁] at diff_det_eq_of_matrix_lem_6
    have h_supp_mem_hyp_58 : ∀ i b, ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixDef_244 A col σ).adjugate) s *
        A (σ (.inr s)) (col b) = (matrixDef_244 A col σ).det * A (σ (.inl i)) (col b) := by
      intro i b
      have h := congrFun (det_eq_of_matrix_lem_112 (matrixDef_244 A col σ) fun t => A (σ (.inl i)) (col t)) b
      simpa [vecMul, dotProduct, matrixDef_244] using h
    have mvpoly_poly_tot_deg_le_lem_206 : (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)) = (AbelianHeightsNs490 - CoreArithmeticNs782 * MatrixLinearNs540) * matrixDef_244 A col σ := by
      ext a b
      rw [Matrix.of_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, val_fld_3706, prop_fld_2190, h_eq_hyp_8532, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have h_eq_hyp_322 : ∑ s, (∑ i, C (I a) (σ (.inl i)) * (polynomialRingsDef_566 A col σ i (σ (.inr s)) /
          (matrixDef_244 A col σ).det)) * matrixDef_244 A col σ s b = -∑ i, C (I a) (σ (.inl i)) * A (σ (.inl i)) (col b) := by
        simp only [polynomialRingsDef_566, Equiv.symm_apply_apply, Sum.elim_inr]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := h_supp_mem_hyp_58 i b
        calc ∑ s, C (I a) (σ (.inl i)) * (-((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixDef_244 A col σ).adjugate) s /
              (matrixDef_244 A col σ).det) * matrixDef_244 A col σ s b =
            -(C (I a) (σ (.inl i)) / (matrixDef_244 A col σ).det) * ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ*
              (matrixDef_244 A col σ).adjugate) s * A (σ (.inr s)) (col b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by simp only [matrixDef_244, Matrix.of_apply]; ring
          _ = _ := by
              rw [h]
              field_simp
      rw [h_eq_hyp_322]
      simp only [matrixDef_244, Matrix.of_apply]
      ring
    rw [mvpoly_poly_tot_deg_le_lem_206, det_mul, ← diff_det_eq_of_matrix_lem_6]
    ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs2204
