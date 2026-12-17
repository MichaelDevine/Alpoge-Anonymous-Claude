module
public import Proofs.MvPolynomial.MvpolyMatrixDet90
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531

open Matrix

theorem matrix_det_eq_lem_52 {K : Type} [CommRing K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K) (r : Fin k → K) :
    r ᵥ* M.adjugate ᵥ* M = M.det • r := by
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]

public theorem aux_lem_6874 : matrixDetSumDef_3 := by
  intro K Q E _ g k A C E₀ P col hP hdiag hrank
  classical
  have aux_sym_10077 : ∀ i q, P⁻¹ * ∑ j, C (E₀ i) j * A j q = A i q := by
    intro i q
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  obtain ⟨I, hI⟩ : ∃ I, aux_sym_4365 (fun e q => P⁻¹ * ∑ j, C e j * A j q) col I ≠ 0 := by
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
    rw [aux_sym_4365, h, det_smul, h0, mul_zero]
  have hind : LinearIndependent K fun b : Fin k => fun j : Fin g => A j (col b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_step_30459 : (Matrix.of fun j b => A j (col b)) *ᵥ c = 0 := by
      ext j
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := Matrix.eq_zero_of_mulVec_eq_zero hI' (by rw [← mulVec_mulVec, h_step_30459, mulVec_zero])
    exact congrFun h
  obtain ⟨aux_sym_6674, hrows⟩ := AuxNs4786.aux_lem_3290 K (Fin g) k _ hind
  have hinj : Function.Injective aux_sym_6674 := by
    intro a a' h
    by_contra aux_sym_8036
    exact hrows (Matrix.det_zero_of_column_eq aux_sym_8036 fun i => by simp [h])
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective aux_sym_6674 hinj
  have hcard : Fintype.card {j // j ∉ Set.range aux_sym_6674} = g - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    have h := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at h
    convert h using 1
  let σ : Fin (g - k) ⊕ Fin k ≃ Fin g := (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective aux_sym_6674 hinj)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range aux_sym_6674)))
  have h_step_52280 : ∀ i, σ (.inr i) = aux_sym_6674 i := fun i => rfl
  have h_step_42657 : matrixDef_87 A col σ = (Matrix.of fun i i' => A (aux_sym_6674 i') (col i))ᵀ := by
    ext i j
    simp [matrixDef_87, h_step_52280]
  have hμ : (matrixDef_87 A col σ).det ≠ 0 := by
    rw [h_step_42657, det_transpose]
    exact hrows
  refine ⟨hk, σ, hμ, ?_, ?_⟩
  · intro i q
    haveI : Invertible (matrixDef_87 A col σ) := (matrixDef_87 A col σ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hμ)
    have hN : (Matrix.fromBlocks (matrixDef_87 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
        (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
        (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q)).det = 0 := by
      let e : Fin k ⊕ Unit ≃ Fin (k + 1) := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      let aux_sym_9056 : Fin k ⊕ Unit → Fin g := Sum.elim (fun s => σ (.inr s)) fun _ => σ (.inl i)
      let cN : Fin k ⊕ Unit → Q := Sum.elim col fun _ => q
      have h0 := congrFun (hrank.2 (cN ∘ e.symm)) (E₀ ∘ aux_sym_9056 ∘ e.symm)
      have hfb : Matrix.fromBlocks (matrixDef_87 A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
          (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
          (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q) = Matrix.of fun a b => A (aux_sym_9056 a) (cN b) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> rfl
      rw [hfb, ← det_reindex_self e]
      rw [aux_sym_4365, Pi.zero_apply] at h0
      rw [← h0]
      congr 1
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, aux_sym_10077]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hN
    have h1 := (mul_eq_zero.mp hN).resolve_left hμ
    rw [det_unique] at h1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul] at h1
    have hd := sub_eq_zero.mp h1
    rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
    simp only [matrixDetDef_16, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, vecMul, dotProduct]
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ t, A (σ (.inl i)) (col t) * ((matrixDef_87 A col σ).det⁻¹ * (matrixDef_87 A col σ).adjugate t s) =
        (matrixDef_87 A col σ).det⁻¹ * ∑ t, A (σ (.inl i)) (col t) * (matrixDef_87 A col σ).adjugate t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]
    field_simp
    ring
  · intro I
    set aux_sym_1872 : Matrix (Fin (g - k)) (Fin k) K :=
      Matrix.of fun i s => matrixDetDef_16 A col σ i (σ (.inr s)) / (matrixDef_87 A col σ).det with aux_sym_6184
    set aux_sym_1951 : Matrix (Fin k) (Fin (g - k)) K := Matrix.of fun a i => C (I a) (σ (.inl i)) with aux_sym_10051
    set aux_sym_9049 : Matrix (Fin k) (Fin k) K := Matrix.of fun a s => C (I a) (σ (.inr s)) with h_step_48837
    have h_step_1782 : (Matrix.of fun a b => Sum.elim (fun i j => matrixDetDef_16 A col σ i j / (matrixDef_87 A col σ).det)
        (fun i => C (I i)) a (σ b)) = Matrix.fromBlocks 1 aux_sym_1872 aux_sym_1951 aux_sym_9049 := by
      ext a b
      rcases a with i | a <;> rcases b with i' | s
      · simp only [Matrix.of_apply, Sum.elim_inl, matrixDetDef_16, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        split_ifs
        · exact div_self hμ
        · exact zero_div _
      · rfl
      · rfl
      · rfl
    have aux_sym_6395 := matrix_det_lem_18 σ (matrixDetDef_16 A col σ) (fun i => C (I i)) hμ
    rw [h_step_1782, det_fromBlocks_one₁₁] at aux_sym_6395
    have h_step_37551 : ∀ i b, ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixDef_87 A col σ).adjugate) s *
        A (σ (.inr s)) (col b) = (matrixDef_87 A col σ).det * A (σ (.inl i)) (col b) := by
      intro i b
      have h := congrFun (matrix_det_eq_lem_52 (matrixDef_87 A col σ) fun t => A (σ (.inl i)) (col t)) b
      simpa [vecMul, dotProduct, matrixDef_87] using h
    have aux_sym_8200 : (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)) = (aux_sym_9049 - aux_sym_1951 * aux_sym_1872) * matrixDef_87 A col σ := by
      ext a b
      rw [Matrix.of_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, aux_sym_6184, aux_sym_10051, h_step_48837, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have h_step_2030 : ∑ s, (∑ i, C (I a) (σ (.inl i)) * (matrixDetDef_16 A col σ i (σ (.inr s)) /
          (matrixDef_87 A col σ).det)) * matrixDef_87 A col σ s b = -∑ i, C (I a) (σ (.inl i)) * A (σ (.inl i)) (col b) := by
        simp only [matrixDetDef_16, Equiv.symm_apply_apply, Sum.elim_inr]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := h_step_37551 i b
        calc ∑ s, C (I a) (σ (.inl i)) * (-((fun t => A (σ (.inl i)) (col t)) ᵥ* (matrixDef_87 A col σ).adjugate) s /
              (matrixDef_87 A col σ).det) * matrixDef_87 A col σ s b =
            -(C (I a) (σ (.inl i)) / (matrixDef_87 A col σ).det) * ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ*
              (matrixDef_87 A col σ).adjugate) s * A (σ (.inr s)) (col b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by simp only [matrixDef_87, Matrix.of_apply]; ring
          _ = _ := by
              rw [h]
              field_simp
      rw [h_step_2030]
      simp only [matrixDef_87, Matrix.of_apply]
      ring
    rw [aux_sym_8200, det_mul, ← aux_sym_6395]
    ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6531
