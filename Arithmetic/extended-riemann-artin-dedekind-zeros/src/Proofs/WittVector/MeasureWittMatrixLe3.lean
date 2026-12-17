module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.WittVector.WittMatrixDet24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureWittNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem finset_sum_le_of_nnreal_lem_5 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, finset_sum_le_of_nnreal_lem_5 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem aux_eq_lem_10323 (hc : nnrealDef_51 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j : Fin (m + 1) => aux_decl_62 (m + 1) c (i, j)) l = c i l := by
  have h := finset_sum_le_of_nnreal_lem_5 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem aux_lt_lem_982 (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) : ∃ μ ∈ aux_decl_165 p, 0 < aux_sym_9676 U μ := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have h0 : aux_sym_9676 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (aux_sym_8036 μ (hUI hμ)) (by positivity)
    · simp [aux_sym_9676, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [integralPrimeNnrealDef] at h

theorem aux_le_lem_9408 (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hc : nnrealDef_51 (m + 1) c) (hic : auxDef_13596 p (aux_sym_10075 c U))
    (i : Fin r) (k : ℕ) :
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j : Fin (m + 1) => aux_decl_62 (m + 1) c (i.castSucc, j)) (k + 1) ≤
      aux_sym_4249.AuxNs1028.aux_sym_5807 (fun j : Fin (m + 1) => aux_decl_62 (m + 1) c (i.succ, j)) k := by
  rw [aux_eq_lem_10323 hc, aux_eq_lem_10323 hc]
  obtain ⟨μ, hμ, hpos⟩ := aux_lt_lem_982 hUI ok
  have h := hic.2 i k μ hμ
  simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def matrixDef_150 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p) :=
  Matrix.of fun i l => (p : AuxNs265 p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem matrix_lem_81 (i : Fin r) (y : AuxNs265 p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem of_matrix_lem_254 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : AuxNs265 p) :
    matrixDef_150 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : AuxNs265 p) * y) * matrixDef_150 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixDef_150, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixDef_150, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem matrix_eq_lem_288 : matrixDef_150 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixDef_150]
  · simp [matrixDef_150, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem aux_eq_lem_3039 (y : AuxNs265 p) : matrixDef_150 (matrixDef_314 r y) = matrixDef_314 r ((p : AuxNs265 p) * y) := by
  ext i l
  simp only [matrixDef_150, matrixDef_314, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem eq_of_matrix_lem_520 (a b : Fin (r + 1)) (t : AuxNs265 p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem of_matrix_lem_109 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : AuxNs265 p) : AuxNs564 (matrixDef_150 M * matrixDef_314 r x) := by
  refine AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 ?_
  have hs : (matrixDef_150 M).BlockTriangular id := fun j l h => by simp only [matrixDef_150, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, det_eq_lem_36]
  simp [matrixDef_150, hd]

theorem eq_of_matrix_lem_297 (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (hic : auxDef_13596 p (aux_sym_10075 c U)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) (i : Fin r) (y : AuxNs265 p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixDef_150 M * matrixDef_314 r x) (aux_decl_62 (m + 1) c) = ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (matrixDef_150 (transvection i.castSucc i.succ y * M) * matrixDef_314 r x) (aux_decl_62 (m + 1) c) =
        ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(matrix_lem_81 i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have aux_sym_8036 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := of_matrix_lem_109 hu hd x
    have hs := hξ.2.aux_sym_4519 Z (matrixDef_150 M * matrixDef_314 r x) (aux_decl_62 (m + 1) c) i.castSucc i.succ 1 y aux_sym_8036 aux_sym_5944 hw
      (fun k => aux_le_lem_9408 hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [of_matrix_lem_254 hu, Matrix.mul_assoc, eq_of_matrix_lem_520]
    exact hs.trans hm

theorem eq_of_coeff_lem_12 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (hic : auxDef_13596 p (aux_sym_10075 c U)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {x x' : AuxNs265 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) = ξ Z (matrixDef_314 r x') (aux_decl_62 (m + 1) c) := by
  obtain ⟨y, hy⟩ := AuxNs4129.AuxNs100.AuxNs3209.of_coeff_lem_17 (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := of_matrix_lem_291 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixDef_150 M * matrixDef_314 r x) (aux_decl_62 (m + 1) c) = ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [matrix_eq_lem_288, Matrix.one_mul]⟩
    (fun M i t hM => eq_of_matrix_lem_297 S hUI ok hξ hc hic aux_sym_5944 x M i t hM) y
  have hx' : x' = (p : AuxNs265 p) * y + x := by rw [← hy]; ring
  rw [hx', ← aux_eq_lem_11843, ← aux_eq_lem_3039, hQ.2.2]

end aux_sym_10207.AuxNs829.MeasureWittNs
