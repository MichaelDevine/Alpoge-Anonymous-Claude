module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.WittVector.MeasureWittMatrixLe3
public import Proofs.Measure.MeasureMatrixDet26
public import Proofs.Measure.MeasureMatrixDet23
public import Proofs.Measure.MeasureMatrixZmod9
public import Proofs.WittVector.WittMatrixDet24
public import Proofs.Measure.MeasurableMeasurePrimeEq4
public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs829.MeasureMatrixNs34

theorem aux_sym_3364 (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, aux_sym_3364 f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem aux_sym_4293 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (aux_sym_875 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [aux_sym_4293 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [aux_sym_3364 f i n hi', aux_sym_3364 g i n hi', aux_sym_875, hgn, sub_zero, sub_zero]

theorem finset_sum_mem_lem_88 (n : ℕ) (f g : ℕ → ℝ) (aux_sym_875 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g aux_sym_875 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end aux_sym_10207.AuxNs829.MeasureMatrixNs34

namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem MeasureMatrixNs34.aux_lem_24145 (r : ℕ) (x : AuxNs265 p) : AuxNs564 (matrixDef_314 r x) :=
  aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by rw [det_eq_lem_36]; exact isUnit_one)

theorem eq_of_coeff_lem_12 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (hic : auxDef_13596 p (aux_sym_10075 c U)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {x x' : AuxNs265 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) = ξ Z (matrixDef_314 r x') (aux_decl_62 (m + 1) c) :=
  MeasureWittNs.eq_of_coeff_lem_12 S hU hUI ok hξ hc hic aux_sym_5944 hx

theorem of_nnreal_lem_151 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (hfc : AuxNs3837 p (aux_sym_10075 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y) (hfy : AuxNs3837 p (aux_sym_10075 y U))
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {x : AuxNs265 p} {v : ℤ} (hxv : IsUnit (x - (v : AuxNs265 p))) :
    aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) =
      primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) :=
  MeasureMatrixNs48.of_nnreal_lem_151 S hU hUI ok hξ hc hfc hy hfy aux_sym_5944 hxv

theorem of_nnreal_lem_52 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : nnrealDef_51 (m + 1) c') (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω)
    (x : AuxNs265 p) :
    aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c')) =
      primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c' U) := by
  rw [hξ.2.gram Z (matrixDef_314 r x) _ _ aux_sym_5944 (MeasureMatrixNs34.aux_lem_24145 r x), Fintype.sum_prod_type]
  unfold primeSumDef
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
      AuxNs1028.aux_decl_156 (Fin (r + 1)) (m + 1) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) (α, j) (β, k) * (aux_decl_62 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) * (aux_decl_62 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [AuxNs1028.aux_decl_156, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [AuxNs1028.aux_decl_156, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), nnrealDef_51 (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (aux_decl_62 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) * (aux_decl_62 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    intro j k
    simp only [aux_decl_62]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [MeasureMatrixNs34.finset_sum_mem_lem_88 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [aux_sym_9833.Cone.aux_decl_156, aux_sym_10075, aux_sym_9833.Cone.AuxNs4630.eq_of_nnreal_lem_120, aux_sym_9833.Cone.AuxNs4630.aux_eq_lem_9078 hUI,
    aux_sym_9833.Cone.AuxNs4630.eq_of_nnreal_lem_320]
  rw [Finset.sum_mul]

theorem zmod_lem_47 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (x : AuxNs265 p) :
    AuxStruct273 fun E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_314 r x) (aux_decl_62 (m + 1) c) :=
  (MeasureMatrixNs25.zmod_lem_131 S hU hUI ok hξ hc x).1

theorem aux_le_lem_8794 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) {u : W.M.F} (hu : AuxNs3134 u) :
    0 ≤ aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) u := by
  have h := MeasureMatrixNs25.zmod_lem_131 S hU hUI ok hξ hc x
  exact aux_le_lem_4315 h.1 h.2 aux_sym_5944 hu

theorem aux_lem_1174 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) :
    aux_sym_34 (fun ω α => Z α ω) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) := by
  intro g hg
  rw [hξ.2.aux_sym_2144 Z (matrixDef_314 r x) _ g aux_sym_5944 (MeasureMatrixNs34.aux_lem_24145 r x)]
  have e : (fun α => aux_decl_574 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem aux_le_lem_7148 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) (B : aux_sym_788) :
    -aux_sym_8858 p (m + 1) (aux_sym_10075 c U) ≤ aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) (B.aux_sym_191 W) :=
  MeasureMatrixNs9.aux_le_lem_7148 S hU hUI ok hξ hc aux_sym_5944 x B

end aux_sym_10207.AuxNs829
