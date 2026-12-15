module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints
public import Proofs.ConvexMeasure.ConvexMeasureNs1460ConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1526
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n r : ℕ}

theorem matrix_linear_eq_of_matrix_det_lem_138 {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hw : IsUnit w.det) : IsFrame w :=
  ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem hw

def IsMatrixZmodLePred (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) k ≤ PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) k

variable {ζ : PlacedTensorLiouville.Heights.SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {Z : Fin (r + 1) → towerBound → ZMod (p ^ n)}

theorem det_sum_mem_of_matrix_lem_4 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsMatrixZmodLePred a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittSubspaceNs46 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have h_ne_hyp_318 : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have coeff_ne_zero_of_val_lem : α ≠ γ := ne_of_gt h_ne_hyp_318
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne coeff_ne_zero_of_val_lem.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ coeff_ne_zero_of_val_lem, hd]
    · have h := hξ.wittSubspaceDef_454 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 (matrix_linear_eq_of_matrix_det_lem_138 hw')
        (fun k => ha α γ h_ne_hyp_318.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem matrix_linear_eq_of_matrix_det_lem_80 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsMatrixZmodLePred a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hT : ∀ i j, i < j → T i j = 0)
    (h_step_hyp_98 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → WittSubspaceNs46 p := fun i j => ↑(h_step_hyp_98 i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have h_mem_hyp_230 : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have h_step_hyp_37440 : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [h_step_hyp_37440 ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s artin_galois_exists_of_submodule_matrix_lem ih
      have hα : α ∉ s := fun h => lt_irrefl α (artin_galois_exists_of_submodule_matrix_lem α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, h_mem_hyp_230 _ i (Finset.mem_insert_self i s), h_step_hyp_37440 s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [h_step_hyp_37440 s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (artin_galois_exists_of_submodule_matrix_lem γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [h_mem_hyp_230 _ i (Finset.mem_insert_of_mem hs), h_mem_hyp_230 s i hs]
          · rw [h_step_hyp_37440 _ i (by simp [hi, hs]), h_step_hyp_37440 s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := det_sum_mem_of_matrix_lem_4 hξ IsConvexMeasureExistsPred82 ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_lt_hyp_1882 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, h_mem_hyp_230 _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_lt_hyp_1882]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) IsConvexMeasureExistsPred82 (matrix_linear_eq_of_matrix_det_lem_138 (by rw [hfd]; exact hC)) h_step_hyp_98
    _ = ξ Z C a := hfin

theorem witt_subspace_le_of_abs_sum_lem {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, witt_subspace_le_of_abs_sum_lem hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem witt_subspace_eq_lem_2210 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin (m + 1) => convexMeasureDef_4 (m + 1) c (i, j)) l = c i l := by
  have h := witt_subspace_le_of_abs_sum_lem (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem witt_subspace_exists_lem_144 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) :
    ∃ μ ∈ matrix_linear_eq_lem_80 p, 0 < artinGaloisDef_1432 U μ := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have h0 : artinGaloisDef_1432 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (coeff_ne_zero_of_val_lem μ (hUI hμ)) (by positivity)
    · simp [artinGaloisDef_1432, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [primeIntegralPrimeDef] at h

theorem matrix_linear_prop_lem_170 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) :
    IsMatrixZmodLePred (convexMeasureDef_4 (m + 1) c) := by
  intro α γ h_ne_hyp_318 k
  rw [witt_subspace_eq_lem_2210 hc, witt_subspace_eq_lem_2210 hc]
  obtain ⟨μ, hμ, hpos⟩ := witt_subspace_exists_lem_144 hUI ok
  have h := matrix_linear_le_lem_672 hfc h_ne_hyp_318 k μ hμ
  simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem matrix_linear_exists_of_deriv_nat_deg_lem (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, matrix_linear_exists_of_deriv_nat_deg_lem f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem card_le_of_mvpoly_poly_lem_20 {n j k : ℕ} (hj : j < n) (hk : k < n) :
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

theorem abel (n : ℕ) (f g : ℕ → ℝ) (matrix_eq_lem_224 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [card_le_of_mvpoly_poly_lem_20 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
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
        rw [matrix_linear_exists_of_deriv_nat_deg_lem f i n hi', matrix_linear_exists_of_deriv_nat_deg_lem g i n hi', matrix_eq_lem_224, hgn, sub_zero, sub_zero]

theorem sum_mem_lem_1954 (n : ℕ) (f g : ℕ → ℝ) (matrix_eq_lem_224 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g matrix_eq_lem_224 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1526

namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2482
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1526

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrix_linear_eq_of_matrix_lem_510 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : IsConvexMeasureEqZeroPred4 (m + 1) c') (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hw : IsFrame w) :
    tensorLiouvilleDef_126 (ξ Z w (convexMeasureDef_4 (m + 1) c)) (ξ Z w (convexMeasureDef_4 (m + 1) c')) = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c' U) := by
  rw [hξ.2.gram Z w _ _ IsConvexMeasureExistsPred82 hw, Fintype.sum_prod_type]
  unfold primeSumPrimeDef
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
      Heights.matrixMatrixDef_4 (Fin (r + 1)) (m + 1) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) (α, j) (β, k) * (convexMeasureDef_4 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) * (convexMeasureDef_4 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Heights.matrixMatrixDef_4, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Heights.matrixMatrixDef_4, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), IsConvexMeasureEqZeroPred4 (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) * (convexMeasureDef_4 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    intro j k
    simp only [convexMeasureDef_4]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [sum_mem_lem_1954 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [AnalyticZeroFree.Cone.matrixMatrixDef_4, convexMeasureDef_830, AnalyticZeroFree.Cone.ConvexMeasureNs1460.convex_measure_lt_lem_92, AnalyticZeroFree.Cone.ConvexMeasureNs1460.convex_measure_mem_lem_300 hUI,
    AnalyticZeroFree.Cone.ConvexMeasureNs1460.sum_mem_lem_1210]
  rw [Finset.sum_mul]

theorem convex_measure_eq_lem_2464 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U))
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {x : WittSubspaceNs46 p} {v : ℤ} (hxv : IsUnit (x - (v : WittSubspaceNs46 p))) :
    tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) =
      primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, val_fld_5822, h_step_hyp_22696, val_fld_6406, h_step_hyp_62148⟩ := matrix_det_eq_lem_22 r x (v : WittSubspaceNs46 p) hxv
  have hE : MatrixLinearNs1134 fun ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _
  have matrix_linear_exists_lem_288 : ∀ α ω, sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]
    push_cast
    rfl
  have hL : (fun α ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact matrix_linear_exists_lem_288 α ω
  have h_step_hyp_10218 : MatrixLinearNs1134 fun ω α => ∑ β, (((matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (matrix_linear_exists_lem_288 α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) *
      (matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDef_820 r (v : WittSubspaceNs46 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, matrixDef_820]
    push_cast
    rfl
  have h_exists_hyp_210 : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) v = ξ Z (matrixDef_820 r (v : WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) y) :=
    calc zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) v
        = S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) (fun α ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (convexMeasureDef_4 (m + 1) y) := convex_measure_eq_of_zmod_lem_262 S hy hU hUI hE
      _ = ξ (fun α ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (convexMeasureDef_4 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (convexMeasureDef_4 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (matrixDef_820 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittSubspaceNs46 p))
            (convexMeasureDef_4 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ IsConvexMeasureExistsPred82 h_step_hyp_10218 (matrix_linear_eq_of_matrix_det_lem_138 (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixDef_820 r (v : WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) y) := by rw [hM]
  have e2 : matrixDef_820 r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [poly_matrix_det_eq_lem, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have h_step_hyp_27864 : IsConvexMeasureEqZeroPred4 (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have h_eq_hyp_6812 : ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) = ξ Z C (convexMeasureDef_4 (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, matrix_linear_eq_of_matrix_det_lem_80 (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 IsConvexMeasureExistsPred82 (matrix_linear_prop_lem_170 hUI ok hc hfc) (fun i j hij => val_fld_6406 (Fin.rev_lt_rev.mpr hij))
      (fun i => h_step_hyp_62148 _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (convexMeasureDef_4 (m + 1) fun i => c (Fin.rev i)) IsConvexMeasureExistsPred82 (matrix_linear_eq_of_matrix_det_lem_138 hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        convexMeasureDef_4 (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = convexMeasureDef_4 (m + 1) c := by
      funext q
      simp [convexMeasureDef_4]
    rw [hw] at hs
    exact hs.symm
  rw [h_exists_hyp_210, h1, matrix_linear_eq_of_matrix_det_lem_80 (T := T₁) (C := C) hξ.2 IsConvexMeasureExistsPred82 (matrix_linear_prop_lem_170 hUI ok hy hfy)
    (fun i j hij => val_fld_5822 (OrderDual.toDual_lt_toDual.mpr hij)) h_step_hyp_22696 hC, h_eq_hyp_6812,
    matrix_linear_eq_of_matrix_lem_510 S hUI hξ hy h_step_hyp_27864 IsConvexMeasureExistsPred82 (matrix_linear_eq_of_matrix_det_lem_138 hC)]
  rfl

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2482
