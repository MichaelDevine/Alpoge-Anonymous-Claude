module
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1956
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n r : ℕ}

def IsMatrixZmodLePred2 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) k ≤ PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) k

variable {ζ : PlacedTensorLiouville.Heights.SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {Z : Fin (r + 1) → towerBound → ZMod (p ^ n)}

theorem det_sum_mem_of_matrix_lem_2 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsMatrixZmodLePred2 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittSubspaceNs46 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have coeff_ne_zero_of_val_lem : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne coeff_ne_zero_of_val_lem.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ coeff_ne_zero_of_val_lem, hd]
    · have h := hξ.wittSubspaceDef_454 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82
        (ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem core_arithmetic_eq_lem_7814 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsMatrixZmodLePred2 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hT : ∀ i j, j < i → T i j = 0)
    (h_step_hyp_98 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(h_step_hyp_98 i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(h_step_hyp_98 α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have h_step_hyp_51530 : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm h_step_hyp_51530 (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := det_sum_mem_of_matrix_lem_2 hξ IsConvexMeasureExistsPred82 ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(h_step_hyp_98 α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_lt_hyp_1882 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_lt_hyp_1882]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) IsConvexMeasureExistsPred82
          (ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by                       rw [hfd]; exact hC)) h_step_hyp_98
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

theorem matrix_linear_le_lem_2316 {a : AbsAbsStruct r} (hra : IsConvexMeasureLePred114 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ matrix_linear_eq_lem_80 p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem matrix_linear_prop_lem_1902 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hrc : IsConvexMeasureLePred114 p (convexMeasureDef_830 c U)) :
    IsMatrixZmodLePred2 (convexMeasureDef_4 (m + 1) c) := by
  intro α γ hαγ k
  rw [witt_subspace_eq_lem_2210 hc, witt_subspace_eq_lem_2210 hc]
  obtain ⟨μ, hμ, hpos⟩ := witt_subspace_exists_lem_144 hUI ok
  have h := matrix_linear_le_lem_2316 hrc hαγ k μ hμ
  simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1956

namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs252
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1956

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrix_linear_eq_lem_12214 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y)
    (h_step_hyp_59334 : IsConvexMeasureLePred114 p (convexMeasureDef_830 y U)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {x : WittSubspaceNs46 p} (hx : IsUnit x) (v : ℤ) :
    tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) =
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
  classical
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
    ext i l : 1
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
          hξ.2.pull Z _ 1 _ IsConvexMeasureExistsPred82 h_step_hyp_10218
            (ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixDef_820 r (v : WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) y) := by rw [hM]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ s : WittSubspaceNs46 p, ξ Z (matrixDef_820 r s) (convexMeasureDef_4 (m + 1) y) = ξ Z 1 (convexMeasureDef_4 (m + 1) y) := by
    intro s
    have h := core_arithmetic_eq_lem_7814 hξ.2 IsConvexMeasureExistsPred82 (matrix_linear_prop_lem_1902 hUI ok hy h_step_hyp_59334) (T := matrixDef_820 r s) (C := 1)
      (fun i j hij => (det_lt_lem_18 r s).1 hij) (fun i => by rw [(det_lt_lem_18 r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [h_exists_hyp_210, mvpoly_poly_ideal_exists_lem_42, ← mvpoly_poly_ideal_exists_lem_42 x]
  exact convex_measure_eq_lem_1112 S hU hUI ok hξ hy hc IsConvexMeasureExistsPred82 x

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs252
