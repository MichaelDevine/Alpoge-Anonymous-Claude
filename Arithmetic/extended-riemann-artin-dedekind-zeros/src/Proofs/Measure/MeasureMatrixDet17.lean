module
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Finset.NnrealFinset20
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs14
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs1417

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

def matrixZmodDef_22 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem matrix_lem_81 (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem zmod_of_matrix_lem {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    matrixZmodDef_22 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * matrixZmodDef_22 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixZmodDef_22, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixZmodDef_22, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem matrix_zmod_eq_lem_27 : matrixZmodDef_22 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixZmodDef_22]
  · simp [matrixZmodDef_22, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem zmod_eq_lem_66 (s : ZMod (p ^ n)) : matrixZmodDef_22 (matrixDef_314 r s) = matrixDef_314 r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [matrixZmodDef_22, matrixDef_314, Matrix.of_apply]
  ring

theorem zmod_lem_105 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hia : auxDef_13596 p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hG : AuxNs2909 G) :
    aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      aux_sym_9833.Cone.aux_decl_413 S n a G := by
  have aux_sym_8036 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := aux_sym_9833.Cone.zmod_lem_109 S ha aux_sym_8036 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [aux_eq_lem_6598 aux_sym_8036] using h

theorem aux_lem_33349 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hia : auxDef_13596 p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 G →
      aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => matrixZmodDef_22 M *ᵥ G ω) = aux_sym_9833.Cone.aux_decl_413 S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 G →
        aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => matrixZmodDef_22 (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          aux_sym_9833.Cone.aux_decl_413 S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(matrix_lem_81 i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : AuxNs2909 fun ω => matrixZmodDef_22 M *ᵥ G ω := by
      refine of_matrix_det_lem_47 hG (det_of_matrix_lem_21 (fun j l h => ?_) fun j => ?_)
      · simp only [matrixZmodDef_22, Matrix.of_apply, hu h, mul_zero]
      · simp [matrixZmodDef_22, hd j]
    rw [zmod_of_matrix_lem hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [zmod_lem_105 S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem det_of_matrix_zmod_lem (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem zmod_lem_49 {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem le_of_zmod_lem_10 {A : aux_decl_584 r} (hA : auxDef_3059 n A) {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F)
    {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n A F) u := by
  rw [aux_sym_876]
  unfold aux_sym_9833.Cone.aux_decl_413
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_lem_175 u _ _)
  rw [aux_sym_876]
  exact aux_sym_9833.Cone.aux_lem_3482 S (hA α) (aux_lem_25377 hF α) hu

end aux_sym_10207.AuxNs829.MeasureMatrixNs14
