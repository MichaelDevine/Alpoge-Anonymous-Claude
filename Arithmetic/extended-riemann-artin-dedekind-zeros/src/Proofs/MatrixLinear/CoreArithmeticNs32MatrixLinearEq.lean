module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 Classical

variable (p : ℕ) [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

theorem matrix_linear_eq_of_zmod_lem_124 (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    zmodDef_6 p (Finset.univ.image b) z' s' = zmodDef_6 p (Finset.univ.image a) z s := by
  have log_height_finrank_le_lem_62 : ∀ u : OnePoint (ZMod p), PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) • PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (AlgClosureLoc6 p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p u) = u :=
    fun u => Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective u
  have hN : (Finset.univ.image b).map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) =
      ((Finset.univ.image a).map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)).image
        ((γ.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_finrank_le_lem_62]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_finrank_le_lem_62]⟩
  unfold zmodDef_6
  rw [hN, ← hs, log_height_finrank_le_lem_62, ← convex_measure_eq_lem_5206 p ((Finset.univ.image a).map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
    (fun v => z (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)
    (γ.map (algebraMap (ZMod p) (AlgClosureLoc6 p)))]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← log_height_finrank_le_lem_62, hinv, hinv, hz]

theorem zmod_eq_lem_1128 (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    zmodDef_6 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      zmodDef_6 p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h_ne_zero_hyp_740 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have h_ne_zero_hyp_160 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have matrix_linear_eq_zero_lem_508 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 h_ne_zero_hyp_740
  have diff_det_eq_of_matrix_lem_6 : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using h_ne_zero_hyp_740
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ diff_det_eq_of_matrix_lem_6 with h_step_hyp_14522
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have h_le_hyp_11354 : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [h_ne_zero_hyp_160]
  have h_le_hyp_5350 : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [matrix_linear_eq_zero_lem_508, h_ne_zero_hyp_740]
  have h_step_hyp_3590 : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact h_le_hyp_11354
    · exact h_le_hyp_5350
    · exact h_step_hyp_3590
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have h_eq_hyp_1326 := matrix_linear_eq_of_zmod_lem_124 p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at h_eq_hyp_1326
  rw [← h_eq_hyp_1326]
  have norm_le_lem_352 : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_le_hyp_11354.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_le_hyp_5350.symm
  have matrix_linear_eq_zero_lem_1390 : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 h_step_hyp_3590.symm
  unfold zmodDef_6
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  have hinv : Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p u) = u :=
    Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, matrix_linear_eq_zero_lem_1390]
  · rw [h1, hi1]
  · rw [h2, norm_le_lem_352]

end ArtinDedekindLSeries.CoreArithmeticNs32
