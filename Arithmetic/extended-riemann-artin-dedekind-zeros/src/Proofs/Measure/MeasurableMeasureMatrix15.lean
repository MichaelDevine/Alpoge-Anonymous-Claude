module

public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Polynomial.PolyMatrixDetEq27

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349.AuxNs3225
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

namespace MeasurableMeasureNs32

theorem aux_lem_19081 : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω) := by
  have h := aux_lem_18355 (p := p) (m := m) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  simpa [aux_sym_2772, aux_sym_1256.aux_sym_53] using h

theorem nnreal_lt_lem_5 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) =
      aux_sym_10075 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [aux_sym_10075, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem nnreal_lt_lem_9 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    nnrealDef_51 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem of_measurable_lem_36 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) :
    auxDef_3059 n (fun i => k i • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) := by
  rw [nnreal_lt_lem_5 k n U]
  exact AuxNs6437.of_measurable_nnreal_lem_25 (nnreal_lt_lem_9 _ _) hU hUI

theorem nnreal_lt_lem_23 (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    aux_sym_10075 y U + auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev = aux_sym_10075 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [aux_sym_10075, auxDef_280, Pi.add_apply, Function.comp_apply, Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem nnreal_lt_lem_11 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : nnrealDef_51 n y) :
    nnrealDef_51 n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem nnreal_lt_lem_19 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : nnrealDef_51 n y) (hgy : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U)) :
    auxDef_11061 p (aux_sym_10075 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * aux_sym_9676 U μ
          = y i.castSucc j * aux_sym_9676 U μ + ((i : ℕ) : ℝ≥0) * aux_sym_9676 U μ := by ring
      _ ≤ (y i.succ j * aux_sym_9676 U μ + aux_sym_9676 U μ) + ((i : ℕ) : ℝ≥0) * aux_sym_9676 U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * aux_sym_9676 U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end MeasurableMeasureNs32

theorem of_nnreal_lem_331 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y)
    (hfy : AuxNs3837 p (aux_sym_10075 y U)) (hgy : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U)) :
    zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) ⊞₂
        zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 =
      zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 1 ⊞₂
        zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 := by
  classical
  set Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => aux_sym_2772 (m := m) ι r α ω with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z := MeasurableMeasureNs32.aux_lem_19081 ι
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have h_step_4636 : auxDef_3059 (m + 1) (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy h_step_14736 hUI
  have hUT : auxDef_3059 (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) :=
    MeasurableMeasureNs32.of_measurable_lem_36 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_step_14736 hUI
  have hfU : AuxNs3837 p (auxDef_280 r (m + 1) (aux_sym_9676 U)) := by
    intro i j μ _
    simp only [auxDef_280, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_step_27097 : auxDef_3059 (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have h_step_50997 : auxDef_3059 (m + 1) (aux_sym_10075 y U ∘ Fin.rev) := fun i => h_step_4636 (Fin.rev i)
  have h_step_8698 := MeasurableMeasureNs32.nnreal_lt_lem_23 y (m + 1) U
  have h_step_44532 := AuxNs6437.of_measurable_nnreal_lem_25 (MeasurableMeasureNs32.nnreal_lt_lem_11 hy) h_step_14736 hUI
  have aux_sym_9763 : auxDef_11061 p _ := MeasurableMeasureNs32.nnreal_lt_lem_19 hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_step_16399, hT₂, h_step_34723⟩ :=
    PolyMatrixNs34.matrix_det_eq_lem_112 (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have h_step_48370 : AuxNs2909 fun ω => C *ᵥ Z ω := AuxNs1417.of_matrix_det_lem_47 aux_sym_5944 hC
  have h_step_51473 : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, aux_eq_lem_9915]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have h_step_299 : (fun ω => aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [aux_sym_8814]
  have h_step_15457 : (fun ω => aux_sym_8814 ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [aux_sym_8814, aux_eq_lem_9915]
  have hL : zmodDef_173 S (m + 1) (aux_sym_10075 y U) Z ⊞₂ zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) Z 0 =
      aux_sym_9833.Cone.aux_decl_413 S (m + 1) (aux_sym_10075 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold zmodDef_173 zmodDef_34
    rw [h_step_15457, AuxNs1417.eq_of_zmod_lem_145 (S := S) h_step_50997 aux_sym_5944, AuxNs1417.eq_of_zmod_lem_145 (S := S) hUT aux_sym_5944,
      show (aux_sym_10075 y U ∘ Fin.rev) ∘ Fin.rev = aux_sym_10075 y U by funext i; simp,
      ← aux_sym_9833.Cone.aux_eq_lem_7198 (S := S) h_step_4636 h_step_27097 (AuxNs1417.of_zmod_lem_102 aux_sym_5944), h_step_8698, h_step_51473]
    exact eq_of_matrix_zmod_lem_78 (S := S) h_step_44532 aux_sym_9763 hT₂ h_step_34723 h_step_48370
  have hR : zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 1 ⊞₂ zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) Z 0 =
      aux_sym_9833.Cone.aux_decl_413 S (m + 1) (aux_sym_10075 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold zmodDef_34
    rw [h_step_15457, AuxNs1417.eq_of_zmod_lem_145 (S := S) hUT aux_sym_5944, h_step_51473,
      eq_of_matrix_zmod_lem_78 (S := S) h_step_27097 (AuxNs1417.aux_lem_6454 hfU) hT₂ h_step_34723 h_step_48370, h_step_299,
      eq_of_matrix_zmod_lem_79 (S := S) h_step_4636 hfy hT₁ h_step_16399 h_step_48370, ← aux_sym_9833.Cone.aux_eq_lem_7198 (S := S) h_step_4636 h_step_27097 h_step_48370, h_step_8698]
  rw [hL, hR]

end aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349.AuxNs3225
