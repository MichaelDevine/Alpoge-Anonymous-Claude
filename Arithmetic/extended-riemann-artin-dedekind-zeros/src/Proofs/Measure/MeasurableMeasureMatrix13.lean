module
public import Proofs.WittVector.MeasureWittMatrix8
import Proofs.Measure.MeasurableMeasureMatrix9
import Proofs.Measure.MeasureMatrixPrime8
import Proofs.Measure.MeasurableMeasureMatrix15
import Proofs.Measure.MeasurableMeasureMatrix3
import Proofs.Measure.MeasurableMeasureZmod32
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace MeasurableMeasureNs55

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

theorem eq_of_nnreal_lem_288 (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    aux_sym_9833.Cone.aux_decl_156 p n (k • a) b = (k : ℝ) * aux_sym_9833.Cone.aux_decl_156 p n a b := by
  unfold aux_sym_9833.Cone.aux_decl_156
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_sym_9833.aux_sym_23, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem eq_of_nnreal_lem_354 (n : ℕ) (γ : ℝ → ℝ≥0) (a : aux_decl_584 r) :
    primeSumDef p n (aux_sym_10817 r n γ) a = primeSumDef p n (auxDef_280 r n γ) a + primeDef_70 p n (auxDef_280 r n γ) a := by
  unfold primeDef_70 primeSumDef
  rw [← Equiv.sum_comp Fin.revPerm (fun i => aux_sym_9833.Cone.aux_decl_156 p n (auxDef_280 r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, auxDef_280, aux_sym_10817, eq_of_nnreal_lem_288]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end MeasurableMeasureNs55

theorem le_of_nnreal_lem_187 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    (hfc : AuxNs3837 p (aux_sym_10075 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y)
    (hfy : AuxNs3837 p (aux_sym_10075 y U)) (hgy : nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U)) :
    ∃ w : W.M.F, zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) = (auxDef_3521 hφ (X := X) r).aux_sym_9054 ⊞₂ w ∧
      (auxDef_3521 hφ (X := X) r).AuxNs5301 w ∧
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) + aux_sym_6129 (auxDef_3521 hφ (X := X) r).up (nnrealDef_52 (U := U) (m := m) S ι c) ≤
        aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c) := by
  classical
  set Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω with h_step_28647
  obtain ⟨hsplit, h_step_1592⟩ := AuxNs3225.of_nnreal_lem_90 S ι hφ hU hUI ok hX hy hfy
  have hfr := AuxNs3225.of_nnreal_lem_331 S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit h_step_1592
  refine ⟨_, hsplit, h_step_1592, ?_⟩
  have aux_sym_5944 : AuxNs2909 Z := MeasurableMeasureNs55.aux_lem_19081 ι
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have ha : auxDef_3059 (m + 1) (aux_sym_10075 c U) := AuxNs6437.of_measurable_nnreal_lem_25 hc h_step_14736 hUI
  have h_step_4636 : auxDef_3059 (m + 1) (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy h_step_14736 hUI
  have hUT : auxDef_3059 (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) :=
    MeasurableMeasureNs55.of_measurable_lem_36 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_step_14736 hUI
  have h_step_43910 : auxDef_3059 (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) :=
    MeasurableMeasureNs55.of_measurable_lem_36 (fun _ : Fin (r + 1) => r) (m + 1) h_step_14736 hUI
  have hfU : AuxNs3837 p (auxDef_280 r (m + 1) (aux_sym_9676 U)) := by
    intro i j μ _
    simp only [auxDef_280, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_step_39365 := AuxNs4649.aux_lem_6729 S ι hφ (r := r) hU hUI ok hX
  have hk := of_nnreal_lem_242 S ι hφ hU hUI ok hX hc
  have h_step_25087 := (h_step_39365.aux_sym_6701 (nnrealDef_52 (U := U) (m := m) S ι c)).1 hk.1
  have aux_sym_7635 := aux_lem_27896 (nnrealDef_52 (U := U) (m := m) S ι c)
    (zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 1 ⊞₂ zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) Z 0)
    (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up)
  have aux_sym_4725 := aux_lem_27896 (nnrealDef_52 (U := U) (m := m) S ι c) (zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 1)
    (zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) Z 0)
  have h_step_46113 : aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U) Z 1) (nnrealDef_52 (U := U) (m := m) S ι c) =
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
    have h := aux_eq_lem_2989 S h_step_4636 ha aux_sym_5944 (some 1)
    simpa [zmodDef_159, nnrealDef_52] using h
  have h_step_36029 : aux_sym_6129 (zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) Z 0) (nnrealDef_52 (U := U) (m := m) S ι c) =
      primeDef_70 p (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) := by
    have h := aux_eq_lem_16596 S hUT ha hfU hfc aux_sym_5944 (u := some 1) (v := some 0)
      (by simp [AuxNs269.aux_sym_205])
    simpa [zmodDef_159, nnrealDef_52] using h
  have aux_sym_9141 : aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) Z 0) (nnrealDef_52 (U := U) (m := m) S ι c) =
      primeSumDef p (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) := by
    have h0 := aux_eq_lem_16253 S h_step_43910 (fun _ => rfl) aux_sym_5944 (some 0)
    have h1 := aux_eq_lem_16253 S h_step_43910 (fun _ => rfl) aux_sym_5944 (some 1)
    have h := aux_eq_lem_2989 S h_step_43910 ha aux_sym_5944 (some 1)
    simp only [zmodDef_159] at h0 h1 h
    rw [h0, ← h1]
    simpa [nnrealDef_52] using h
  have hgr := MeasurableMeasureNs55.eq_of_nnreal_lem_354 (p := p) (m + 1) (aux_sym_9676 U) (aux_sym_10075 c U)
  have aux_sym_10764 := aux_lem_32075 S ι hφ hU hUI ok hX hc hfc
  rw [aux_sym_876] at h_step_46113 h_step_36029 aux_sym_9141
  rw [aux_sym_10764, aux_sym_876]
  linarith

end aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349
