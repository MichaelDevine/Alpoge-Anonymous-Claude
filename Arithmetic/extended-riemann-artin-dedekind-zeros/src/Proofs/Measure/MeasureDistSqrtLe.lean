module

public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

variable (A : aux_sym_279) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem dist_sqrt_le_lem {B' : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Θ} {D : aux_sym_1797 → G}
    (hU : AuxNs2909 fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.aux_sym_181 = 0)
    (aux_sym_8343 : aux_sym_34 (aux_sym_352 B' Z) a) (ha₂ : a₂.aux_sym_181 = 0)
    (h_step_13395 : aux_sym_34 (aux_sym_352 (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤ e)
    (hip : aux_sym_6129 a (aux_sym_9505 A.toAuxStruct53 B') ≤ o) :
    dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
        (aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (fun ω => D ω + ι (B' ω))) ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B'))
        (aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set aux_sym_7296 : aux_sym_1797 → G := fun ω => D ω + ι (B' ω) with aux_sym_4104
  have aux_sym_8118 : AuxNs2909 (aux_sym_352 (aux_sym_352 B' Z) D) := aux_lem_17925 hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have aux_sym_3777 : AuxNs2909 (aux_sym_352 B' (aux_sym_352 aux_sym_7296 Z)) := aux_lem_17925 hU e2
  have hI1 : Indep (aux_sym_352 B' Z) D := (aux_sym_3104.1 aux_sym_8118).2.2
  have hI2 : Indep B' (aux_sym_352 aux_sym_7296 Z) := (aux_sym_3104.1 aux_sym_3777).2.2
  have h_step_51995 : Indep B' Z := hI2.mono (aux_lem_22342 _) (aux_sym_2975 _ _)
  have h_step_10937 : Indep B' aux_sym_7296 := hI2.mono (aux_lem_22342 _) (aux_sym_10186 _ _)
  have h_step_15769 : Indep B' D := hI1.mono (aux_sym_10186 _ _) (aux_lem_22342 _)
  have h_step_27821 : Loc B' := h_step_51995.1
  have h_step_6363 : Loc D := h_step_15769.2.1
  have h_step_17821 : Loc aux_sym_7296 := h_step_10937.2.1
  have h_step_1617 : AuxNs2909 (aux_sym_352 B' D) :=
    aux_sym_3104.2 ⟨aux_sym_9113 (aux_sym_3104.1 aux_sym_8118).1, (aux_sym_3104.1 aux_sym_8118).2.1, h_step_15769⟩
  have h_step_22880 : Loc (aux_sym_352 B' D) := h_step_1617.1
  have hf1 : auxDef_10189 (aux_sym_352 B' D) (aux_sym_352 aux_sym_7296 B') := by
    intro ω ω' h
    simp only [aux_sym_4104, aux_sym_352, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : auxDef_10189 (aux_sym_352 aux_sym_7296 B') (aux_sym_352 B' D) := by
    intro ω ω' h
    simp only [aux_sym_4104, aux_sym_352, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have aux_sym_6050 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 B') := aux_lem_13361 h_step_27821
  have aux_sym_4206 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 D) := aux_lem_13361 h_step_6363
  have aux_sym_6544 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := aux_lem_13361 h_step_17821
  have aux_sym_10569 : aux_sym_34 B' (aux_sym_9505 A.toAuxStruct53 B') := aux_sym_9660 h_step_27821
  have aux_sym_9992 : aux_sym_34 D (aux_sym_9505 A.toAuxStruct53 D) := aux_sym_9660 h_step_6363
  have f2 : aux_sym_34 aux_sym_7296 (aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := aux_sym_9660 h_step_17821
  have h_step_44423 : aux_sym_34 (aux_sym_352 B' Z) (aux_sym_9505 A.toAuxStruct53 B') := aux_sym_10569.mono (aux_sym_10186 _ _)
  have h_step_12895 : aux_sym_34 (aux_sym_352 aux_sym_7296 Z) (aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := f2.mono (aux_sym_10186 _ _)
  have aux_sym_2268 : AuxNs3846 a := aux_lem_17726 ha
  have h_step_43272 : AuxNs3846 a₂ := aux_lem_17726 ha₂
  have aux_sym_8270 : AuxNs3846 (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, ha, aux_sym_6050.aux_sym_181, add_zero])
  have h_step_21883 : AuxNs3846 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, ha₂, aux_sym_6544.aux_sym_181, add_zero])
  have fx : aux_sym_34 (aux_sym_352 B' Z) (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') := AuxNs1721.aux_sym_459 aux_sym_8343 h_step_44423
  have h_step_2998 : aux_sym_34 (aux_sym_352 aux_sym_7296 Z) (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := AuxNs1721.aux_sym_459 h_step_13395 h_step_12895
  have hu1 : (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B' =
      (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 D := by
    have := (dist_eq_lem_155 hI1 aux_sym_2268 aux_sym_6050 aux_sym_8270 aux_sym_8343 h_step_44423 aux_sym_9992 (AuxNs423.aux_sym_10174 D)).2.2
    simpa only [aux_sym_4274] using this
  obtain ⟨h_step_34296, h_step_55999⟩ := aux_sym_9780 (W := A.toAuxStruct53) h_step_15769
  have h_step_53548 : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D) = aux_sym_9505 A.toAuxStruct53 aux_sym_7296 ⊞₂ aux_sym_9505 A.toAuxStruct53 B' := by
    rw [aux_eq_lem_12077 hf1 hf2]; exact (aux_sym_9780 h_step_10937.symm).1
  have aux_sym_3543 : a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D) =
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296) ⊞₂ aux_sym_9505 A.toAuxStruct53 B' := by
    have := (dist_eq_lem_155 hI2.symm h_step_43272 aux_sym_6544 h_step_21883 h_step_13395 h_step_12895 (AuxNs423.aux_sym_10174 B') aux_sym_10569).2.2
    rw [h_step_53548]; simpa only [aux_sym_4274, aux_sym_3680] using this
  have h_step_44927 : aux_sym_6129 (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B') = aux_sym_6129 a (aux_sym_9505 A.toAuxStruct53 B') := by
    rw [aux_sym_7494]; exact aux_sym_4366.aux_eq_lem_10659 hI1.symm aux_sym_4206 aux_sym_9992 aux_sym_8343 h_step_44423
  have h_step_43524 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 B') a₂ = 0 := by
    have := aux_sym_4366.aux_eq_lem_10659 hI2 aux_sym_6050 aux_sym_10569 (AuxNs423.aux_sym_10174 (aux_sym_352 aux_sym_7296 Z)) h_step_13395
    simpa only [aux_sym_4274, aux_eq_zero_lem_1076] using this
  have h_step_41880 : 0 ≤ aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 B') := dist_nonneg
  have hnB : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 B') = Real.sqrt (H B') := by
    rw [← aux_eq_lem_12804 (W := A.toAuxStruct53) h_step_27821, Real.sqrt_sq h_step_41880]
  have hnp : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) ^ 2 = H B' + H D := by
    rw [h_step_34296, aux_eq_lem_15214, aux_eq_lem_12804 h_step_27821, aux_eq_lem_12804 h_step_6363, h_step_55999]; ring
  have h_step_34682 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) = H D := by
    rw [aux_sym_876]; exact aux_eq_lem_981 h_step_22880 (aux_sym_2975 _ _)
  have h_step_29707 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) = H B' := by
    rw [aux_sym_876]; exact aux_eq_lem_981 h_step_22880 (aux_sym_10186 _ _)
  have hd' : dist (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 B') (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ≤
      aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 B') (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (aux_le_lem_3977 (aux_sym_9505 A.toAuxStruct53 B') (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' h_step_41880
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := dist_lem ((a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have e2 := aux_eq_lem_15214 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B')
    have aux_sym_7858 := aux_eq_lem_15214 a₂ (aux_sym_9505 A.toAuxStruct53 D)
    have aux_sym_755 := aux_eq_lem_15214 a₂ (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have aux_sym_8197 := aux_eq_lem_12804 (W := A.toAuxStruct53) h_step_6363
    have h_step_33036 := aux_eq_lem_12804 (W := A.toAuxStruct53) h_step_27821
    have aux_sym_7635 := aux_lem_27896 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B')
    have aux_sym_4725 := aux_lem_27896 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) a₂ (aux_sym_9505 A.toAuxStruct53 D)
    have aux_sym_5959 := aux_lem_27896 (aux_sym_9505 A.toAuxStruct53 D) a₂ (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have aux_sym_6145 := aux_lem_27896 (aux_sym_9505 A.toAuxStruct53 B') a₂ (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have aux_sym_8537 := aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_5545 a₂ (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have c1 := aux_sym_876 ((a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    have c2 := aux_sym_876 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) a₂
    have aux_sym_10146 := aux_sym_876 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) (aux_sym_9505 A.toAuxStruct53 D)
    have aux_sym_10046 := aux_sym_876 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) (aux_sym_9505 A.toAuxStruct53 B')
    have aux_sym_4544 := aux_sym_876 (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B')
    have aux_sym_6327 := aux_sym_876 (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B')
    have aux_sym_6317 := aux_sym_876 a₂ (aux_sym_9505 A.toAuxStruct53 D)
    nlinarith
  have aux_sym_5488 : dist ((a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have aux_sym_1538 : dist ((a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      ((a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D) ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤ e := by
    have := dist_lem_19 (a ⊞₂ aux_sym_9505 A.toAuxStruct53 D) (aux_sym_9505 A.toAuxStruct53 B') (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (aux_sym_9505 A.toAuxStruct53 B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add aux_sym_1538 aux_sym_5488)
  have hP1 : aux_decl_921 (aux_sym_352 B' Z) ((a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 D) =
      a ⊞₂ aux_sym_9505 A.toAuxStruct53 B' := by
    rw [aux_sym_7494, aux_eq_lem_2134 hI1.symm (aux_lem_22342 _) aux_sym_4206 aux_sym_9992 fx, AuxNs1721.aux_eq_lem_14152 fx]
  have hP2 : aux_decl_921 (aux_sym_352 B' Z) (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D)) =
      aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := by
    rw [aux_sym_3543, aux_sym_7494, aux_eq_lem_11515 hI2 (aux_sym_2975 _ _) aux_sym_6050 aux_sym_10569 h_step_2998]
  have g1 : dist (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := AuxNs1721.dist_le_lem_83 (aux_sym_352 B' Z) ((a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 D)
      (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have h_step_8169 : aux_decl_921 Z (aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296)) =
      aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296) := by
    rw [aux_eq_lem_2134 h_step_51995 (aux_lem_22342 Z) aux_sym_6050 aux_sym_10569 (AuxNs1721.aux_lem_12094 Z _),
      AuxNs1721.aux_eq_lem_14152 (AuxNs1721.aux_lem_12094 Z _)]
  have g2 : dist (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')) (aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := AuxNs1721.dist_le_lem_83 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296))
    rw [h_step_8169] at this
    exact this.trans g1
  rw [aux_sym_7494 (aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296)) (aux_sym_9505 A.toAuxStruct53 B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296))
      (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [aux_sym_7494 (aux_sym_9505 A.toAuxStruct53 B')]
    have := dist_lem_19 (aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296)) (aux_sym_9505 A.toAuxStruct53 B')
      (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')) (aux_sym_9505 A.toAuxStruct53 B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have aux_sym_10106 := dist_triangle (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
    (aux_sym_9505 A.toAuxStruct53 B' ⊞₂ aux_decl_921 Z (a₂ ⊞₂ aux_sym_9505 A.toAuxStruct53 aux_sym_7296))
    (aux_decl_921 Z (a ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
  linarith

end aux_sym_10207.AuxNs204
