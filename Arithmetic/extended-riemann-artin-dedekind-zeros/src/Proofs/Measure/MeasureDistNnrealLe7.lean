module

public import Proofs.Measure.MeasureDistNnrealLe9
public import Proofs.Measure.MeasureDistSqrtLe2
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs5859

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

variable (A : aux_sym_279) {h_step_1941 h_step_18115 h_step_54067 h_step_40567 h_step_20391 h_step_53446 h_step_49597 h_step_18779 : Type} [Fintype h_step_1941] [Fintype h_step_18115] [Fintype h_step_54067] [Fintype h_step_40567]

set_option maxHeartbeats 800000 in
theorem dist_le_lem_47 {r : aux_sym_1797 → h_step_1941} {B'' : aux_sym_1797 → h_step_18115} {X' : aux_sym_1797 → h_step_54067} {c : aux_sym_1797 → h_step_40567} {B' : aux_sym_1797 → h_step_20391}
    {X : aux_sym_1797 → h_step_53446} {V : aux_sym_1797 → h_step_49597} {W : aux_sym_1797 → h_step_18779}
    (hU : AuxNs2909 (fun o => (r o, B'' o, X' o, c o)))
    (h_step_13409 : auxDef_10189 B' (aux_sym_352 r (aux_sym_352 B'' c))) (h_step_16523 : auxDef_10189 (aux_sym_352 r (aux_sym_352 B'' c)) (aux_sym_352 B' c))
    (h_step_50810 : Indep B' (aux_sym_352 X' c)) (h_step_35875 : auxDef_10189 X (aux_sym_352 X' c)) (h_step_4081 : auxDef_10189 V (aux_sym_352 B'' X'))
    (h_step_16388 : Indep W c)
    {f x y z : A.M.F} (aux_sym_706 : f.aux_sym_181 = 0) (hx0 : x.aux_sym_181 = 0) (hy0 : y.aux_sym_181 = 0) (h_step_18726 : z.aux_sym_181 = 0)
    (hff : aux_sym_34 W f) (hxf : aux_sym_34 V x) (hyf : aux_sym_34 X y) (hzf : aux_sym_34 X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (h_step_3871 : H c ≤ T) (h_step_3031 : H B' ≤ T)
    (h1 : dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤ ε)
    (h2 : dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ≤ ε)
    (h3 : aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 B'') ≤ o)
    (hC : dist (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') (z ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') ≤ δ)
    (aux_sym_8976 : -ℓ ≤ aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))) :
    dist (y ⊞₂ aux_sym_9505 A.toAuxStruct53 c) (z ⊞₂ aux_sym_9505 A.toAuxStruct53 c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (aux_sym_352 r (aux_sym_352 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (aux_sym_352 B'' c))) + 2 * ℓ) := by
  classical
  let eA : h_step_1941 × h_step_18115 × h_step_54067 × h_step_40567 ≃ h_step_40567 × ((h_step_18115 × h_step_54067) × h_step_1941) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : h_step_1941 × h_step_18115 × h_step_54067 × h_step_40567 ≃ ((h_step_18115 × h_step_54067) × h_step_40567) × h_step_1941 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let aux_sym_2158 : h_step_1941 × h_step_18115 × h_step_54067 × h_step_40567 ≃ (h_step_18115 × h_step_54067) × (h_step_1941 × h_step_40567) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let aux_sym_1682 : h_step_1941 × h_step_18115 × h_step_54067 × h_step_40567 ≃ h_step_18115 × ((h_step_1941 × h_step_54067) × h_step_40567) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_43301 : AuxNs2909 (aux_sym_352 c (aux_sym_352 (aux_sym_352 B'' X') r)) := aux_lem_17925 hU eA
  have h_step_6070 : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_352 B'' X') c) r) := aux_lem_17925 hU eB
  have h_step_50695 : AuxNs2909 (aux_sym_352 (aux_sym_352 B'' X') (aux_sym_352 r c)) := aux_lem_17925 hU aux_sym_2158
  have h_step_53664 : AuxNs2909 (aux_sym_352 B'' (aux_sym_352 (aux_sym_352 r X') c)) := aux_lem_17925 hU aux_sym_1682
  have aux_sym_6704 : Indep c (aux_sym_352 (aux_sym_352 B'' X') r) := (aux_sym_3104.1 h_step_43301).2.2
  have aux_sym_10340 : Indep (aux_sym_352 (aux_sym_352 B'' X') c) r := (aux_sym_3104.1 h_step_6070).2.2
  have aux_sym_2306 : Indep (aux_sym_352 B'' X') (aux_sym_352 r c) := (aux_sym_3104.1 h_step_50695).2.2
  have aux_sym_8014 : Indep B'' (aux_sym_352 (aux_sym_352 r X') c) := (aux_sym_3104.1 h_step_53664).2.2
  have h_step_25813 : auxDef_10189 (aux_sym_352 B'' c) (aux_sym_352 (aux_sym_352 B'' X') c) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have aux_sym_8671 : Indep r (aux_sym_352 B'' c) := aux_sym_10340.symm.mono (aux_lem_22342 _) h_step_25813
  have aux_sym_7506 : Indep c (aux_sym_352 B'' X') := aux_sym_6704.mono (aux_lem_22342 _) (aux_sym_10186 _ _)
  have h_step_16371 : Indep B'' c := aux_sym_8014.mono (aux_lem_22342 _) (aux_sym_2975 _ _)
  have h_step_44333 : auxDef_10189 (aux_sym_352 r c) (aux_sym_352 (aux_sym_352 r X') c) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have h_step_2588 : Indep B'' (aux_sym_352 r c) := aux_sym_8014.mono (aux_lem_22342 _) h_step_44333
  have aux_sym_3060 : Indep (aux_sym_352 X' c) B' := h_step_50810.symm
  have aux_sym_2563 : Indep B' c := h_step_50810.mono (aux_lem_22342 _) (aux_sym_2975 _ _)
  have h_step_9211 : Indep r c := aux_sym_8671.mono (aux_lem_22342 _) (aux_sym_2975 _ _)
  have hLr : Loc r := aux_sym_10340.2.1
  have hLc : Loc c := aux_sym_6704.1
  have h_step_52285 : Loc B'' := aux_sym_8014.1
  have h_step_43416 : Loc B' := h_step_50810.1
  have h_step_30842 : Loc (aux_sym_352 X' c) := h_step_50810.2.1
  have h_step_42947 : Loc (aux_sym_352 (aux_sym_352 B'' X') c) := aux_sym_10340.1
  have h_step_27558 : Loc (aux_sym_352 B'' X') := aux_sym_2306.1
  have h_step_48945 : Loc (aux_sym_352 r c) := aux_sym_2306.2.1
  have h_step_45358 : Loc (aux_sym_352 B'' c) := AuxNs325.aux_sym_9630 h_step_52285 hLc Prod.mk
  have h_step_3799 : Loc (aux_sym_352 r (aux_sym_352 B'' c)) := AuxNs325.aux_sym_9630 hLr h_step_45358 Prod.mk
  have h_step_36858 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 r) := aux_lem_13361 hLr
  have h_step_26363 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 c) := aux_lem_13361 hLc
  have h_step_44053 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 B'') := aux_lem_13361 h_step_52285
  have h_step_20426 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 B') := aux_lem_13361 h_step_43416
  have h_step_2443 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) := aux_lem_13361 h_step_45358
  have h_step_28072 : AuxNs3846 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r c)) := aux_lem_13361 h_step_48945
  have h_step_15603 : aux_sym_34 r (aux_sym_9505 A.toAuxStruct53 r) := aux_sym_9660 hLr
  have h_step_36332 : aux_sym_34 c (aux_sym_9505 A.toAuxStruct53 c) := aux_sym_9660 hLc
  have h_step_32606 : aux_sym_34 B' (aux_sym_9505 A.toAuxStruct53 B') := aux_sym_9660 h_step_43416
  have aux_sym_4889 : aux_sym_34 (aux_sym_352 r c) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r c)) := aux_sym_9660 h_step_48945
  have h_step_38331 : aux_sym_34 (aux_sym_352 X' c) (aux_sym_9505 A.toAuxStruct53 c) := h_step_36332.mono (aux_sym_2975 _ _)
  have h_step_30907 : aux_sym_34 (aux_sym_352 B'' X') (aux_sym_9505 A.toAuxStruct53 B'') := (aux_sym_9660 h_step_52285).mono (aux_sym_10186 _ _)
  have h_step_21096 : aux_sym_34 (aux_sym_352 (aux_sym_352 B'' X') c) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) := (aux_sym_9660 h_step_45358).mono h_step_25813
  have h_step_46298 : auxDef_10189 V (aux_sym_352 (aux_sym_352 B'' X') c) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h; exact h_step_4081 ω ω' (by simp only [aux_sym_352, Prod.mk.injEq]; exact h.1)
  have h_step_31580 : aux_sym_34 (aux_sym_352 (aux_sym_352 B'' X') c) x := hxf.mono h_step_46298
  have h_step_2120 : aux_sym_34 (aux_sym_352 B'' X') x := hxf.mono h_step_4081
  have h_step_5416 : aux_sym_34 (aux_sym_352 B'' X') z := hzf.mono (aux_sym_2975 _ _)
  have h_step_2162 : aux_sym_34 (aux_sym_352 X' c) y := hyf.mono h_step_35875
  have h_step_48338 : aux_sym_34 (aux_sym_352 X' c) z := hzf.mono (aux_sym_10186 _ _)
  have aux_sym_1319 : AuxNs3846 f := aux_lem_17726 aux_sym_706
  have aux_sym_8270 : AuxNs3846 x := aux_lem_17726 hx0
  have ny : AuxNs3846 y := aux_lem_17726 hy0
  have nz : AuxNs3846 z := aux_lem_17726 h_step_18726
  have h_step_55554 : AuxNs3846 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) :=
    aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx0, h_step_2443.aux_sym_181, add_zero])
  have h_step_22774 : AuxNs3846 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hx0, h_step_44053.aux_sym_181, add_zero])
  have h_step_31861 : AuxNs3846 (z ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_18726, h_step_44053.aux_sym_181, add_zero])
  have h_step_52350 : AuxNs3846 (y ⊞₂ aux_sym_9505 A.toAuxStruct53 c) := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hy0, h_step_26363.aux_sym_181, add_zero])
  have aux_sym_7946 : AuxNs3846 (z ⊞₂ aux_sym_9505 A.toAuxStruct53 c) := aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_18726, h_step_26363.aux_sym_181, add_zero])
  have hG := aux_sym_9780 (W := A.toAuxStruct53) h_step_16371
  have hFs := aux_sym_9780 (W := A.toAuxStruct53) aux_sym_8671
  have h_step_25041 := aux_sym_9780 (W := A.toAuxStruct53) aux_sym_2563
  have h_step_19436 := aux_sym_9780 (W := A.toAuxStruct53) h_step_9211
  have h1s : auxDef_10189 (aux_sym_352 B' c) (aux_sym_352 r (aux_sym_352 B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.2.2
    simp only [aux_sym_352, Prod.mk.injEq]; exact ⟨h_step_13409 ω ω' h, hc⟩
  have hbc : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' c) = aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)) := aux_eq_lem_12077 h1s h_step_16523
  have h_step_53289 : auxDef_10189 (aux_sym_352 c B') (aux_sym_352 B' c) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_step_42202 : auxDef_10189 (aux_sym_352 B' c) (aux_sym_352 c B') := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_step_30259 : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 c B') = aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' c) := aux_eq_lem_12077 h_step_53289 h_step_42202
  have hs1 : auxDef_10189 (aux_sym_352 r (aux_sym_352 B'' c)) (aux_sym_352 B'' (aux_sym_352 r c)) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have aux_sym_4074 : auxDef_10189 (aux_sym_352 B'' (aux_sym_352 r c)) (aux_sym_352 r (aux_sym_352 B'' c)) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have h_step_6811 : aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)) =
      aux_sym_9505 A.toAuxStruct53 B'' ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r c) := by
    rw [aux_eq_lem_12077 hs1 aux_sym_4074]; exact (aux_sym_9780 (W := A.toAuxStruct53) h_step_2588).1
  have h_step_14260 : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, Loc Z → aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 Z) = √(H Z) := by
    intro Γ Z aux_sym_5944
    rw [← aux_eq_lem_12804 (W := A.toAuxStruct53) aux_sym_5944, Real.sqrt_sq (aux_sym_6881 _)]
  have h_step_37455 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) (aux_sym_9505 A.toAuxStruct53 r) = H r :=
    aux_eq_lem_981 h_step_3799 (aux_sym_10186 _ _)
  have h_step_3654 := aux_lem_27896 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) f (aux_sym_9505 A.toAuxStruct53 r)
  have h_step_28752 := (abs_le.1 (aux_le_lem_3977 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
    (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r))).2
  have h_step_26970 := (dist_eq_lem_155 (W := A.toAuxStruct53) aux_sym_10340 aux_sym_8270 h_step_2443 h_step_55554 h_step_31580 h_step_21096 h_step_15603 h_step_15603).2.1
  have h_step_31571 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 r) (aux_sym_9505 A.toAuxStruct53 r) = H r := aux_eq_lem_981 hLr (aux_lem_22342 _)
  have h_step_35293 : aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) = aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 B'') := by
    rw [hG.1, aux_sym_876, aux_sym_7494, aux_sym_4366.aux_eq_lem_10659 aux_sym_7506 h_step_26363 h_step_36332 h_step_30907 h_step_2120, aux_sym_876]
  have h_step_8402 : aux_sym_6129 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) =
      aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 B'') + H r := by
    rw [hFs.1, aux_sym_7494, aux_sym_876, h_step_26970, h_step_31571, h_step_35293]
  have h_step_37537 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) * dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r)
      (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ≤ √(H (aux_sym_352 r (aux_sym_352 B'' c))) * ε := by
    rw [h_step_14260 h_step_3799]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have aux_sym_9858 : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) ≤ o + ε * √(H (aux_sym_352 r (aux_sym_352 B'' c))) := by
    have c1 := aux_sym_876 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
    have c2 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) (aux_sym_9505 A.toAuxStruct53 r)
    linarith
  have h_step_20893 : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 c) = 0 := by
    have := aux_sym_4366.aux_eq_lem_10659 h_step_16388.symm h_step_26363 h_step_36332 (aux_sym_1256.AuxNs423.aux_sym_10174 W) hff
    rw [aux_sym_4274, aux_eq_zero_lem_1076] at this
    rw [aux_sym_876]; exact this
  have aux_sym_7719 : 0 ≤ o + ε * √(H (aux_sym_352 r (aux_sym_352 B'' c))) := by positivity
  have h_step_16059 : aux_sym_6129 f (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 c B')) ≤ o + ε * √(H (aux_sym_352 r (aux_sym_352 B'' c))) := by
    rw [h_step_30259, hbc]; exact aux_sym_9858
  have h_step_38584 : auxDef_10189 (aux_sym_352 (aux_sym_352 X' c) c) (aux_sym_352 X' c) := by
    intro ω ω' h; simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have aux_sym_4813 := AuxNs243.sqrt_le_of_dist_lem_2 A (U := c) (V := B') (Z := aux_sym_352 X' c) hLc h_step_43416 h_step_30842
    (aux_sym_2563.symm) (aux_sym_3060.mono h_step_38584 (aux_lem_22342 _)) aux_sym_706 hy0 h_step_2162 hΛ aux_sym_7719 h_step_3871 h_step_3031 h1 h_step_16059
    (by rw [h_step_20893]; linarith)
  have aux_sym_9842 := dist_le_lem_32 A aux_sym_2563 f
  have h_step_50872 : aux_sym_6129 (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 c) = aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 c) := by
    rw [aux_sym_7494]; exact aux_sym_4366.aux_eq_lem_10659 h_step_50810 h_step_20426 h_step_32606 h_step_2162 h_step_38331
  have h_step_4427 := (abs_le.1 (aux_le_lem_3977 (aux_sym_9505 A.toAuxStruct53 c)
    (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B'))).2
  have h_step_20358 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 c) * dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ≤
      √(H c) * ε := by
    rw [h_step_14260 hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h_step_6406 : dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (aux_sym_352 r (aux_sym_352 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 c) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
    have c2 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 c) (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
    rw [h_step_20893] at aux_sym_9842
    linarith
  have aux_sym_7310 := le_trans (le_abs_self _) (Real.abs_le_sqrt h_step_6406)
  have h_step_49981 := (dist_eq_lem_155 (W := A.toAuxStruct53) aux_sym_3060 ny h_step_26363 h_step_52350 h_step_2162 h_step_38331 h_step_32606 (aux_sym_1256.AuxNs423.aux_sym_10174 B')).2.2
  simp only [aux_sym_4274] at h_step_49981
  have aux_sym_8197 : dist ((y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c)
      ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c) ≤ ε := by
    have := dist_lem_19 (y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') (aux_sym_9505 A.toAuxStruct53 c) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 B')
      (aux_sym_9505 A.toAuxStruct53 c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have aux_sym_6830 := dist_le_lem_32 A aux_sym_8671 f
  have h_step_30994 : aux_sym_6129 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) =
      aux_sym_6129 x (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) := by
    rw [aux_sym_7494]; exact aux_sym_4366.aux_eq_lem_10659 aux_sym_10340.symm h_step_36858 h_step_15603 h_step_31580 h_step_21096
  have h_step_16428 := (abs_le.1 (aux_le_lem_3977 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
    (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r))).2
  have h_step_4598 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) * dist (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ≤
      √(H (aux_sym_352 B'' c)) * ε := by
    rw [h_step_14260 h_step_45358]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h_step_20918 : dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
      (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (aux_sym_352 B'' c))) + 2 * ℓ := by
    have c1 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r)
    have c2 := aux_sym_876 (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r)
    linarith
  have h_step_52562 := le_trans (le_abs_self _) (Real.abs_le_sqrt h_step_20918)
  have h_step_33036 : dist ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
      ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) ≤ ε := by
    have := dist_lem_19 (f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) (x ⊞₂ aux_sym_9505 A.toAuxStruct53 r)
      (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have h_step_46903 := dist_le_lem_32 A aux_sym_8671 x
  rw [h_step_30994, sub_self] at h_step_46903
  have h_step_43116 : dist ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
      (x ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h_step_46903 (sq_nonneg _))
  have h_step_4567 := (dist_eq_lem_155 (W := A.toAuxStruct53) aux_sym_2306 aux_sym_8270 h_step_44053 h_step_22774 h_step_2120 h_step_30907 (aux_sym_1256.AuxNs423.aux_sym_10174 _) aux_sym_4889).2.2
  have h_step_44497 := (dist_eq_lem_155 (W := A.toAuxStruct53) aux_sym_2306 nz h_step_44053 h_step_31861 h_step_5416 h_step_30907 (aux_sym_1256.AuxNs423.aux_sym_10174 _) aux_sym_4889).2.2
  simp only [aux_sym_4274, aux_sym_3680] at h_step_4567 h_step_44497
  have h_step_522 : dist (x ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) (z ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) ≤ δ := by
    rw [h_step_6811, h_step_4567, h_step_44497]
    have := dist_lem_19 (x ⊞₂ aux_sym_9505 A.toAuxStruct53 B'') (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r c)) (z ⊞₂ aux_sym_9505 A.toAuxStruct53 B'')
      (aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have h_step_31641 := (dist_eq_lem_155 (W := A.toAuxStruct53) aux_sym_3060 nz h_step_26363 aux_sym_7946 h_step_48338 h_step_38331 (aux_sym_1256.AuxNs423.aux_sym_10174 B') h_step_32606).2.2
  simp only [aux_sym_4274, aux_sym_3680] at h_step_31641
  have h_step_40277 : z ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)) = (z ⊞₂ aux_sym_9505 A.toAuxStruct53 c) ⊞₂ aux_sym_9505 A.toAuxStruct53 B' := by
    rw [← hbc, h_step_25041.1, aux_sym_7494 (aux_sym_9505 A.toAuxStruct53 B'), h_step_31641]
  have h_step_7795 := AuxNs243.dist_eq_of_nnreal_lem_9 A (X := aux_sym_352 X' c) (c := B') h_step_30842 h_step_43416 aux_sym_3060
    (by rw [aux_sym_6440.aux_eq_lem_2289, hy0, h_step_26363.aux_sym_181, add_zero]) (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_18726, h_step_26363.aux_sym_181, add_zero])
    (AuxNs1721.aux_sym_459 h_step_2162 h_step_38331) (AuxNs1721.aux_sym_459 h_step_48338 h_step_38331) 1
  simp only [one_smul] at h_step_7795
  rw [← h_step_7795, ← h_step_49981, ← h_step_40277]
  rw [hbc] at aux_sym_7310
  have t1 := dist_triangle ((y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c)
    ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c) (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
  have t2 := dist_triangle (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
    ((f ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
    ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
  have aux_sym_9222 := dist_triangle ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
    (x ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) (z ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
  have aux_sym_8421 := dist_triangle ((y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c)
    (f ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c))) ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c))
  have aux_sym_9739 := dist_triangle ((y ⊞₂ aux_sym_9505 A.toAuxStruct53 B') ⊞₂ aux_sym_9505 A.toAuxStruct53 c)
    ((x ⊞₂ aux_sym_9505 A.toAuxStruct53 r) ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 B'' c)) (z ⊞₂ aux_sym_9505 A.toAuxStruct53 (aux_sym_352 r (aux_sym_352 B'' c)))
  rw [dist_comm] at h_step_52562
  linarith

end aux_sym_10207.AuxNs204.AuxNs5859
