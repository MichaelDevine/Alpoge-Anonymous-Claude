module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasurableMeasureZmod24
public import Proofs.Measure.MeasureZmodDistLe50
public import Proofs.Measure.MeasureZmodDistEq7
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodDistLe55
public import Proofs.General.NnrealEqZero3
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureInnerProdTendstoLe2
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem zmod_dist_le_lem_15 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)}
    {h_step_47783 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g')} {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)}
    (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587) (h_step_8702 : aux_sym_7357.ZmodNnrealStruct h_step_47783) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 2 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X' ⊞₂
        (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X'))
      (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  classical
  have hT := H.aux_sym_4140
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨aux_sym_2947, h_step_8932, aux_sym_3652⟩ := MeasurableMeasureNs9.aux_le_lem_5896 hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  obtain ⟨Q, h_step_17208, h_step_3981, h_step_18382, h_step_6071⟩ :=
    MeasurableMeasureNs9.log_le_lem_690 h_step_49552 H.aux_sym_7415 (Nat.pos_of_ne_zero (NeZero.ne q)) H.aux_sym_1981
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  have h_step_27501 : w.AuxNs3805 sc Q ((1 - lam) • g') :=
    ((H.aux_sym_8401 _ (MeasurableMeasureNs9.of_nnreal_lem_244 H.aux_sym_3831.2.2.1 _) (MeasurableMeasureNs9.of_nnreal_lem_204 H.tiles.2.2.1 _)
      (MeasurableMeasureNs9.aux_le_lem_1989 H)).1 Q h_step_18382 h_step_6071).some
  have h_step_4942 : w.AuxNs3805 sc Q top := ((H.aux_sym_8401 top H.aux_sym_3831.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_step_18382 h_step_6071).some
  have hA := MeasurableMeasureNs9.le_of_measurable_nnreal_lem_4 hT h_step_4942 (MeasurableMeasureNs9.of_nnreal_lem_244 H.aux_sym_3831.2.2.1 (1 - lam)).1
    (MeasurableMeasureNs9.aux_le_lem_1989 H)
  have hB := MeasurableMeasureNs9.le_of_measurable_nnreal_lem_4 hT h_step_4942 (MeasurableMeasureNs9.of_nnreal_lem_244 H.aux_sym_3831.2.1 (1 - lam)).1
    (MeasurableMeasureNs9.aux_le_lem_9745 H)
  have h_step_45126 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V →
      AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (MeasurableMeasureNs9.zmod_lem_151 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).1 :=
    fun V hV => AuxNs2909.aux_decl_90 (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).2 :=
    fun V hV => AuxNs2909.snd (E := fun o => (V o).1) hV
  let aux_sym_10926 : AuxStruct302 w (ZMod q × ZMod q') :=
    h_step_16259.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_step_45126
  let aux_sym_7006 : AuxStruct302 w (ZMod q × ZMod q') := add aux_sym_10926 (h_step_2587.toAuxStruct302.aux_sym_254 Prod.snd hsnd)
  let h_step_6793 : AuxStruct302 w (ZMod q × ZMod q') := (h_step_41490.toAuxStruct302.aux_sym_254 Prod.fst hfst).smul 2
  let aux_sym_6838 : AuxStruct302 w (ZMod q × ZMod q') := aux_sym_10926.smul 2
  have hN1 : aux_sym_7087 aux_sym_7006 aux_sym_6838 (Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (MeasurableMeasureNs9.zmod_dist_le_lem_29 h_step_6654 h_step_23532 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : aux_sym_7087 aux_sym_7006 h_step_6793 (Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * aux_sym_7357.aux_decl_302 sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (MeasurableMeasureNs9.zmod_dist_le_lem_41 H h_step_6654 h_step_23532 h_step_1747 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd hN1 (aux_sym_352 Z X') h_step_24688
  have s2 := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd hN2 (aux_sym_352 Z X') h_step_24688
  have aux_sym_8653 : (aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X') =
      aux_sym_23 w.A.toAuxStruct53 2 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X' ⊞₂
        (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') := rfl
  have aux_sym_7699 : (aux_sym_314 2 Prod.fst Prod.snd h_step_6793).Y (aux_sym_352 Z X') = (2 : ℝ≥0) • h_step_41490.Y Z :=
    (eq_of_nnreal_lem_395 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) h_step_6793 (aux_sym_352 Z X')
      h_step_24688 hI (x := (2 : ℝ≥0) • h_step_41490.Y Z) (x' := 0) (AuxNs1721.of_nnreal_lem_478 (h_step_41490.fix Z aux_sym_5944) 2) (aux_lem_18798 _)
      (by rw [aux_sym_6440.aux_sym_1080, h_step_41490.mean Z aux_sym_5944, mul_zero]) aux_eq_zero_lem_312 (by rw [aux_sym_4249.aux_sym_10020.aux_sym_4274]; rfl)).trans rfl
  have aux_sym_5370 : (aux_sym_314 2 Prod.fst Prod.snd aux_sym_6838).Y (aux_sym_352 Z X') =
      (2 : ℝ≥0) • (aux_sym_314 1 Prod.fst Prod.snd aux_sym_10926).Y (aux_sym_352 Z X') := by
    have h := eq_of_nnreal_lem_332 (w := w) 1 2 (by norm_num) Prod.fst Prod.snd aux_sym_10926 (aux_sym_352 Z X') h_step_24688
    rwa [mul_one] at h
  have eA : (aux_sym_314 1 Prod.fst Prod.snd aux_sym_10926).Y (aux_sym_352 Z X') =
      aux_sym_23 w.A.toAuxStruct53 1 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') := rfl
  have h3 := MeasurableMeasureNs9.zmod_dist_le_of_log_lem_15 H h_step_3981 h_step_6071 h_step_27501 h_step_6654 h_step_8702 h_step_24688
  rw [← eA] at h3
  rw [← aux_sym_8653]
  have aux_sym_8270 := abs_le.mp (h_step_8702.aux_sym_9005 X' hX')
  have ny := abs_le.mp (h_step_1747.aux_sym_9005 Z aux_sym_5944)
  have hx2 := sq_nonneg (aux_sym_2804 (h_step_47783.Y X'))
  have hy2 := sq_nonneg (aux_sym_2804 (h_step_41490.Y Z))
  have h_step_27924 : 0 ≤ 1 / sc.T := by positivity
  have h_step_41521 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have aux_sym_1492 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have aux_sym_3922 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have aux_sym_1366 : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have h_step_16855 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [aux_sym_8270.2, ny.2]
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14798 : 0 ≤ integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * aux_sym_7357.aux_decl_302 sc 2 := by linarith
  have d1 : dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_47783.Y X') ≤
      Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
        integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_6838).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_47783.Y X') ≤
        2 * (aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [aux_sym_5370, aux_sym_10020.aux_sym_9889]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X'))
      ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_6838).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_47783.Y X'), s1]
  have d2 : dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_41490.Y Z) ≤
      Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
        integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * aux_sym_7357.aux_decl_302 sc 2) := by
    rw [← aux_sym_7699]
    exact s2
  have hxy : aux_sym_6129 (h_step_47783.Y X') (h_step_41490.Y Z) = 0 := by
    rw [aux_sym_876]
    exact MeasurableMeasureNs9.eq_zero_of_zmod_nnreal_lem_9 h_step_41490 h_step_47783 aux_sym_5944 hX' hI
  have d3 : 4 * (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • h_step_47783.Y X') ((2 : ℝ≥0) • h_step_41490.Y Z) ^ 2 := by
    rw [aux_sym_10020.aux_sym_9889, mul_pow, dist_lem, hxy]
    push_cast
    linarith [aux_sym_8270.1, ny.1]
  have hmid : h_step_47783.Y X' ⊞₂ h_step_41490.Y Z = AuxNs355.mid ((2 : ℝ≥0) • h_step_47783.Y X') ((2 : ℝ≥0) • h_step_41490.Y Z) := by
    rw [nnreal_eq_lem_27, ← aux_sym_7451, smul_smul]
    norm_num
  have aux_sym_7077 := AuxNs355.dist_le_lem_113 ((2 : ℝ≥0) • h_step_47783.Y X') ((2 : ℝ≥0) • h_step_41490.Y Z)
    ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X'))
  rw [← hmid] at aux_sym_7077
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have h_step_12771 := Real.sq_sqrt hS0
  have h_step_27169 := Real.sq_sqrt h_step_14798
  have aux_sym_4352 : Real.sqrt (integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have h_step_19344 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have aux_sym_6653 : 0 ≤ dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_47783.Y X') := dist_nonneg
  have h_step_19546 : 0 ≤ dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X')) ((2 : ℝ≥0) • h_step_41490.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self aux_sym_6653 d1
  have D2 := mul_self_le_mul_self h_step_19546 d2
  have aux_sym_6035 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (aux_sym_314 1 Prod.fst Prod.snd aux_sym_10926).Y (aux_sym_352 Z X')) (y := h_step_47783.Y X')]
  have hδ2 : aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * aux_sym_7357.aux_decl_302 sc 2 := by linarith
  have aux_sym_5336 := mul_le_mul hδ2 aux_sym_4352 hr0 (by positivity)
  have aux_sym_5555 := mul_le_mul hδ2 hδ2 aux_sym_6035 (by positivity)
  have aux_sym_3657 : aux_sym_7357.aux_decl_302 sc 2 * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (h_step_8932.trans hs1) he0
  have aux_sym_9236 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((aux_sym_314 2 Prod.fst Prod.snd aux_sym_7006).Y (aux_sym_352 Z X')) (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z) ^ 2 ≤
      aux_sym_7357.aux_decl_302 sc 3 ^ 2 := by
    linarith
  have h_step_38790 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self h_step_38790 hc
  nlinarith [hD]

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
