module
public import Proofs.Measure.MeasureLogNnrealDefs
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

namespace MeasurableMeasureNs9

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem of_nnreal_lem_204 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) :
    aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem log_le_lem_716 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem log_le_lem_690 {T : ℝ} (hT : 100 ≤ T)
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_38262 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hL := log_le_lem_716 hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_step_54627 : 0 ≤ lo := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_4735 : 1 ≤ Real.exp lo := Real.one_le_exp h_step_54627
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le aux_sym_4735 h_step_53901
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_514 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_step_17208 : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast h_step_17208, ?_, ?_, ?_⟩
  · have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
    have h_step_12378 : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log aux_sym_2439).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr h_step_38262
    exact (mul_le_mul_of_nonneg_right h_step_12378 (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le h_step_53901)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have h_step_1831 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_step_22664 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have h_step_46586 : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log h_step_17208 h_step_22664
    linarith

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem le_of_measurable_nnreal_lem_4 (hT : aux_sym_7357.auxDef_12108 sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    integralNnrealFinsetDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.aux_le_lem_5434⟩
  exact (log_le_of_measurable_nnreal_lem_2 ha h1 h_step_40752 hs).trans hT.2.1

theorem eq_of_zmod_lem_199 {r : ℕ} (Z : aux_sym_1797 → ZMod r) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => -1 - Z o) = aux_sym_9505 w.A.toAuxStruct53 Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold aux_sym_9505
  rw [hk]

theorem aux_le_lem_5896 (hT : aux_sym_7357.auxDef_12108 sc) :
    200 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 2 ∧ aux_sym_7357.aux_decl_302 sc 2 ≤ 1 ∧
      20 * aux_sym_7357.aux_decl_302 sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 3 ^ 2 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have h_step_42554 : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : aux_sym_7357.aux_decl_302 sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold aux_sym_7357.aux_decl_302
    rw [Real.rpow_def_of_pos aux_sym_4786]
    norm_num
  have aux_sym_7858 : aux_sym_7357.aux_decl_302 sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold aux_sym_7357.aux_decl_302
    rw [Real.rpow_def_of_pos aux_sym_4786]
    norm_num
  have aux_sym_4847 : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos aux_sym_4786 _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log aux_sym_4786]
    ring
  rw [e2, aux_sym_7858, aux_sym_4847, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end MeasurableMeasureNs9

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace MeasurableMeasureNs9

theorem aux_le_lem_1989 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem aux_le_lem_9745 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (aux_le_lem_1989 H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) (by positivity)

theorem zmod_lem_151 {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    AuxNs2909 (fun o => Z o - ((X' o).val : ZMod q)) ∧ AuxNs2909 X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : AuxNs2909 fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    aux_lem_24513 (AuxNs207.aux_lem_18682 e) (fun o => (Z o, X' o)) h_step_24688
  exact ⟨AuxNs2909.aux_decl_90 (E' := X') hU, AuxNs2909.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, AuxNs2909.aux_lem_150 hU⟩

theorem eq_zero_of_zmod_nnreal_lem_9 {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : ZmodDistLogStruct2 w sc r a) (ζ' : ZmodDistLogStruct2 w sc r' b) {U : aux_sym_1797 → ZMod r} {V : aux_sym_1797 → ZMod r'}
    (hU : AuxNs2909 U) (hV : AuxNs2909 V) (hI : Indep U V) : aux_sym_6129 (ζ.Y U) (ζ'.Y V) = 0 :=
  aux_sym_10207.aux_sym_7357.AuxNs3855.aux_eq_zero_lem_2159 hI (aux_lem_17726 (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem zmod_dist_le_lem_29 {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)}
    (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X')
        ((2 : ℝ≥0) • h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') + integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := zmod_lem_151 h_step_24688
  have h0 := eq_zero_of_zmod_nnreal_lem_9 h_step_16259 h_step_2587 hY hX' hI
  have aux_sym_1793 := (abs_le.mp (h_step_6654.aux_sym_9005 _ hY)).2
  have aux_sym_10014 := (abs_le.mp (h_step_23532.aux_sym_9005 _ hX')).2
  have key : dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X')
      ((2 : ℝ≥0) • h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      aux_sym_2804 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + aux_sym_2804 (h_step_2587.Y X') ^ 2 := by
    rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 _ (h_step_16259.Y _), AuxNs3948.aux_eq_lem_5545, h0]
    push_cast
    ring
  have aux_sym_1492 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem zmod_dist_le_lem_41 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)}
    {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)} (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') ((2 : ℝ≥0) • h_step_41490.Y Z) ^ 2 ≤
      integralNnrealFinsetDef sc.n ((1 - lam) • g') ((1 - lam) • g') + integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * aux_sym_7357.aux_decl_302 sc 2 := by
  obtain ⟨hY, hX', hI⟩ := zmod_lem_151 h_step_24688
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E' := X') h_step_24688
  have h0 := eq_zero_of_zmod_nnreal_lem_9 h_step_16259 h_step_2587 hY hX' hI
  have aux_sym_1793 := (abs_le.mp (h_step_6654.aux_sym_9005 _ hY)).2
  have aux_sym_10014 := (abs_le.mp (h_step_23532.aux_sym_9005 _ hX')).2
  have ny := (abs_le.mp (h_step_1747.aux_sym_9005 _ aux_sym_5944)).2
  have hK := zmod_le_of_nnreal_lem_3 H h_step_6654 h_step_23532 (of_nnreal_lem_244 H.aux_sym_3831.2.1 _) (of_nnreal_lem_204 H.tiles.2.1 _)
    (aux_le_lem_9745 H) h_step_1747 h_step_24688
  have key : dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') ((2 : ℝ≥0) • h_step_41490.Y Z) ^ 2 =
      aux_sym_2804 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + aux_sym_2804 (h_step_2587.Y X') ^ 2 + 4 * aux_sym_2804 (h_step_41490.Y Z) ^ 2 -
        4 * aux_sym_6129 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') (h_step_41490.Y Z) := by
    rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, h0]
    push_cast
    ring
  have aux_sym_3922 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem zmod_dist_le_of_log_lem_15 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.AuxNs3805 sc Q ((1 - lam) • g'))
    {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_47783 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g')}
    (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_8702 : aux_sym_7357.ZmodNnrealStruct h_step_47783)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 1 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X')) (h_step_47783.Y X') ≤
      aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)).trans H.qq
  set P : aux_sym_1797 → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_step_24688.1
  obtain ⟨hY, hX', -⟩ := zmod_lem_151 h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  have h_step_45126 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V →
      AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (zmod_lem_151 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : AuxStruct302 w (ZMod q × ZMod q') := h_step_16259.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_step_45126
  let y' : AuxStruct302 w (ZMod q × ZMod q') := AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 h_step_47783.toAuxStruct302
  have hu : AuxNs3134 ((nnreal_aux 1 Prod.snd (nnreal_aux 1 Prod.fst y)).Y P) :=
    aux_sym_34.aux_lem_32935 ((nnreal_aux 1 Prod.snd (nnreal_aux 1 Prod.fst y)).fix P h_step_24688) hloc
  have hu' : AuxNs3134 ((nnreal_aux 1 Prod.snd (nnreal_aux 1 Prod.fst y')).Y P) :=
    aux_sym_34.aux_lem_32935 ((nnreal_aux 1 Prod.snd (nnreal_aux 1 Prod.fst y')).fix P h_step_24688) hloc
  have hsplit := eq_of_nnreal_lem_395 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_step_24688 hI (x := 0) (x' := h_step_47783.Y X')
    (aux_lem_18798 _) (h_step_47783.fix X' hX') aux_eq_zero_lem_312 (h_step_47783.mean X' hX') (by rw [aux_sym_4249.aux_sym_10020.aux_sym_3680]; rfl)
  have hR : aux_sym_23 w.A.toAuxStruct53 1 (h_step_47783.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') = h_step_47783.Y X' := hsplit
  rw [← hR]
  have hneg := dist_le_of_zmod_log_lem_16 H.aux_sym_4140 hQ h_step_49029 J h_step_6654 hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have h_step_1054 : AuxNs2909 fun o => (-1 - Z o, X' o) := aux_lem_24513 (AuxNs207.aux_lem_18682 e0) P h_step_24688
  have hc := aux_sym_7357.zmod_dist_le_of_log_lem_12 hq4 hQ h_step_49029 H.aux_sym_4140 J h_step_6654 h_step_8702 h_step_1054
  rw [eq_of_zmod_lem_199] at hc
  have h_step_55675 : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [h_step_55675] at hc
  calc _ ≤ dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂
          (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X')
        (h_step_47783.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') :=
        dist_le_of_nnreal_lem_42 hu hu' 1
    _ ≤ dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z)
        (h_step_47783.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z) := AuxNs5947.dist_le_lem_191 _ _ _
    _ ≤ dist (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z)
          (h_step_16259.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z) +
        dist (h_step_16259.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z)
          (h_step_47783.Y X' ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + aux_sym_7357.aux_decl_302 sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (AuxNs5947.dist_le_lem_191 _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = aux_sym_7357.aux_decl_302 sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end MeasurableMeasureNs9

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
