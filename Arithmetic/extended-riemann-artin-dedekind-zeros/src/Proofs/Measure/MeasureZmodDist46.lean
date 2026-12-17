module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureDistLog5
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace AuxNs5629

theorem of_nnreal_lem_191 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, h_step_42685, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (h_step_42685 j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem of_nnreal_lem_195 {aux_sym_8744 : aux_sym_6503} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (hb : aux_sym_8744.AuxNs4445 b) :
    aux_sym_8744.AuxNs4445 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem of_nnreal_lem_204 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) :
    aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem aux_sym_6074 {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem aux_sym_6851 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (h_step_42554.trans H.aux_sym_4140.1)
  have aux_sym_4786 : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have aux_sym_2439 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_step_14570 : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul aux_sym_2439 (pow_pos aux_sym_4786 10).ne', Real.log_pow]; push_cast; linarith [H.aux_sym_1981]
      · rw [hM, h, Real.log_exp]; linarith
    have h_step_11388 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.aux_sym_7415]

end AuxNs5629

open AuxNs5629

theorem zmod_dist_le_lem_21 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {ζ₁ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodDistLogStruct2 w sc q' g} {h_step_50171 : ZmodDistLogStruct2 w sc q p}
    {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)}
    (hζ₁ : aux_sym_7357.ZmodNnrealStruct ζ₁) (hζ₂ : aux_sym_7357.ZmodNnrealStruct ζ₂) (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171) (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X')
      ((h_step_50171.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') ⊞₂ (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X')) ≤
      3 * aux_sym_7357.aux_decl_302 sc 2 := by
  classical
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_1069.aux_sym_9113 h_step_24688
  have hX' : AuxNs2909 X' := aux_sym_1069.aux_sym_10511 h_step_24688
  have h_step_26322 : Indep Z X' := ((aux_sym_3104).1 h_step_24688).2.2
  obtain ⟨h_step_711, hYX⟩ := Indep.aux_sym_4519 aux_sym_5944 h_step_26322 (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change AuxNs2909 (fun o => Z o - ((X' o).val : ZMod q)) at h_step_711
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : aux_sym_1797 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toAuxStruct53 with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, h_step_17208, h_step_3981, h_step_18382, h_step_6071⟩ := aux_sym_6851 H
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (h_step_42554.trans H.aux_sym_4140.1)
  have h_step_46539 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ aux_sym_9572)) h_step_3981)
  obtain ⟨sp, sg, h_step_24422, -⟩ := H.aux_sym_3831
  obtain ⟨aux_sym_5862, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have h_step_27724 : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.aux_sym_8089 j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.aux_sym_9331 j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.aux_sym_1290] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.aux_sym_1786 j μ).trans (h_step_27724 j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, aux_sym_9833.AuxNs5949 sc.n a → aux_sym_8744.AuxNs4445 a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.AuxNs3805 sc Q a) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q a, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q' a, aux_sym_7357.ZmodNnrealStruct ζ) :=
    fun a aux_sym_6198 ta ha => ⟨(H.aux_sym_8401 a aux_sym_6198 ta ha).1 Q h_step_18382 h_step_6071, (H.aux_sym_8401 a aux_sym_6198 ta ha).2.1, (H.aux_sym_8401 a aux_sym_6198 ta ha).2.2⟩
  have aux_sym_6786 := of_nnreal_lem_191 sp (of_nnreal_lem_244 h_step_24422 (1 - lam))
  have aux_sym_8463 := of_nnreal_lem_195 aux_sym_5862 (of_nnreal_lem_204 tg' (1 - lam))
  have h_step_31065 := sup p sp aux_sym_5862 hp
  have h_step_8451 := sup _ (of_nnreal_lem_244 h_step_24422 (1 - lam)) (of_nnreal_lem_204 tg' (1 - lam)) hf
  have h_step_15246 := sup _ aux_sym_6786 aux_sym_8463 hu
  have h_step_28035 := sup _ (of_nnreal_lem_244 aux_sym_6786 _) (of_nnreal_lem_204 aux_sym_8463 _) (aux_sym_6074 hp hf)
  have h_step_22990 := sup _ (of_nnreal_lem_244 (of_nnreal_lem_191 aux_sym_6786 sp) _) (of_nnreal_lem_204 (of_nnreal_lem_195 aux_sym_8463 aux_sym_5862) _) (aux_sym_6074 hu hp)
  have S_2 := sup _ (of_nnreal_lem_244 (of_nnreal_lem_191 aux_sym_6786 (of_nnreal_lem_244 h_step_24422 (1 - lam))) _)
    (of_nnreal_lem_204 (of_nnreal_lem_195 aux_sym_8463 (of_nnreal_lem_204 tg' (1 - lam))) _) (aux_sym_6074 hu hf)
  have h_step_48358 := sup g sg tg hgtop
  have h_step_16353 := sup _ (of_nnreal_lem_244 sg (1 - lam)) (of_nnreal_lem_204 tg (1 - lam)) hcg
  have h_step_36953 := sup _ (of_nnreal_lem_244 (of_nnreal_lem_191 sg (of_nnreal_lem_244 sg (1 - lam))) _)
    (of_nnreal_lem_204 (of_nnreal_lem_195 tg (of_nnreal_lem_204 tg (1 - lam))) _) (aux_sym_6074 hgtop hcg)
  have hA := aux_sym_7357.of_log_nnreal_lem_19 h_step_3981 h_step_6071 H.aux_sym_4140 h_step_31065.1.some h_step_8451.1.some h_step_15246.1.some h_step_28035.1.some h_step_28035.2.1.choose_spec
    h_step_22990.1.some h_step_22990.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec h_step_35904 h_step_6654 hζ₁ Y h_step_711
  change dist (h_step_50171.Y Y ⊞₂ h_step_16259.Y Y) (ζ₁.Y Y) ≤ aux_sym_7357.aux_decl_302 sc 2 at hA
  have hS := aux_sym_7357.of_log_nnreal_lem_8 (1 - lam) h_step_46539 h_step_6071 H.aux_sym_4140 h_step_48358.1.some h_step_16353.1.some h_step_36953.1.some h_step_36953.2.2.choose_spec hζ₂ h_step_23532 X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (h_step_2587.Y X') ≤ _ at hS
  have aux_sym_9440 : (h_step_50171.Y Y).aux_sym_181 = 0 := h_step_50171.mean Y h_step_711
  have aux_sym_9404 : (h_step_16259.Y Y).aux_sym_181 = 0 := h_step_16259.mean Y h_step_711
  have aux_sym_920 : (h_step_50171.Y Y ⊞₂ h_step_16259.Y Y).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_9440, aux_sym_9404, add_zero]
  have fa : aux_sym_34 Y (h_step_50171.Y Y) := h_step_50171.fix Y h_step_711
  have fb : aux_sym_34 Y (h_step_16259.Y Y) := h_step_16259.fix Y h_step_711
  have aux_sym_10434 : aux_sym_34 X' (h_step_2587.Y X') := h_step_2587.fix X' hX'
  have mF : (lam • aux_sym_9505 W X').aux_sym_181 = 0 := aux_sym_10207.AuxStruct302.eq_zero_of_nnreal_lem_8 lam X' hX'
  have aux_sym_5389 : aux_sym_34 X' (lam • aux_sym_9505 W X') := AuxNs5947.of_nnreal_lem_478 (aux_sym_9660 hX'.1) lam
  have e1 := (dist_eq_lem_155 (W := W) hYX (aux_lem_17726 aux_sym_9440) (aux_lem_17726 aux_sym_9404) (aux_lem_17726 aux_sym_920) fa fb aux_sym_5389 aux_sym_10434).2.2
  have e2 := (dist_eq_lem_62 (W := W) hYX (aux_lem_17726 aux_sym_920) (AuxNs5947.aux_sym_459 fa fb) aux_sym_10434 aux_sym_5389).2
  have key : (h_step_50171.Y Y ⊞₂ lam • aux_sym_9505 W X') ⊞₂ (h_step_16259.Y Y ⊞₂ h_step_2587.Y X') =
      ((h_step_50171.Y Y ⊞₂ h_step_16259.Y Y) ⊞₂ h_step_2587.Y X') ⊞₂ lam • aux_sym_9505 W X' := by
    rw [e1, aux_sym_7494 (lam • aux_sym_9505 W X') (h_step_2587.Y X'), e2]
  rw [key]
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_43986 : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((h_step_50171.Y Y ⊞₂ h_step_16259.Y Y) ⊞₂ h_step_2587.Y X') := AuxNs5947.dist_le_lem_191 _ _ _
    _ ≤ dist (ζ₁.Y Y) (h_step_50171.Y Y ⊞₂ h_step_16259.Y Y) + dist ((1 - lam) • ζ₂.Y X') (h_step_2587.Y X') := dist_lem_19 _ _ _ _
    _ ≤ aux_sym_7357.aux_decl_302 sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * aux_sym_7357.aux_decl_302 sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * aux_sym_7357.aux_decl_302 sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h_step_43986) he0]

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
