module

public import Proofs.Measure.MeasureIntegralFilterDefs2
public import Proofs.Topology.TendstoNhdsFilter13
public import Proofs.Measure.MeasureIntegrableIntegral21

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_6440
namespace aux_sym_223
namespace AuxNs2376
variable {T : aux_sym_223}

theorem aux_eq_lem_5303 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toAuxStruct262.aux_sym_10069 (A ⊔ B) + T.toAuxStruct262.aux_sym_10069 (A ⊓ B) = T.toAuxStruct262.aux_sym_10069 A + T.toAuxStruct262.aux_sym_10069 B :=
  AuxStruct262.aux_eq_lem_6610 (N := T.toAuxStruct262) ⟨A, hA⟩ ⟨B, hB⟩

theorem dist_le_lem_367 (F G : T.toAuxStruct262.X) : |T.toAuxStruct262.aux_sym_10069 F.pt.1 - T.toAuxStruct262.aux_sym_10069 G.pt.1| ≤ dist F G := by
  have h := (AuxStruct315.aux_le_lem_3476 F.pt G.pt).trans (AuxNs423.aux_le_lem_9037 F G)
  rwa [aux_eq_lem_9332, Real.sqrt_one, one_mul] at h

theorem dist_le_lem_15 {S : T.Sub Unit} (hS : T.AuxNs94 S) (F G : T.toAuxStruct262.X) :
    |T.aux_sym_6907 S F.pt.1 - T.aux_sym_6907 S G.pt.1| ≤ dist F G := by
  have h₁ := card_le_lem_303 hS F.pt.2 G.pt.2
  have h₂ := card_le_lem_303 hS G.pt.2 F.pt.2
  have h₃ := dist_le_lem_31 F G
  have h₄ := dist_le_lem_31 G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem aux_eq_lem_6685 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.aux_sym_6907 T.o n = T.toAuxStruct262.aux_sym_10069 n := by
  simpa [aux_eq_lem_16223] using card_eq_lem_13 (ι := Unit) hn

theorem aux_lem_22611 {φ : ℝ} (hφ : 0 ≤ φ) : T.aux_sym_388 T.o φ :=
  ⟨T.aux_sym_2354 φ hφ _ aux_mem_lem_932, (aux_eq_lem_845 aux_mem_lem_932).ge.trans (aux_sym_9837 (neg_nonpos.2 hφ) aux_mem_lem_932)⟩

theorem aux_lem_4442 {S : T.Sub Unit} (hS : T.AuxNs94 S) {φ M : ℝ} (h : φ ≤ M) :
    T.aux_sym_9569 (-M) S ⊓ T.aux_sym_9569 (-φ) T.o = T.aux_sym_9569 (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [aux_eq_lem_16223] at pure
  rw [show -φ = -M + (M - φ) by ring, aux_lem_19528 _ _ aux_mem_lem_932, aux_lem_19528 _ _ hS.1,
    ← aux_eq_lem_5686 _ hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_932), pure]

private theorem aux_eq_lem_2259 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.AuxNs94 S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.aux_sym_388 n φ) (hM : φ ≤ M) (low : T.aux_sym_9569 (-φ) S ≤ G) (high : G ≤ T.aux_sym_9569 (-M) S ⊔ T.aux_sym_9569 φ T.o) :
    T.toAuxStruct262.aux_sym_10069 (n ⊓ G) = T.aux_sym_6907 S n + (T.toAuxStruct262.aux_sym_10069 (G ⊓ T.aux_sym_9569 φ T.o) - T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 φ T.o) +
      T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o) - φ * T.aux_sym_332 S) := by
  have hE : T.aux_sym_9569 φ T.o ∈ T.L Unit := aux_mem_lem_1060 φ aux_mem_lem_2387
  have hW : T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o ∈ T.L Unit := by
    simpa only [aux_eq_lem_16223] using T.fld_2495 φ _ (T.aux_sym_7336 (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.aux_sym_9569 φ T.o = n ⊓ (T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.aux_sym_9569 φ T.o) ≤ T.aux_sym_9569 (-φ) T.o ⊓ (T.aux_sym_9569 (-M) S ⊔ T.aux_sym_9569 φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, aux_lem_4442 hS hM]
  have h₁ := aux_eq_lem_5303 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := aux_eq_lem_5303 hn hW
  have h₃ := (aux_mem_lem_1117 hS hn φ).2
  rw [← aux_eq_lem_8850 hS hn hb.2, aux_eq_lem_16223] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [aux_sym_7861 𝔏] {P : T.AuxNs2376 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem AuxNs6560.aux_eq_lem_11457 (h : P.AuxNs6560 s G) (hs : AuxNs1718 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.aux_sym_388 n φ) (e : s (-φ) = s φ) :
    T.toAuxStruct262.aux_sym_10069 (n ⊓ G) - T.toAuxStruct262.aux_sym_10069 (T.o ⊓ G) = T.aux_sym_6907 (P.aux_sym_2528 (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.aux_lem_15416
  have high : G ≤ T.aux_sym_9569 (-(R + φ)) (P.aux_sym_2528 (s φ)) ⊔ T.aux_sym_9569 φ T.o := h.aux_sym_8340 fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((aux_sym_4375 _ (P.aux_sym_5596 _) aux_mem_lem_932).2 (P.aux_le_lem_3776 _)).trans
        (aux_sym_9837 (by linarith) aux_mem_lem_932)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((aux_sym_4375 _ (P.aux_sym_5596 _) (P.aux_sym_5596 _)).2 (P.aux_sym_2528.monotone (e ▸ hs.anti h₁))).trans
        (aux_sym_9837 (by linarith) (P.aux_sym_5596 _))).trans le_sup_left
    · rw [top β h₂, P.aux_eq_lem_7196, aux_eq_lem_13946]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [aux_eq_lem_2259 (P.pure _) (h.aux_mem_lem_2427 hs) hn hb hM (h.le φ) high,
    aux_eq_lem_2259 (P.pure _) (h.aux_mem_lem_2427 hs) aux_mem_lem_2387 (aux_lem_22611 hφ) hM (h.le φ) high, aux_eq_zero_lem_824 (P.pure _)]
  ring

variable (P) in
def auxDef_13493 (y : aux_sym_6440 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.aux_sym_6907 (P.aux_sym_2528 (y.step β)) n - if β < 0 then T.toAuxStruct262.aux_sym_10069 n else 0

theorem aux_eq_zero_lem_791 {y : aux_sym_6440 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.auxDef_13493 y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [auxDef_13493, h₂, P.aux_eq_lem_9487, aux_eq_lem_6685 hn, ite_eq_left h₁, sub_self]
  · rw [auxDef_13493, h₂, P.aux_eq_lem_7196, aux_eq_zero_lem_1671 hn, ite_eq_right h₁.not_gt, sub_self]

private def auxDef_13798 (F : T.toAuxStruct262.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toAuxStruct262.aux_sym_10069 (n ⊓ T.aux_sym_9569 (ξ * a) F.pt.1) - T.toAuxStruct262.aux_sym_10069 (T.o ⊓ T.aux_sym_9569 (ξ * a) F.pt.1) -
    if a < 0 then T.toAuxStruct262.aux_sym_10069 n else 0

private theorem integral_dist_eq_of_nnreal_lem_3 (F H : T.toAuxStruct262.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist AuxNs423.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, auxDef_13798 F H.pt.1 ξ a := by
  have h_step_26704 : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ AuxNs3889.shift β F.pt) -
    val ((AuxNs423.o : T.toAuxStruct262.X).pt ⊓ AuxNs3889.shift β F.pt) -
      if 0 < β then val H.pt - val (AuxNs423.o : T.toAuxStruct262.X).pt else 0) (-ξ)
  rw [← AuxNs423.integral_dist_lt_lem, inv_neg, abs_neg, abs_of_pos (inv_pos.2 h_step_26704), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h h_step_26704.le, mul_neg_of_pos_of_neg h_step_26704⟩
  have base : val (AuxNs423.o : T.toAuxStruct262.X).pt = 0 := AuxNs3889.aux_sym_9225
  have shift : T.aux_sym_9569 (ξ * a) F.pt.1 = (AuxNs3889.shift (-ξ * a) F.pt).1 := by rw [aux_eq_lem_6536, neg_mul, neg_neg]
  simp only [auxDef_13798, sign, base, sub_zero, shift, ← aux_eq_lem_14206]
  rfl

private theorem measurable_of_nnreal_lem_15 (F : T.toAuxStruct262.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (auxDef_13798 F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toAuxStruct262.aux_sym_10069 (m ⊓ T.aux_sym_9569 (ξ * a) F.pt.1) := fun m hm a b h =>
    aux_le_lem_6542 ((T.L Unit).inf_mem hm (aux_mem_lem_1060 _ F.pt.2)) ((T.L Unit).inf_mem hm (aux_mem_lem_1060 _ F.pt.2))
      (inf_le_inf_left m (aux_sym_9837 (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.fld_1412 _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ aux_mem_lem_2387).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem aux_le_lem_9642 (F H : T.toAuxStruct262.X) (ξ : ℝ≥0) (a : ℝ) :
    |auxDef_13798 F H.pt.1 ξ a| ≤ 2 * dist H AuxNs423.o := by
  have h₁ := (AuxStruct315.aux_le_lem_3476 _ _).trans ((AuxStruct315.aux_le_lem_9678 H.pt (AuxNs423.o : T.toAuxStruct262.X).pt
    ⟨_, aux_mem_lem_1060 (ξ * a) F.pt.2⟩).trans (AuxNs423.aux_le_lem_9037 H AuxNs423.o))
  have h₂ := dist_le_lem_367 H AuxNs423.o
  rw [aux_eq_lem_9332, Real.sqrt_one, one_mul] at h₁
  rw [show T.toAuxStruct262.aux_sym_10069 (AuxNs423.o : T.toAuxStruct262.X).pt.1 = 0 from T.toAuxStruct262.aux_eq_zero_lem_1065 Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toAuxStruct262.aux_sym_10069 H.pt.1 else 0| ≤ dist H AuxNs423.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [auxDef_13798, ← aux_eq_lem_14206, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : aux_sym_6440 𝔏} {F : T.toAuxStruct262.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem aux_lem_26130 (hy : (range y.step).Finite) (h : P.AuxNs6560 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.aux_sym_388 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : auxDef_13798 F n ξ a = P.auxDef_13493 y n a := by
  have h_step_26704 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := aux_lem_14077 (of_nnreal_lem_266 hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [aux_sym_10291 hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.aux_sym_9569 hs (-(ξ * a))).aux_eq_lem_11457 (hs.aux_sym_60 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [auxDef_13798, this, auxDef_13493]

variable {γ : ℝ≥0 → T.toAuxStruct262.X} {c : ℝ}

private theorem integral_eq_lem_9 (hy : (range y.step).Finite) (h : ∀ ξ, P.AuxNs6560 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = AuxNs423.o) (H : T.toAuxStruct262.X) (hφ : 0 ≤ φ) (hb : T.aux_sym_388 H.pt.1 φ) :
    aux_sym_5047 γ H = ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (aux_lem_14077 hy).aux_lem_15416
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine eq_of_tendsto_nhds_lem (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => auxDef_13798 (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H AuxNs423.o)
    (.of_forall fun ξ => (measurable_of_nnreal_lem_15 _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [distNnrealDef_3, h₀, integral_dist_eq_of_nnreal_lem_3 _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact aux_le_lem_9642 _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [aux_lem_26130 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), aux_eq_zero_lem_791 H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [aux_lem_26130 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), aux_eq_zero_lem_791 H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [eventually_nhds_eq_lem_13 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (aux_lem_26130 hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_lem_90 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.auxDef_13493 y n) := by
  have int := integrable_lem_55 hy (fun S => T.aux_sym_6907 (P.aux_sym_2528 S) n - val S * T.toAuxStruct262.aux_sym_10069 n)
    (by rw [P.aux_eq_lem_7196, aux_eq_zero_lem_1671 hn, aux_sym_7861.val_bot, zero_mul, sub_self])
    (by rw [P.aux_eq_lem_9487, aux_eq_lem_6685 hn, ← aux_sym_127, P.aux_sym_1852, one_mul, sub_self])
  refine (int.add ((aux_lem_14077 hy).integrable_lem_30.mul_const (T.toAuxStruct262.aux_sym_10069 n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, aux_sym_5807, auxDef_13493, P.aux_sym_1852]
  split_ifs <;> ring

private theorem integral_continuous_lem (hy : (range y.step).Finite) :
    Continuous fun H : T.toAuxStruct262.X => ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (aux_lem_14077 hy).aux_lem_15416
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_lem_90 hy H.pt.2) (integrable_lem_90 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (dist_le_lem_15 (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (dist_le_lem_367 H H')
      rw [indicator_of_mem hβ, auxDef_13493, auxDef_13493, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, aux_eq_zero_lem_791 H.pt.2 off, aux_eq_zero_lem_791 H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem integral_eq_lem_84 (hy : (range y.step).Finite) (h : ∀ ξ, P.AuxNs6560 (ξ • y).step (γ ξ).pt.1)
    (aux_sym_7026 : AuxNs2942 γ c) (h₀ : γ 0 = AuxNs423.o) (H : T.toAuxStruct262.X) : aux_sym_5047 γ H = ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := aux_lem_30862 H
  refine tendsto_nhds_unique ((aux_sym_7026.continuous_lem_39.tendsto H).comp lim)
    ((((integral_continuous_lem hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := aux_lem_22611 (T := T) (Nat.cast_nonneg φ)
  refine (integral_eq_lem_9 hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end AuxNs2376
end aux_sym_223
end aux_sym_4249
