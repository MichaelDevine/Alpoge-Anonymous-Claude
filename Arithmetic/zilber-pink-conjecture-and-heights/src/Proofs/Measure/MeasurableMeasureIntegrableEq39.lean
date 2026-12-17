module
public import Proofs.Measure.MeasureIntegralFilterDefs4
public import Proofs.Topology.TendstoNhdsFilter33
public import Proofs.Measure.MeasureIntegrableIntegral81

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
  T.toAuxStruct262.aux_eq_lem_6610 ⟨A, hA⟩ ⟨B, hB⟩

theorem dist_le_lem_367 (F G : T.toAuxStruct262.X) : |T.toAuxStruct262.aux_sym_10069 F.pt.1 - T.toAuxStruct262.aux_sym_10069 G.pt.1| ≤ dist F G := by
  have h := (AuxStruct315.aux_le_lem_3476 F.pt G.pt).trans (AuxNs423.aux_le_lem_9037 F G)
  rwa [aux_eq_lem_9332, Real.sqrt_one, one_mul] at h

theorem dist_le_lem_15 {S : T.Sub Unit} (hS : T.AuxNs94 S) (F G : T.toAuxStruct262.X) :
    |T.aux_sym_6907 S F.pt.1 - T.aux_sym_6907 S G.pt.1| ≤ dist F G := by
  have h₁ := T.card_le_lem_303 hS F.pt.2 G.pt.2
  have h₂ := T.card_le_lem_303 hS G.pt.2 F.pt.2
  have d₁ := T.dist_le_lem_31 F G
  have d₂ := T.dist_le_lem_31 G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem aux_eq_lem_6685 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.aux_sym_6907 T.o n = T.toAuxStruct262.aux_sym_10069 n := by
  simpa [aux_eq_lem_16223] using T.card_eq_lem_13 (ι := Unit) hn

theorem aux_lem_22611 {φ : ℝ} (hφ : 0 ≤ φ) : T.aux_sym_388 T.o φ := by
  refine ⟨T.aux_sym_2354 φ hφ _ aux_mem_lem_932, ?_⟩
  have h := T.aux_sym_2354 φ hφ _ (T.aux_sym_7336 (-φ) _ aux_mem_lem_932)
  have e := aux_eq_lem_13423 (T := T) aux_mem_lem_932 (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem aux_lem_4442 {S : T.Sub Unit} (hS : T.AuxNs94 S) {φ M : ℝ} (h : φ ≤ M) :
    T.aux_sym_9569 (-M) S ⊓ T.aux_sym_9569 (-φ) T.o = T.aux_sym_9569 (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [aux_eq_lem_16223] at e
  have e' := congrArg (T.aux_sym_9569 (-M)) e
  rwa [aux_eq_lem_5686 _ hS.1 (T.aux_sym_7336 _ _ aux_mem_lem_932), ← aux_lem_19528 _ _ aux_mem_lem_932, ← aux_lem_19528 _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem aux_eq_lem_2259 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.AuxNs94 S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.aux_sym_388 n φ) (hM : φ ≤ M) (low : T.aux_sym_9569 (-φ) S ≤ G)
    (high : G ≤ T.aux_sym_9569 (-M) S ⊔ T.aux_sym_9569 φ T.o) :
    T.toAuxStruct262.aux_sym_10069 (n ⊓ G) = T.aux_sym_6907 S n + (T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 (-φ) S ⊔ G ⊓ T.aux_sym_9569 φ T.o) - φ * T.aux_sym_332 S) := by
  obtain ⟨hL, hidx⟩ := T.aux_mem_lem_1117 hS hn φ
  have hb' := T.aux_eq_lem_8850 hS hn hb.2
  rw [aux_eq_lem_16223] at hL hidx hb'
  have hD : n ⊓ T.aux_sym_9569 (-M) S ≤ T.aux_sym_9569 (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, aux_lem_4442 hS hM])
  have key : (n ⊔ T.aux_sym_9569 (-φ) S) ⊓ G = T.aux_sym_9569 (-φ) S ⊔ G ⊓ T.aux_sym_9569 φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.aux_sym_9569 (-φ) S ⊔ T.aux_sym_9569 φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.aux_sym_9569 (-φ) S ⊔ G ⊓ T.aux_sym_9569 φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := aux_eq_lem_5303 hn hG
  have m₂ := aux_eq_lem_5303 hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [aux_sym_7861 𝔏] {P : T.AuxNs2376 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem AuxNs6560.aux_eq_lem_11457 (h : P.AuxNs6560 s G) (hs : AuxNs1718 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.aux_sym_388 n φ) (e : s (-φ) = s φ) :
    T.toAuxStruct262.aux_sym_10069 (n ⊓ G) - T.toAuxStruct262.aux_sym_10069 (T.o ⊓ G) = T.aux_sym_6907 (P.aux_sym_2528 (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.aux_lem_15416
  have hS := P.pure (s φ)
  have up : G ≤ T.aux_sym_9569 (-(φ + R)) (P.aux_sym_2528 (s φ)) ⊔ T.aux_sym_9569 φ T.o := h.aux_sym_8340 fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((aux_sym_4375 _ (P.aux_sym_5596 _) aux_mem_lem_932).2 (P.aux_le_lem_3776 _)).trans ?_)
      exact aux_sym_9837 (by linarith) aux_mem_lem_932
    have le : P.aux_sym_2528 (s β) ≤ P.aux_sym_2528 (s φ) := P.aux_sym_2528.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((aux_sym_4375 _ (P.aux_sym_5596 _) hS.1).2 le).trans (aux_sym_9837 (by linarith) hS.1))
    · rw [hi β (by linarith), P.aux_eq_lem_7196, aux_eq_lem_13946]
      exact bot_le
  have e₁ := aux_eq_lem_2259 hS (h.aux_mem_lem_2427 hs) hn hb (by linarith) (h.le φ) up
  have e₂ := aux_eq_lem_2259 hS (h.aux_mem_lem_2427 hs) aux_mem_lem_2387 (aux_lem_22611 hφ) (by linarith) (h.le φ) up
  rw [T.aux_eq_zero_lem_824 hS] at e₂
  linarith

variable (P) in
def auxDef_13493 (y : aux_sym_6440 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.aux_sym_6907 (P.aux_sym_2528 (y.step β)) n - if β < 0 then T.toAuxStruct262.aux_sym_10069 n else 0

theorem aux_eq_zero_lem_791 {y : aux_sym_6440 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.auxDef_13493 y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [auxDef_13493, e, P.aux_eq_lem_9487, aux_eq_lem_6685 hn, ite_eq_left hβ, sub_self]
  · rw [auxDef_13493, e, P.aux_eq_lem_7196, T.aux_eq_zero_lem_1671 hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : aux_sym_6440 𝔏} {F : T.toAuxStruct262.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toAuxStruct262.X} {c : ℝ}

private theorem measurable_lem_75 (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ aux_sym_6589 => indicator_of_notMem (fun h => aux_sym_6589 h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem integrable_lem_90 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.auxDef_13493 y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (aux_lem_14077 hy).aux_lem_15416
  have aux_sym_8596 : Measurable (P.auxDef_13493 y n) := (measurable_lem_75 hy fun v => T.aux_sym_6907 (P.aux_sym_2528 v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have aux_sym_2926 : ∀ β, ‖P.auxDef_13493 y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.aux_sym_6907 (P.aux_sym_2528 v) n| + |T.toAuxStruct262.aux_sym_10069 n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.aux_sym_6907 (P.aux_sym_2528 v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toAuxStruct262.aux_sym_10069 n else 0)| ≤ |T.toAuxStruct262.aux_sym_10069 n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne aux_sym_8596.aestronglyMeasurable
    (Eventually.of_forall aux_sym_2926)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact aux_eq_zero_lem_791 hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact aux_eq_zero_lem_791 hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def aux_sym_4684 (F H : T.toAuxStruct262.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ AuxNs3889.shift β F.pt) - val ((AuxNs423.o : T.toAuxStruct262.X).pt ⊓ AuxNs3889.shift β F.pt) -
    if 0 < β then val H.pt - val (AuxNs423.o : T.toAuxStruct262.X).pt else 0

private theorem measurable_lem_125 (F H : T.toAuxStruct262.X) : Measurable (aux_sym_4684 F H) := by
  have m : ∀ A : T.toAuxStruct262.X, Measurable fun β => val (A.pt ⊓ AuxNs3889.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ AuxNs3889.shift β F.pt) from
      fun a b h => AuxStruct315.aux_sym_5520 (inf_le_inf_left _ (F.aux_mono_lem_124 h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem dist_le_lem_70 (F H : T.toAuxStruct262.X) (β : ℝ) : |aux_sym_4684 F H β| ≤ 2 * dist H AuxNs423.o := by
  have d := AuxNs423.aux_le_lem_9037 H AuxNs423.o
  rw [aux_eq_lem_9332, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((AuxStruct315.aux_le_lem_3476 _ _).trans (AuxStruct315.aux_le_lem_9678 _ _ _)).trans d :
    |val (H.pt ⊓ AuxNs3889.shift β F.pt) - val ((AuxNs423.o : T.toAuxStruct262.X).pt ⊓ AuxNs3889.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((AuxStruct315.aux_le_lem_3476 H.pt (AuxNs423.o : T.toAuxStruct262.X).pt).trans d)
  rw [aux_sym_4684]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem integral_eq_of_nnreal_lem_2 (h₀ : γ 0 = AuxNs423.o) (H : T.toAuxStruct262.X) {t : ℝ≥0} (ht : 0 < t) :
    AuxNs355.distNnrealDef_3 γ H t = ∫ a, aux_sym_4684 (γ t) H (-t * a) := by
  have e : (dist (γ t) AuxNs423.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, aux_sym_4684 (γ t) H β :=
    AuxNs423.integral_dist_lt_lem (γ t) H AuxNs423.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (aux_sym_4684 (γ t) H), ← e, AuxNs355.distNnrealDef_3, h₀, dist_comm AuxNs423.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem aux_eq_lem_1117 (A F : T.toAuxStruct262.X) (r : ℝ) :
    val (A.pt ⊓ AuxNs3889.shift r F.pt) = T.toAuxStruct262.aux_sym_10069 (A.pt.1 ⊓ T.aux_sym_9569 (-r) F.pt.1) := by
  rw [← aux_eq_lem_6536]
  rfl

private theorem aux_eq_lem_9590 (hy : (range y.step).Finite) (h : P.AuxNs6560 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toAuxStruct262.X} (hφ : 0 ≤ φ) (hb : T.aux_sym_388 H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    aux_sym_4684 F H (-ξ * a) = P.auxDef_13493 y H.pt.1 a := by
  have hs : AuxNs1718 (ξ • y).step := aux_lem_14077 (of_nnreal_lem_266 hy ξ)
  have h_step_26704 : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [aux_sym_10291 hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.aux_sym_9569 hs (-(ξ * a))).aux_eq_lem_11457 (hs.aux_sym_60 _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have aux_sym_6589 : val (AuxNs423.o : T.toAuxStruct262.X).pt = 0 := AuxNs3889.aux_sym_9225
  rw [aux_sym_4684, auxDef_13493, aux_eq_lem_1117, aux_eq_lem_1117, aux_eq_lem_14206, aux_sym_6589, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem integral_eq_lem_9 (hy : (range y.step).Finite) (h : ∀ ξ, P.AuxNs6560 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = AuxNs423.o) (H : T.toAuxStruct262.X) (hφ : 0 ≤ φ) (hb : T.aux_sym_388 H.pt.1 φ) :
    aux_sym_5047 γ H = ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (aux_lem_14077 hy).aux_lem_15416
  refine AuxNs355.eq_of_tendsto_nhds_lem (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => aux_sym_4684 (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H AuxNs423.o)
    (.of_forall fun t => ((measurable_lem_125 (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (integral_eq_of_nnreal_lem_2 h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact dist_le_lem_70 _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [aux_eq_lem_9590 hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), aux_eq_zero_lem_791 H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [aux_eq_lem_9590 hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), aux_eq_zero_lem_791 H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [eventually_nhds_eq_lem_13 hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (aux_eq_lem_9590 hy (h t) ht hφ hb h₁ h₂).symm

private theorem integral_continuous_lem (hy : (range y.step).Finite) :
    Continuous fun H : T.toAuxStruct262.X => ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (aux_lem_14077 hy).aux_lem_15416
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_lem_90 hy H.pt.2) (integrable_lem_90 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.auxDef_13493 y H.pt.1 β - P.auxDef_13493 y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, auxDef_13493, auxDef_13493]
      have a₁ := abs_le.1 (dist_le_lem_15 (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (dist_le_lem_367 H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [aux_eq_zero_lem_791 H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        aux_eq_zero_lem_791 H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [aux_eq_zero_lem_791 H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        aux_eq_zero_lem_791 H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem integral_eq_lem_84 (hy : (range y.step).Finite) (h : ∀ ξ, P.AuxNs6560 (ξ • y).step (γ ξ).pt.1)
    (aux_sym_7026 : AuxNs2942 γ c) (h₀ : γ 0 = AuxNs423.o) (H : T.toAuxStruct262.X) : aux_sym_5047 γ H = ∫ β, P.auxDef_13493 y H.pt.1 β := by
  obtain ⟨tr, aux_sym_6778, lim, -⟩ := T.aux_lem_30862 H
  have aux_sym_4440 : ∀ k : ℕ, T.aux_sym_388 (tr k).pt.1 k := fun k => by
    rw [aux_sym_6778 k]
    exact ⟨le_sup_right, sup_le inf_le_right (aux_sym_9837 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) aux_mem_lem_932)⟩
  exact tendsto_nhds_unique (((aux_sym_7026.continuous_lem_39.tendsto H).comp lim).congr fun k =>
    integral_eq_lem_9 hy h h₀ (tr k) (Nat.cast_nonneg k) (aux_sym_4440 k)) (((integral_continuous_lem hy).tendsto H).comp lim)

end AuxNs2376
end aux_sym_223
end aux_sym_4249
