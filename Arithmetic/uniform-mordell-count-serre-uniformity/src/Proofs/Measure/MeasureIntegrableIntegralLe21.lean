module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs3
public import Proofs.Measure.MeasureIntegralFilterDefs

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440 AuxStruct315

variable {K : Type}

theorem AuxNs96.le_of_finset_sum_lem {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : AuxNs96 ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace AuxNs2646
variable [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)

theorem aux_lem_30865 : AuxNs3394 L.dg where
  bot := by rw [← map_bot L.aux_sym_2745, L.aux_sym_6204]
  top := by rw [← TopHomClass.map_top L.aux_sym_2745, L.aux_sym_6204]
  sub x y := by simpa using L.drop x y ∅
  aux_sym_2982 := L.aux_sym_10317

theorem aux_eq_lem_16295 (s : K) : L.ev s ⊥ = ⊥ := aux_sym_7861.aux_eq_lem_8696 (by rw [L.aux_sym_4922, aux_sym_7861.val_bot])

def aux_sym_7170 (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem aux_le_lem_10118 (s : K) (x y : L.S) : 0 ≤ L.aux_sym_7170 s x y := by
  rw [aux_sym_7170, ← L.aux_sym_4922 s, sub_nonneg]
  exact AuxStruct315.aux_sym_5520 ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem aux_ne_lem_173 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.aux_lem_30865.sub x y))

variable {L} in
theorem sum_le_of_finset_lem_36 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.aux_sym_7170 s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := aux_ne_lem_173 hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← aux_sym_7170.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.aux_le_lem_10118 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.aux_le_lem_10118 s x y)] at h
  linarith

section AuxNs1675
variable {L} {ξ : aux_sym_6440 L.S} {R : ℝ}

theorem aux_ne_lem_215 (h : L.integralEnnrealNnrealDef ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.aux_lem_30865.measurable_lem_62 ξ) h).mono fun _ h => h.ne

theorem integrable_lem_21 (h : L.integralEnnrealNnrealDef ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.aux_lem_30865.measurable_lem_62 ξ).aemeasurable h

private theorem aux_subset_lem_6 (hξ : aux_sym_740 ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.aux_lem_27591 h, L.aux_lem_30865.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.aux_lem_30865.bot, ENNReal.toReal_zero]

theorem integral_eq_lem_31 (hξ : aux_sym_740 ξ R) (h : L.integralEnnrealNnrealDef ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integralEnnrealNnrealDef ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (aux_subset_lem_6 hξ),
    integral_toReal (L.aux_lem_30865.measurable_lem_62 ξ).aemeasurable ((aux_ne_lem_215 h).mono fun _ h => h.lt_top), integralEnnrealNnrealDef]

theorem ne_of_measure_lem (hξ : aux_sym_740 ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.integralEnnrealNnrealDef ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (aux_subset_lem_6 hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [integralEnnrealNnrealDef, ← e]
  exact ENNReal.ofReal_ne_top

theorem le_of_nnreal_lem_79 (A : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (ξ.aux_decl_133 A) ≤ L.integralEnnrealNnrealDef ξ := by
  refine lintegral_mono fun a => ?_
  rw [aux_sym_7525]
  split_ifs
  exacts [L.aux_lem_30865.top.le.trans zero_le, le_rfl, L.aux_lem_30865.bot.le.trans zero_le]

end AuxNs1675

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def aux_sym_5829 (x : L.S) : ℝ := 𝔼 i, aux_sym_6129 (z i) (aux_sym_294 (L.ev (ν i) x))

def auxDef_6505 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem aux_lem_26810 (hR : 0 ≤ R) (hz : ∀ i, aux_sym_740 (z i) R) : AuxNs5475 R (L.aux_sym_5829 ν z) where
  bot := by simp only [aux_sym_5829, L.aux_eq_lem_16295, ((hz _).aux_sym_700 hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [aux_sym_5829, aux_sym_5829, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.aux_sym_4922] using ((hz i).aux_sym_700 hR).abs_le ((L.ev (ν i)).mono h)

private theorem aux_le_lem_8772 {y : M.F} (hR : 0 ≤ R) (hy : aux_sym_740 y R) (s : K) (x x' : L.S) :
    aux_sym_6129 y (aux_sym_294 (L.ev s x)) + aux_sym_6129 y (aux_sym_294 (L.ev s x')) ≤
      aux_sym_6129 y (aux_sym_294 (L.ev s (x ⊔ x'))) + aux_sym_6129 y (aux_sym_294 (L.ev s (x ⊓ x'))) + 2 * R * L.aux_sym_7170 s x x' := by
  have h₁ := aux_le_lem_735 y (L.ev s x) (L.ev s x')
  simp only [aux_sym_876 _ y] at h₁
  have h₂ := (abs_le.1 ((hy.aux_sym_700 hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.aux_sym_700 hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.aux_sym_7170 s x x' := by
    have m₁ := AuxStruct315.aux_sym_4634 x x'
    have m₂ := AuxStruct315.aux_sym_4634 (L.ev s x) (L.ev s x')
    rw [L.aux_sym_4922, L.aux_sym_4922] at m₂
    rw [aux_sym_7170, L.aux_sym_4922]
    linarith
  rw [e] at h₂
  rw [L.aux_sym_4922, ← aux_sym_7170] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem aux_eq_lem_3744 {x : L.S} (h : L.dg x ≠ ∞) :
    L.auxDef_6505 ν ϑ z x = (L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem aux_eq_lem_8938 : L.auxDef_6505 ν ϑ z ⊤ = L.aux_sym_5829 ν z ⊤ := by
  rw [L.aux_eq_lem_3744 (by simp [L.aux_lem_30865.top]), L.aux_lem_30865.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem aux_le_lem_1755 (aux_sym_4395 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.auxDef_6505 ν ϑ z x ≤ (L.aux_sym_5829 ν z x - ϑ * (ennrealNnrealIInfDef_2 L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [auxDef_6505, ite_eq_left h]; exact bot_le
  · rw [L.aux_eq_lem_3744 h, EReal.coe_le_coe_iff]
    gcongr
    exact le_of_ennreal_nnreal_lem_3 _ N x

omit [Nonempty ι] in
theorem aux_le_lem_5169 (aux_sym_4395 : 0 ≤ ϑ) (x : L.S) : L.auxDef_6505 ν ϑ z x ≤ L.aux_sym_5829 ν z x :=
  (L.aux_le_lem_1755 aux_sym_4395 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg aux_sym_4395 ENNReal.toReal_nonneg)))

private theorem aux_le_lem_1445 (hν : AuxNs96 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, aux_sym_740 (z i) R)
    (x y : L.S) : L.auxDef_6505 ν ϑ z x + L.auxDef_6505 ν ϑ z y ≤ L.auxDef_6505 ν ϑ z (x ⊔ y) + L.auxDef_6505 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [auxDef_6505, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, auxDef_6505, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := aux_ne_lem_173 hx hy
  rw [L.aux_eq_lem_3744 hx, L.aux_eq_lem_3744 hy, L.aux_eq_lem_3744 h₁, L.aux_eq_lem_3744 h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h_step_17686 : L.aux_sym_5829 ν z x + L.aux_sym_5829 ν z y ≤
      L.aux_sym_5829 ν z (x ⊔ y) + L.aux_sym_5829 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.aux_sym_7170 (ν i) x y := by
    simp only [aux_sym_5829, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.aux_le_lem_8772 hR (hz i) (ν i) x y
  have mean := hν.le_of_finset_sum_lem (fun s => L.aux_le_lem_10118 s x y) (sum_le_of_finset_lem_36 hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_le_of_finset_lem_36 hx hy ∅)
  linarith

private theorem aux_lem_6155 (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, aux_sym_740 (z i) R) :
    @UpperSemicontinuous L.S _ (AuxStruct315.distDef_2 (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.auxDef_6505 ν ϑ z) := by
  let := AuxStruct315.distDef_2 (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.aux_sym_5829 ν z x - ϑ * (ennrealNnrealIInfDef_2 L.dg N x).toReal < r := by
    by_contra! hN
    have aux_sym_2926 : L.dg x ≤ ENNReal.ofReal ((L.aux_sym_5829 ν z x - r) / ϑ) := by
      rw [← L.aux_lem_30865.i_sup_eq_lem_23]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.aux_lem_30865.aux_ne_lem_29 N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ aux_sym_4395).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.aux_sym_5829 ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg aux_sym_4395.le (ENNReal.toReal_nonneg (a := ennrealNnrealIInfDef_2 L.dg 0 x))]) aux_sym_4395.le
    rw [L.aux_eq_lem_3744 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top aux_sym_2926), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ aux_sym_4395).1 (ENNReal.toReal_le_of_le_ofReal pos aux_sym_2926)
    linarith
  have c₁ : Continuous (L.aux_sym_5829 ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.aux_lem_26810 ν hR hz).aux_le_lem_2978 x y).continuous
  have c₂ : Continuous fun x => (ennrealNnrealIInfDef_2 L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.aux_lem_30865.aux_lem_17774 N).aux_sym_10973 x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.aux_le_lem_1755 aux_sym_4395.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem sum_le_of_nnreal_finset_lem {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem aux_le_lem_10468 (hν : AuxNs96 ν π) (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, aux_sym_740 (z i) R) :
    ∃ h : aux_sym_6440 L.S, aux_sym_740 h R ∧
      (∀ x, L.dg x ≠ ∞ → L.aux_sym_5829 ν z x - ϑ * (L.dg x).toReal ≤ aux_sym_6129 (aux_sym_294 x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.aux_sym_5829 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = aux_sym_6129 (aux_sym_294 (h.step a)) h := by
  have aux_sym_700 := L.aux_lem_26810 ν hR hz
  obtain ⟨h, hle, heq⟩ := aux_lem_12197 (L.auxDef_6505 ν ϑ z)
    (by rw [L.aux_eq_lem_3744 (by simp [L.aux_lem_30865.bot])]; simp [aux_sym_700.bot, L.aux_lem_30865.bot])
    (by rw [L.aux_eq_lem_8938]; exact EReal.coe_ne_bot _)
    (fun x => ((L.aux_le_lem_5169 aux_sym_4395.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.aux_le_lem_1445 hν hR hπ hz) (L.aux_lem_6155 aux_sym_4395 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (aux_sym_700.bound hR L.fld_826 hS w c x hx))
      rw [L.aux_eq_lem_8938, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact sum_le_of_nnreal_finset_lem _ w fun i => L.aux_le_lem_5169 aux_sym_4395.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [auxDef_6505, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, aux_sym_700.aux_lem_16079 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.aux_eq_lem_8938, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.aux_le_lem_5169 (ν := ν) (z := z) aux_sym_4395.le (h.step a)
  · simpa only [L.aux_eq_lem_3744 hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.aux_eq_lem_3744 (fin a), EReal.coe_eq_coe_iff] using heq a

end AuxNs2646

end aux_sym_4249.aux_sym_1256
