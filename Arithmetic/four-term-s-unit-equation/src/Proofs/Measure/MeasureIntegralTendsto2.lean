module

public import Proofs.Measure.MeasureIntegralFilterLe
import Proofs.Measure.MeasurableMeasureIntegrableLe5
import Proofs.Measure.MeasurableMeasureIntegralDefs4
import Proofs.Measure.MeasureTendstoNhdsLe4
import Proofs.Measure.MeasureFilterDistEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
open aux_sym_10020
def AuxNs3240 (deg : L → EReal) (h : aux_sym_6440 L) : Prop :=
  (∀ S, deg S ≤ (aux_sym_6129 (aux_sym_294 S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (aux_sym_6129 (aux_sym_294 (h.step a)) h : ℝ)
structure AuxNs1860 (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem AuxNs1860.aux_lem_25855 {deg : L → EReal} (hd : AuxNs1860 deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem AuxNs1860.aux_le_lem_1249 {deg : L → EReal} (hd : AuxNs1860 deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, AuxStruct315.aux_decl_247 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := AuxStruct315.distDef_2 (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, aux_sym_3679⟩ := Metric.eventually_nhds_iff.1 (hd.aux_sym_9726 T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (aux_sym_3679 (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem AuxNs1860.aux_lem_12197 {deg : L → EReal} (hd : AuxNs1860 deg) (B : ℝ) (hB : ∀ x : aux_sym_6440 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integralDef_6 (fun S => (deg S).toReal) x ≤ B * aux_sym_2804 x) :
    ∃ h : aux_sym_6440 L, AuxNs3240 deg h ∧ aux_sym_2804 h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.aux_lem_25855
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : aux_sym_6440 L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integralDef_6 (fun S => (deg S).toReal) x ≤ B * aux_sym_2804 x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : AuxNs6445.AuxNs5174 P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c aux_sym_3679 => ?_, |B| * √(aux_sym_127 L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.aux_le_lem_1249 fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := aux_sym_3679 ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (AuxNs6445.aux_le_lem_8659 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (aux_sym_630 S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.aux_lem_17194 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem sum_eq_of_finset_lem {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem aux_lem_12197 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : aux_sym_6440 L), Antitone S →
      (∀ z, aux_sym_6129 z x = ∑ i, w i * aux_sym_6129 z (aux_sym_294 (S i)) - c * z.aux_sym_181) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * aux_sym_2804 x : ℝ)) :
    ∃ h : aux_sym_6440 L, AuxNs3240 deg h := by
  refine (AuxNs1860.aux_lem_12197 ⟨h0, h1, hT, sup, aux_sym_9726⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := i_sup_le_lem_24 fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integralDef_6 f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [AuxNs6445.sum_eq_of_i_sup_lem hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [aux_sym_876, aux_eq_lem_15238, sum _ (AuxNs6445.aux_eq_zero_lem_1174 z), aux_eq_lem_4633]
    simp only [aux_sym_876 z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← sum_eq_of_finset_lem, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def aux_sym_3781 (deg : L → EReal) (h x : aux_sym_6440 L) : ℝ≥0∞ :=
  ∫⁻ a, (((aux_sym_6129 (aux_sym_294 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg aux_sym_10888 : L → EReal} {h h' : aux_sym_6440 L}
theorem AuxNs3240.aux_sym_5814 (H : AuxNs3240 deg h)
    (aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.aux_sym_181 : ℝ) := by
  let _ := AuxStruct315.distDef_2 (L := L)
  refine le_antisymm (aux_eq_lem_4633 h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => AuxStruct315.aux_decl_247 (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [AuxStruct315.aux_eq_lem_3923 le_top, aux_sym_127, sub_self] using (tendsto_nhds_lem_126 h).const_sub (aux_sym_127 L)
  have lim : Tendsto (fun n : ℕ => aux_sym_6129 (aux_sym_294 (h.step (-n))) h) atTop (𝓝 h.aux_sym_181) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => aux_eq_lem_4633 h ▸ aux_le_lem_3639 (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (aux_sym_2804 h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (aux_sym_9726 ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem ennreal_iff_lem {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem AuxNs3240.aux_lem_31378 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) :
    AuxNs6445.AuxNs5235 fun S => (((aux_sym_6129 (aux_sym_294 S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [AuxNs6445.aux_eq_zero_lem_1174, hd.bot], by simp [H.aux_sym_5814 hd.aux_sym_9726, aux_eq_lem_4633], ?_⟩
  let _ := AuxStruct315.distDef_2 (L := L)
  have cont : Continuous fun S : L => aux_sym_6129 (aux_sym_294 S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => aux_le_lem_3639 S T h) ?_)
    have lim : Tendsto (fun S => AuxStruct315.aux_decl_247 S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (aux_sym_2804 h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.aux_sym_9726).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using ennreal_iff_lem r.coe_nonneg
theorem AuxNs3240.aux_lem_15683 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) : LowerSemicontinuous (aux_sym_3781 deg h) :=
  (H.aux_lem_31378 hd).ennreal_nnreal_lem_3
theorem AuxNs3240.dist_le_lem_99 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) (x : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : aux_sym_6440 L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ aux_sym_3781 deg h y ≤ aux_sym_3781 deg h x := (H.aux_lem_31378 hd).aux_lem_2182 x hε
end aux_sym_6440

end aux_sym_4249
