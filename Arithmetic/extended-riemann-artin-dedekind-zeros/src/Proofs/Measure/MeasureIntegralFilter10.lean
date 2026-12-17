module

public import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasurableMeasureIntegrable89
import Proofs.Measure.MeasurableMeasureIntegralDefs11
import Proofs.Measure.MeasureTendstoNhdsLe6
import Proofs.Measure.MeasureFilterDistEq9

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
  aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem aux_le_lem_1249 {deg : L → EReal}
    (aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, AuxStruct315.aux_decl_247 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := AuxStruct315.distDef_2 (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, aux_sym_4352⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (aux_sym_9726 T r hr1)
  obtain ⟨S, hS, aux_sym_8921⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast aux_sym_4352)))
  have : c - min δ (c - r) < r := mod_cast aux_sym_8921.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem AuxNs1860.aux_lem_25855 {deg : L → EReal} (hd : AuxNs1860 deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem AuxNs1860.aux_lem_12197 {deg : L → EReal} (hd : AuxNs1860 deg) (B : ℝ)
    (hB : ∀ x : aux_sym_6440 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integralDef_6 (fun S => (deg S).toReal) x ≤ B * aux_sym_2804 x) :
    ∃ h : aux_sym_6440 L, AuxNs3240 deg h ∧ aux_sym_2804 h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.aux_lem_25855
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : aux_sym_6440 L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      integralDef_6 d y ≤ B * aux_sym_2804 y := fun y hy h_step_49800 => hB y hy fun a => (hP _).1 (h_step_49800 a)
  have hR : AuxNs6445.AuxNs5174 P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      aux_sym_9726 := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := aux_le_lem_1249 hd.aux_sym_9726 fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(aux_sym_127 L), fun S hS =>
        (AuxNs6445.aux_le_lem_8659 h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, aux_sym_7861.aux_sym_630 S]⟩ }
  obtain ⟨h, hle, aux_sym_5024, hn⟩ := hR.aux_lem_17194 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (aux_sym_5024 a).1, (aux_sym_5024 a).2]

private theorem sum_eq_of_finset_lem {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem aux_lem_12197 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : aux_sym_6440 L), Antitone S →
      (∀ z, aux_sym_6129 z x = ∑ i, w i * aux_sym_6129 z (aux_sym_294 (S i)) - c * z.aux_sym_181) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * aux_sym_2804 x : ℝ)) :
    ∃ h : aux_sym_6440 L, AuxNs3240 deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have h_step_51736 : d ⊥ = 0 := by simp [d, h0]
  refine (AuxNs1860.aux_lem_12197 ⟨h0, h1, hT, sup, aux_sym_9726⟩ B fun x hx aux_sym_8036 => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := i_sup_le_lem_24 hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → integralDef_6 f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [AuxNs6445.sum_eq_of_i_sup_lem hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have aux_sym_8921 : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [aux_sym_876 z x, aux_eq_lem_15238 x z, key (fun T => aux_sym_6129 (aux_sym_294 T) z) (AuxNs6445.aux_eq_zero_lem_1174 z)]
    rw [aux_eq_lem_4633]
    simp only [aux_sym_876 (aux_sym_294 _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← sum_eq_of_finset_lem, EReal.coe_mul, ← aux_sym_8921 ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← aux_sym_8921 _ (aux_sym_8036 _)]
  rw [key d h_step_51736]
  exact_mod_cast e ▸ hchain

def aux_sym_3781 (deg : L → EReal) (h x : aux_sym_6440 L) : ℝ≥0∞ :=
  ∫⁻ a, (((aux_sym_6129 (aux_sym_294 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg aux_sym_10888 : L → EReal} {h h' : aux_sym_6440 L}

private theorem aux_lt_lem_184 (x : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, AuxStruct315.aux_decl_247 (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ aux_sym_7861.tendsto_nhds_lem_146 hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [AuxStruct315.aux_eq_lem_3923 le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem aux_lt_lem_792 (x : aux_sym_6440 L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, AuxStruct315.aux_decl_247 S T < δ → |aux_sym_6129 (aux_sym_294 S) x - aux_sym_6129 (aux_sym_294 T) x| < ε := by
  have hn : 0 ≤ aux_sym_2804 x := dist_nonneg
  refine ⟨(ε / (aux_sym_2804 x + 1)) ^ 2, by positivity, fun S hS => (aux_le_lem_3639 S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (AuxStruct315.aux_decl_247 S T)]

theorem AuxNs3240.aux_sym_5814 (H : AuxNs3240 deg h)
    (aux_sym_9726 : @UpperSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.aux_sym_181 : ℝ) := by
  rw [← aux_eq_lem_4633 h]
  refine le_antisymm (H.1 ⊤) (aux_le_lem_1249 aux_sym_9726 fun ε hε => ?_)
  obtain ⟨δ, hδ, h_step_42453⟩ := aux_lt_lem_792 h ⊤ hε
  obtain ⟨a, ha⟩ := aux_lt_lem_184 h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (h_step_42453 _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show aux_sym_6129 (aux_sym_294 ⊤) h - ε < aux_sym_6129 (aux_sym_294 (h.step a)) h by linarith)

private theorem ennreal_iff_lem {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem AuxNs3240.aux_lem_31378 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) :
    AuxNs6445.AuxNs5235 fun S => (((aux_sym_6129 (aux_sym_294 S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [AuxNs6445.aux_eq_zero_lem_1174, hd.bot]; simp
  top := by rw [aux_eq_lem_4633, H.aux_sym_5814 hd.aux_sym_9726, ← EReal.coe_sub, sub_self]; simp
  aux_sym_2982 := by
    let _ := AuxStruct315.distDef_2 (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((aux_sym_6129 (aux_sym_294 S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((aux_sym_6129 (aux_sym_294 S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using ennreal_iff_lem (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine aux_le_lem_1249 hd.aux_sym_9726 fun ε hε => ?_
    obtain ⟨δ, hδ, h_step_42453⟩ := aux_lt_lem_792 h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : AuxStruct315.aux_decl_247 S T < min ε δ := by rwa [AuxStruct315.aux_eq_lem_10867]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (h_step_42453 S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show aux_sym_6129 (aux_sym_294 T) h - y.toReal - ε < aux_sym_6129 (aux_sym_294 S) h - y.toReal by linarith)

theorem AuxNs3240.aux_lem_15683 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) : LowerSemicontinuous (aux_sym_3781 deg h) :=
  (H.aux_lem_31378 hd).ennreal_nnreal_lem_3
theorem AuxNs3240.dist_le_lem_99 (hd : AuxNs1860 deg) (H : AuxNs3240 deg h) (x : aux_sym_6440 L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : aux_sym_6440 L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ aux_sym_3781 deg h y ≤ aux_sym_3781 deg h x :=
  (H.aux_lem_31378 hd).aux_lem_2182 x hε
end aux_sym_6440

end aux_sym_4249
