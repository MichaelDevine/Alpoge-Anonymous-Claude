module

public import Proofs.Measure.MeasurableMeasureIntegralEq38

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440 AuxStruct315

variable {L : Type*} [aux_sym_7861 L]

structure AuxNs5475 (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem aux_sym_740.aux_sym_700 {z : aux_sym_6440 L} {R : ℝ} (hz : aux_sym_740 z R) (hR : 0 ≤ R) :
    AuxNs5475 R fun V => aux_sym_6129 z (aux_sym_294 V) where
  bot := by rw [aux_eq_zero_lem_892, aux_eq_zero_lem_235]
  abs_le := fun {V W} hVW => by
    have hi := measure_lem_11 z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := AuxStruct315.aux_sym_4634 (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := AuxStruct315.aux_sym_5520 (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (AuxStruct315.aux_sym_5520 (inf_le_inf_left _ hVW)), by linarith⟩
    have h_step_10213 : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) h_step_10213 fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) h_step_10213 ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.aux_eq_lem_11018 hR, hz.aux_eq_lem_11018 hR, abs_le]
    constructor <;> nlinarith

namespace AuxNs5475
variable {R : ℝ} {g : L → ℝ}

theorem aux_le_lem_2978 (hg : AuxNs5475 R g) (V W : L) : |g V - g W| ≤ R * aux_decl_247 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [AuxStruct315.aux_decl_247, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [AuxStruct315.aux_sym_4634 V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def aux_sym_3781 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem aux_le_lem_713 (hg : AuxNs5475 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    aux_sym_3781 R g V S ≤ aux_sym_3781 R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [aux_sym_3781, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem aux_le_lem_7385 (hg : AuxNs5475 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    aux_sym_3781 R g V T ≤ aux_sym_3781 R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [aux_sym_3781, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem aux_eq_zero_lem_1153 (hg : AuxNs5475 R g) (V : L) : aux_sym_3781 R g V ⊥ = 0 := by
  simp [aux_sym_3781, hg.bot, aux_sym_7861.val_bot]

private theorem sum_le_lem_221 (hg : AuxNs5475 R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * aux_sym_3781 R g V ⊤ ≤ ∑ i, w i * aux_sym_3781 R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((aux_le_lem_7385 hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (aux_eq_zero_lem_1153 hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ aux_sym_3781 R g V (S i) := fun i h =>
      (aux_eq_zero_lem_1153 hg _).ge.trans (aux_le_lem_713 hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (aux_le_lem_7385 hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (aux_le_lem_7385 hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : AuxNs5475 R g) (hR : 0 ≤ R) (hm : aux_sym_127 L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : aux_sym_6440 L)
    (hx : ∀ z, aux_sym_6129 z x = ∑ i, w i * aux_sym_6129 z (aux_sym_294 (S i)) - c * z.aux_sym_181) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * aux_sym_2804 x := by
  obtain ⟨V, -, hV⟩ := sum_le_lem_221 hg n S hS w c
  have e : ∑ i, (w i : ℝ) * aux_sym_3781 R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [aux_sym_3781]; ring
  have cs : ∀ T : L, |aux_sym_6129 (aux_sym_294 T) x| ≤ aux_sym_2804 x := fun T => by
    have := aux_eq_lem_10643 T ▸ (aux_sym_7861.aux_sym_630 T).trans hm.le
    exact (aux_le_lem_2748 _ _).trans
      (mul_le_of_le_one_left (aux_sym_6881 x) (by nlinarith [aux_sym_6881 (aux_sym_294 T)]))
  have hV' := hx (aux_sym_294 V)
  have hT := hx (aux_sym_294 ⊤)
  simp only [aux_eq_lem_4130, aux_eq_lem_8348, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [aux_sym_3781, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (aux_sym_6129 (aux_sym_294 V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (aux_sym_6129 (aux_sym_294 ⊤) x) |>.trans (cs ⊤)) hR]

theorem aux_lem_16079 (hg : AuxNs5475 R g) {h : aux_sym_6440 L} (htop : g ⊤ ≤ aux_sym_6129 (aux_sym_294 ⊤) h)
    (aux_sym_5024 : ∀ a, aux_sym_6129 (aux_sym_294 (h.step a)) h ≤ g (h.step a)) : aux_sym_740 h R := by
  refine ⟨?_, fun a ha => aux_sym_7861.aux_eq_lem_16269 ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (aux_sym_7861.aux_eq_lem_10454 ?_).ge
    have h₁ := aux_le_lem_6482 h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = aux_sym_127 L from rfl] at h₂
    nlinarith [aux_sym_5024 b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, aux_sym_7861.val_bot] at h₁
    nlinarith [aux_le_lem_3973 h a, aux_sym_5024 a, aux_sym_7861.aux_sym_10201 (h.step a)]

end AuxNs5475

end aux_sym_4249.aux_sym_1256
