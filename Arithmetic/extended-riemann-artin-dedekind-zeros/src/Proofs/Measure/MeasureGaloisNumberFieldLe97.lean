module

public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLe184
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldEq42
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem card_le_lem_242 (E : AuxNs3964 L) (hc : 1 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have h_step_37521 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_38957 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := E.aux_sym_7415.1.2.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have h_step_45884 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_step_38957
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    unfold AuxNs3964.Υ
    push_cast
    exact this
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.aux_sym_10850) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_31128 : 0 ≤ E.sc.τ := le_trans (inv_pos.2 h_step_45916).le h_step_37521
  have hlo : 0 < E.sc.lo := by nlinarith
  have h_step_20916 : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_step_2954
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul h_step_37521 (le_trans (pow_le_pow_left₀ (by positivity) h_step_45884 2) h_step_2954) (by positivity) h_step_31128
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ h_step_45916.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_step_10953
  rw [div_le_div_iff₀ h_step_20916 (by norm_num)]
  nlinarith

theorem aux_eq_lem_7009 (E : AuxNs3964 L) {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (Y : aux_sym_1797 → aux_sym_8728 E.w.D q') :
    aux_sym_840 X Y = E.w.auxDef_6287 1 X ((fun y => -aux_sym_1850 (E.w.aux_decl_33 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.aux_decl_33 1).repr (-aux_sym_1850 (E.w.aux_decl_33 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.aux_eq_lem_7382 1]
  push_cast
  ring

theorem aux_le_lem_829 (E : AuxNs3964 L) {q : ℕ} [NeZero q] (y : aux_sym_8728 E.w.D q) :
    finsetDef_86 (E.w.aux_decl_33 1) (-aux_sym_1850 (E.w.aux_decl_33 1) y) ≤ q := by
  unfold finsetDef_86
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.aux_eq_lem_7382 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem aux_lem_9231 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 D (q' i)}
    (h : AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : AuxNs2909 (aux_sym_352 (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact aux_sym_3104.2 ⟨(aux_iff_lem_1763.1 hX).1 i, (aux_iff_lem_1763.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem aux_lem_16844 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 D (q' i)}
    (h : AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    AuxNs2909 (aux_sym_352 (fun ω i => aux_sym_840 (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := AuxNs2909.aux_lem_5600 (show AuxNs2909 (aux_sym_352 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => aux_sym_840 (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [aux_sym_840, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
