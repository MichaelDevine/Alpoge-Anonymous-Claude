module

public import Proofs.Matrix.MatrixNnreal3
public import Proofs.Measure.MeasurableMeasureIntegrable63
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem aux_lem_30101 {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) :
    LipschitzWith (Real.toNNReal (aux_sym_2804 x)) fun y : aux_sym_6440 L => aux_sym_6129 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (aux_sym_6881 x)]
  exact aux_le_lem_3977 x y y'


theorem aux_le_lem_9291 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) : 𝔟 ≤ AuxNs4727.const (⊤ : M.Sub Unit) :=
  AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_15885 e]; exact le_top

theorem aux_le_lem_10657 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) : AuxNs4727.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_1469 e]; exact bot_le

theorem aux_ne_zero_lem_515 {K : Type} [Field K] (s : OnePoint K) : aux_sym_10033.aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem aux_le_lem_3924 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end aux_sym_9833
