module

public import Proofs.Measure.MeasureTendstoEventuallyLe10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

@[ext] structure aux_sym_6440 (L : Type*) [aux_sym_7861 L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_fld : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_fld_2 : IntegrableOn (fun a => a * (aux_sym_127 L - val (step a))) (Set.Iio 0)

structure AuxNs639 {L : Type*} [aux_sym_7861 L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_fld : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_fld_2 : IntegrableOn (fun a => a * (aux_sym_127 L - val (step a))) (Set.Iio 0)

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
@[reducible] def aux_decl_157 (s : ℝ → L) (h : AuxNs639 s) : aux_sym_6440 L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.integrable_fld, h.integrable_fld_2⟩
theorem aux_sym_6511 (x : aux_sym_6440 L) : AuxNs639 x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.integrable_fld, x.integrable_fld_2⟩
def aux_sym_3447 (x y : aux_sym_6440 L) (r : ℝ) : ℝ := ∫ a, AuxStruct315.rel (x.step a) (y.step (a - r))
def integralDef_9 (x y : aux_sym_6440 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r))
end aux_sym_6440

end aux_sym_4249
