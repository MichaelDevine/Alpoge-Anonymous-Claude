module

public import Proofs.General.AuxModule17

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

structure AuxNs5145 where
  J : auxDef_6965 aux_sym_247
  Δ : ℕ → auxDef_6965 aux_sym_247
  M : aux_sym_3844.{0} ℚ
  F : aux_sym_1917 aux_sym_247 → M.F
  model : AuxNs6188 aux_sym_1917.AuxNs392 J Δ
  rep : aux_sym_96 aux_sym_1917.AuxNs392 J M F
  gen : ∀ (ι : Type) [Fintype ι], M.aux_sym_995 (aux_decl_694 aux_sym_1917.AuxNs392 F) ι = Set.univ
  prod : AuxNs2568 aux_sym_1917.AuxNs392 F
  add : ∀ I I' (x x' : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → x'.AuxNs6217 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x
  aux_sym_5311 : ∀ (ϱ : ℝ≥0) I (x x' : aux_sym_1917 aux_sym_247), x.AuxNs6217 I → x'.AuxNs6217 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def AuxNs6375.AuxNs424 (m : AuxNs6375 aux_sym_247) (J : auxDef_6965 aux_sym_247) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ) (I : Finset aux_sym_247),
    s.AuxNs91 aux_sym_1917.AuxNs392 → s.aux_sym_7508 I →
      Tendsto (fun ϱ : ℝ => integralCardDef m.F (s.auxDef_11642 (aux_sym_1917.lift ϱ I))) atTop (𝓝 (J s))

end aux_sym_4249
