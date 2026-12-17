module

public import Proofs.Measure.MeasureFilterEnnrealNonempty3
public import Proofs.Measure.MeasurableMeasureIntegrable22

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

def matrixListDef (f : auxDef_6965 aux_sym_247) : Prop :=
  ∀ {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (β : κ → ℝ), matrixDef_298 v → (∀ i j, (x i j).AuxNs6217 (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => aux_sym_1917.listDef_84 (List.ofFn (x i)), β⟩

structure aux_sym_142 extends AuxNs5145 where
  normal : ∀ x x' : aux_sym_1917 aux_sym_247, x.AuxNs392 → x'.AuxNs392 → ∃ p q r, ∀ a b,
    aux_sym_3844.aux_sym_6360 (M := M) ((F x).step a ⊓ (F x').step b) = prodDef_43 p q r a b
  aux_sym_10013 : matrixListDef J
  prime_fld_2 : ∀ ℓ, ℓ.Prime → matrixListDef (Δ ℓ)

namespace AuxNs5145
variable (P : AuxNs5145) (W : ℕ → AuxNs5728) (𝒰 : Ultrafilter ℕ)
def AuxNs6793 (J : auxDef_6965 aux_sym_247) (Δ : ℕ → auxDef_6965 aux_sym_247) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ), s.AuxNs91 aux_sym_1917.AuxNs392 →
    Tendsto (fun i => P.J (s.auxDef_11642 (W i).AuxNs283)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.auxDef_11642 (W i).AuxNs283)) 𝒰 (𝓝 (Δ ℓ s))
end AuxNs5145

end aux_sym_4249
