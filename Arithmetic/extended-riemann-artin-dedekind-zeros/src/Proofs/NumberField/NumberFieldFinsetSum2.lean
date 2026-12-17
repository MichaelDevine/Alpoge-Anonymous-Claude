module
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def lam : aux_sym_1797 → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ω)

def top (j : ℕ) : aux_sym_1797 → aux_sym_8728 D (G.M 0) := fun ω =>
  zmodDef_268 b (G.M 0) (lam G ω + G.aux_sym_246 * aux_sym_1850 b (G.aux_sym_491 j ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω))

end aux_sym_9833.Field.AuxNs1072
