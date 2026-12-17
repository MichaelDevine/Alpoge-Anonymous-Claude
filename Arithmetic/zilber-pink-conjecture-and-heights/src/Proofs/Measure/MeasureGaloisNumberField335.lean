module
public import Proofs.Measure.MeasureGaloisNumberField260
public import Proofs.Galois.GaloisNumberFieldFinset2
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldFinrankEq9
public import Proofs.ZMod.ZmodFinsetCard11
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace aux_sym_7425
variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (aux_sym_360 L) := finsetDef_126 D.Qs

open Classical in
def aux_sym_4639 (α : κ) (p : aux_sym_360 L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def auxDef_821 (p : aux_sym_360 L) : ℝ := if p ∈ D.Ps then D.aux_sym_3442 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def aux_sym_7517 (p : aux_sym_360 L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev aux_sym_1782 (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × aux_sym_8728 w.D w.m0

def auxDef_673 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (i : κ × Fin D.N) : aux_sym_1797 → 𝓞 L :=
  w.algHomDef_175 1 fun o => zmodDef_208 w.m0 (D.M i.1) (X i o)

def auxDef_2719 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (i : κ × Fin D.N) (o : aux_sym_1797) : D.aux_sym_1782 i.1 :=
  auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def auxDef_8531 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (p : aux_sym_360 L) (i : κ × Fin D.N) (o : aux_sym_1797) :
    aux_sym_7243 p.1.P × D.aux_sym_1782 i.1 :=
  (p.1.ι (D.auxDef_673 X i o), D.auxDef_2719 X i o)

def auxDef_7190 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (i : κ × Fin D.N) (o : aux_sym_1797) : aux_sym_8728 w.D D.N₀ × D.aux_sym_1782 i.1 :=
  (zmodDef_268 (w.aux_decl_33 1) D.N₀ (D.auxDef_673 X i o), D.auxDef_2719 X i o)

def aux_sym_3981 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) : w.W.M.F := aux_sym_9505 w.W fun o i => D.auxDef_7190 X i o

open Classical in
def auxDef_9225 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (p : aux_sym_360 L) : w.W.M.F :=
  if p ∈ D.Ps then aux_sym_4646 w.W (D.auxDef_8531 X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.aux_sym_3981 X

open Classical in
def ν (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) : w.AuxNs3 := finsetDef_274 (D.Ps ∪ D.P₂) (D.auxDef_9225 X)

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
