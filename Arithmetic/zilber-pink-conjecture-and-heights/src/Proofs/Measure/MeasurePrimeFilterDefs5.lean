module

public import Proofs.General.AuxModule27
public import Proofs.Measure.MeasureFilterEnnrealNonempty10
public import Proofs.Measure.MeasureMatrixZmodDefs3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AuxClass N] [DecidableEq N]

structure AuxNs5217 (Q : aux_sym_1917 N → Prop) (f : auxDef_6965 N) where
  T : aux_sym_223
  U : aux_sym_1917 N → T.Sub Unit
  U_zero : U aux_sym_1917.aux_sym_256 = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toAuxStruct262.AuxStruct27 fun p : {x // Q x} × ℝ => T.aux_sym_9569 p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q →
    T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 s.v fun i => T.aux_sym_9569 (-s.β i) (U (s.x i))) = f s

structure AuxNs144 (Q : aux_sym_1917 N → Prop) (J f : auxDef_6965 N) : Prop where
  aux_sym_8186 : AuxNs263 Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q → f s ≤ J s

variable {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N}
theorem AuxNs6188.aux_sym_234 (h : AuxNs6188 Q J Δ) : AuxNs144 Q J J :=
  ⟨h.aux_sym_8186, fun _ _ => le_rfl⟩
theorem AuxNs6188.of_prime_lem_7 (h : AuxNs6188 Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : AuxNs144 Q J (Δ ℓ) :=
  ⟨h.aux_sym_1155.aux_sym_8186 ℓ hℓ, h.aux_sym_1155.le ℓ hℓ⟩
def finsetDef_222 (Q : aux_sym_1917 N → Prop) (f : auxDef_6965 N) : Prop :=
  ∀ (I : Finset N) (x x' : aux_sym_1917 N) (ϑ : ℝ), Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
    f (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ

namespace AuxNs5217
variable (R : AuxNs5217 Q f)
def expDef_6 (x : aux_sym_1917 N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.aux_sym_9569 (Real.exp t * β) (R.U (x.aux_sym_226 (Real.exp t)))
def aux_sym_7026 (x : aux_sym_1917 N) (β : ℝ) : R.T.Sub Unit := R.T.aux_sym_9910 (Set.range (R.expDef_6 x β))
def aux_sym_8456 {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  AuxStruct26.Sub.aux_decl_369 s.v fun i => R.aux_sym_7026 (s.x i) (b - s.β i)

end AuxNs5217

end aux_sym_4249
