module
public import Proofs.Measure.MeasureGaloisNumberField286

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AlgHomFinsetStruct (w : AuxNs1686 L) (c c₂ cF : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α))
    (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) where
  sc₂ : AuxStruct286
  inner : auxDef_13731 w sc sc₂ g c₂ cF
  lv : AlgHomFinsetStruct3 w c sc sc₂ g σ iA aux_sym_6470 S q J X V Ps
  ctx : ∀ p ∈ Ps, AuxNs3404 w c₂ cF sc₂ (logDef_70 g sc.T) sc.T σ p κ
  fld_1811 : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  fld_1713 : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T)
  fld_97 : ∀ p (hp : p ∈ Ps), (ctx p hp).algHomNnrealDef_10 (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)

end aux_sym_9833.Field.AuxNs305.AuxNs6869
