module

public import Proofs.Measure.MeasurePolyTendsto

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

abbrev AuxNs4528 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) := aux_sym_6440 (aux_sym_8690 Λ M)

namespace AuxNs4528
def aux_sym_347 (ξ : AuxNs4528 Λ M) (s : OnePoint K) : M.F := aux_sym_6440.aux_decl_211 (aux_sym_8690.ev s) (aux_sym_8690.aux_sym_4922 s) (aux_sym_8690.aux_eq_lem_975 s) ξ
theorem aux_eq_lem_691 (S : M.Sub Unit) : val (aux_sym_8690.aux_sym_2745 Λ S) = val S := rfl
def aux_sym_2745 (Λ : AuxNs1460 K) (z : M.F) : AuxNs4528 Λ M :=
  aux_sym_6440.aux_decl_211 (⟨aux_sym_8690.aux_sym_2745 Λ, OrderHomClass.mono (aux_sym_8690.auxDef_12519 Λ M)⟩ : M.Sub Unit →o aux_sym_8690 Λ M) aux_eq_lem_691 aux_sym_8690.aux_eq_lem_1504 z
def aux_sym_281 (s : OnePoint K) (z : M.F) (ξ : AuxNs4528 Λ M) : ℝ := aux_sym_6440.integralDef_6 (aux_sym_8690.aux_sym_281 s z) ξ
def aux_sym_235 (ξ : AuxNs4528 Λ M) : ℝ≥0∞ := ∫⁻ a, aux_sym_8690.aux_sym_92 (ξ.step a)
def AuxNs1207 (ξ : AuxNs4528 Λ M) : Prop := ξ.aux_sym_235 ≠ ∞
def aux_sym_92 (ξ : AuxNs4528 Λ M) : ℝ := ξ.aux_sym_235.toReal
def AuxNs6552 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : AuxNs4528 Λ M) : ℝ := ∑ v ∈ N, aux_sym_281 v (z v) ξ - ξ.aux_sym_92
def hom {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (ξ : AuxNs4528 Λ M) : AuxNs4528 Λ N :=
  aux_sym_6440.aux_decl_211 (aux_sym_8690.hom φ hφ) (aux_sym_8690.aux_lem_27178 φ hφ) (aux_sym_8690.aux_lem_13797 φ hφ) ξ
def aux_sym_1354 [DecidableEq K] (γ : GL (Fin 2) K) (ξ : AuxNs4528 Λ M) : AuxNs4528 Λ M :=
  aux_sym_6440.aux_decl_211 (aux_sym_8690.aux_sym_1354 γ).toOrderEmbedding.toOrderHom (aux_sym_8690.aux_eq_lem_6107 γ) (aux_sym_8690.aux_sym_1354 γ).map_top ξ
def aux_decl_111 (ξ : AuxNs4528 Λ M) : AuxNs4528 Λ M := aux_sym_6440.aux_decl_211 aux_sym_8690.aux_decl_111.toOrderEmbedding.toOrderHom aux_sym_8690.aux_eq_lem_3041 aux_sym_8690.aux_decl_111.map_top ξ
def aux_sym_10573 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (ξ : AuxNs4528 Λ M) : AuxNs4528 Λ N :=
  aux_sym_6440.aux_decl_211 (aux_sym_8690.aux_sym_10573 d) (aux_sym_8690.aux_eq_lem_7730 d) (aux_sym_8690.aux_eq_lem_13164 d) ξ
end AuxNs4528
theorem AuxStruct209.aux_lem_16382 (c : AuxStruct209 M) (Λ : AuxNs1460 K) (f : ℕ) : AuxNs639 fun a => aux_sym_8690.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = AuxNs4727.const S → aux_sym_8690.gen Λ f (c.step a) (c.deg a) = aux_sym_8690.aux_sym_2745 Λ S := fun a S h =>
    aux_sym_8690.ext fun s => (congrArg (fun 𝔟 => AuxNs4727.at 𝔟 Λ f s) h).trans (AuxNs4727.aux_eq_lem_3140 S _)
  refine AuxNs639.aux_lem_250 (fun a b h s => AuxNs4727.aux_le_lem_53 (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans aux_sym_8690.aux_eq_lem_1504) (c.high.imp fun a h => (const a _ h).trans aux_sym_8690.aux_eq_lem_16445)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => aux_sym_8690.ext fun s => congrArg (fun 𝔟 => AuxNs4727.at 𝔟 Λ f s) (h b hb)⟩
def AuxStruct209.auxDef_782 (c : AuxStruct209 M) (Λ : AuxNs1460 K) (f : ℕ) : AuxNs4528 Λ M := (c.aux_lem_16382 Λ f).aux_sym_4638

end aux_sym_10033
end aux_sym_4249
