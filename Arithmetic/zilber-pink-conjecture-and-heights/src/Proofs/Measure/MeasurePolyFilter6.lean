module

public import Proofs.Measure.MeasurePolyMatrixEq20

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] (Λ : AuxNs1460 K) {M : aux_sym_3844.{0} K}

def AuxNs4727.at (𝔟 : AuxNs4727 M) (Λ : AuxNs1460 K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s))
def aux_sym_7087 (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : AuxNs4727 M) (ε : ℝ) : Prop :=
  𝔟.AuxNs586 ∧ ∀ s, AuxStruct315.aux_decl_247 (x s) (𝔟.at Λ f s) ≤ ε
def auxDef_10640 (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, aux_sym_7087 Λ x f 𝔟 ε
def aux_sym_8690 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) : Type := {x : OnePoint K → M.Sub Unit // auxDef_10640 Λ x}

namespace aux_sym_8690
variable {Λ}
instance : PartialOrder (aux_sym_8690 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : aux_sym_8690 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem aux_lem_24039 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (f : ℕ) : auxDef_10640 Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (AuxStruct315.aux_sym_5233 _).trans_le hε.le⟩
def gen (Λ : AuxNs1460 K) (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : aux_sym_8690 Λ M := ⟨_, aux_lem_24039 h f⟩
def aux_sym_332 (x : aux_sym_8690 Λ M) : ℝ := aux_sym_3844.aux_sym_6360 (x.1 OnePoint.infty)
def aux_sym_92 (x : aux_sym_8690 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : AuxNs4727 M) (_ : aux_sym_7087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.aux_sym_92 / Λ.Q f)
def _root_.aux_sym_4249.aux_sym_10033.AuxNs4727.auxDef_6051 (𝔟 : AuxNs4727 M) (Λ : AuxNs1460 K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.aux_sym_281 (aux_sym_439 (Λ.aux_sym_196 f s)) (Λ.Q f • z) / Λ.Q f
end aux_sym_8690
end aux_sym_10033
end aux_sym_4249
