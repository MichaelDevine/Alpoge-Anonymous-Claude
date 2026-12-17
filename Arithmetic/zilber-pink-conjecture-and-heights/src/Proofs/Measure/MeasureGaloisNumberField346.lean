module
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Measure.MeasureZmodDistLe75
public import Proofs.Measure.MeasureZmodPrime178

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs5963.aux_sym_1710 {ω : AuxNs26} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.AuxNs5963 ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ E (w.algHomDef_175 β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.AuxNs5963 ω n a β X x (e + 4 * aux_sym_2300 (τ + τ') T) τ' ε := by
  unfold AuxNs1686.AuxNs5963 at h ⊢
  refine AuxNs26.AuxNs6603.mono ω h le_rfl fun P hP hQ E' h_step_42058 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.aux_sym_345.dist_le_of_zmod_log_lem_10 P ha aux_sym_4153 hE.aux_sym_4795 h_step_42058.aux_sym_4795 (hE.aux_lem_22193 h_step_42058) hτ (hT P hP)
  calc dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P n a E')
      ≤ dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P n a E) + dist (w.aux_sym_345.aux_decl_194 P n a E) (w.aux_sym_345.aux_decl_194 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * aux_sym_2300 (τ + τ') T := add_le_add (hQ E hE) hd

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
