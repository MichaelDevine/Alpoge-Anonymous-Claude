module
public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Measure.MeasureIntegralMatrix18

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_142
variable (Z : aux_sym_142)

theorem aux_lem_28390 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392)
    (hx' : x'.AuxNs392) (ϑ : ℝ) : Z.Δ ℓ (aux_sym_10109.aux_sym_352 x x' ϑ) = Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact AuxNs1079.aux_eq_lem_8326 Z hℓ R hx hx' h
  rw [AuxNs1079.aux_eq_lem_12284 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hx hx',
    AuxNs1079.aux_eq_lem_12284 Z.model.aux_sym_234.aux_sym_8186 hx hx',
    AuxNs1079.aux_eq_lem_8326 Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem of_prime_lem_61 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)) : finsetDef_222 aux_sym_1917.AuxNs392 (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.aux_lem_28390 hℓ R hx hx' ϑ).trans ?_
  rw [AuxNs1079.dist_eq_lem_121 Z hx hx', Z.rep.dist_eq_of_finset_lem aux_sym_10855 Z.model hx hx' hc]
theorem of_matrix_prime_lem_4 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 aux_sym_247) (b : κ → ℝ) (hx : ∀ i, (x i).AuxNs392) :
    R.T.aux_sym_332 (R.T.aux_decl_279 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (x i) (b i))) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (Z.F (x i)).step (b i)) := by
  have h := AuxNs1079.aux_eq_lem_10711 Z hℓ R (Z.of_prime_lem_61 hℓ R) v hx b
  simp only [AuxNs1079.auxDef_12970, AuxNs1079.auxDef_13151, zero_add] at h
  rwa [eq_of_matrix_lem_784]

end aux_sym_142

end aux_sym_4249
