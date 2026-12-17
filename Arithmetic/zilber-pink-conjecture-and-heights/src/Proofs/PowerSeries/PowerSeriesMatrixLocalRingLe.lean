import Proofs.Polynomial.PolyPowerSeriesMatrixEq10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing PowerSeries
variable {Λ : AuxStruct24 l}
theorem aux_le_lem_6480 (reg : idealDef_77) (σ : Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    aux_sym_8465 H k ∧ AuxNs1249 H k ∧ ∀ Λ, powerSeriesIdealSubringDef H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.aux_le_lem_2507
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (aux_sym_10.subring_lem (aux_sym_10.aux_lem_14268 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k)
include γ δ
variable [IsAlgClosed k] (aux_sym_5923 : powerSeriesIdealSubringDef H k Λ)
include aux_sym_5923
omit γ δ aux_sym_5923
end aux_sym_6671.aux_sym_5566
