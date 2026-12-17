import Proofs.General.AuxLemmas742
import Proofs.NumberField.NumberFieldLogCoeff
import Proofs.NumberField.NumberFieldMvpolyRingHom11
import Proofs.General.AuxEqLemmas15

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962
open V.aux_sym_7037

theorem aux_lem_16310 : computableDef_87 := by
  have good : aux_sym_8606 (nestedBound_2 22) := by
    rw [aux_eq_lem_10154 21, aux_eq_lem_10154 20]
    exact Cone.aux_lem_10134.aux_sym_1727.aux_sym_1727
  rw [computableDef_87, aux_eq_lem_10154 22]
  exact ⟨aux_sym_1529 _ pointHeightDiagonal.1, fun _ _ three le =>
    AuxNs1513.aux_lem_22855 AuxNs1513.aux_lem_220.2.2.1 good pointHeightDiagonal.2 three le⟩

theorem aux_lem_10840 : auxDef_9408 := AuxNs1513.aux_lem_10861 aux_lem_16310.2

theorem exp_lem_26 (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    mvpolyFinsetCoeffDef_8 δ (1 / (s + 1)) (Real.exp (nestedBound_2 23 s)) :=
  exp_lem_30 three (by omega) (by positivity) (aux_lem_16310.2 s δ three le)

theorem aux_sym_1929 : numberFieldDef_54 := AuxNs1513.aux_lem_220.2.2.2.2

theorem place_log_of_number_field_lem_8 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : IsPointedCurve2 g A) : auxDef_7252 g A ((1 + 1 / (s + 1)) *
      (primeSum_2 {w : FinitePlace F | ¬ AuxNs919 g A w.1} + Real.log |(discr F : ℝ)|) + nestedBound_2 22 s) := by
  have fin := aux_sym_1929 F g A pos hA
  have h := pointHeightDiagonal.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun aux_sym_8494 => hw (fin.mem_toFinset.2 aux_sym_8494)
  rwa [fin.coe_toFinset] at h

end aux_sym_5167.aux_sym_7962
