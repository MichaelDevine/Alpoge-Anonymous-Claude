module
public import Proofs.Matrix.MatrixIdealRingHomDefs
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureIntegralEventuallyLe

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace aux_sym_9833.Field.aux_sym_5890
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

@[simp] theorem aux_sym_4084 (y : M.F) (a : ℝ) : (Z.auxDef_6224 y).step a = Z.red (y.step a) :=
  aux_sym_6440.aux_sym_824 _ _ _ y a

theorem aux_eq_lem_3563 (y : M.F) : (Z.auxDef_6224 y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (Z.auxDef_6224 y) = aux_sym_2804 y := by
  have hn : aux_sym_2804 (Z.auxDef_6224 y) = aux_sym_2804 y :=
    (aux_sym_6440.aux_le_lem_396 (Z.red (κ := Unit)) (fun S => Z.aux_sym_9838 S) Z.aux_sym_8649 y y).2
  refine ⟨?_, hn⟩
  have hip : aux_sym_6129 (Z.auxDef_6224 y) (Z.auxDef_6224 y) ≤ aux_sym_6129 y y := by
    unfold aux_sym_6129
    rw [dist_self, dist_self, hn]
  have hl : aux_sym_6440.aux_decl_825 (Z.auxDef_6224 y) (Z.auxDef_6224 y) = aux_sym_6440.aux_decl_825 y y :=
    aux_sym_6440.AuxNs820.aux_eq_lem_3696 (Z.red (κ := Unit)) (fun S => Z.aux_sym_9838 S) Z.aux_sym_8649 hip
  simp only [aux_sym_6440.aux_sym_181, aux_sym_6440.aux_decl_3, hl]

theorem aux_le_lem_2150 (x y : M.F) : aux_sym_6129 x y ≤ aux_sym_6129 (Z.auxDef_6224 x) (Z.auxDef_6224 y) :=
  (aux_sym_6440.aux_le_lem_396 (Z.red (κ := Unit)) (fun S => Z.aux_sym_9838 S) Z.aux_sym_8649 x y).1

theorem dist_le_lem_162 (y y' : M.F) : dist (Z.auxDef_6224 y) (Z.auxDef_6224 y') ≤ dist y y' := by
  have h := (aux_sym_6440.aux_lem_22837 (Z.red (κ := Unit)) (fun S => Z.aux_sym_9838 S) Z.aux_sym_8649).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end aux_sym_9833.Field.aux_sym_5890
