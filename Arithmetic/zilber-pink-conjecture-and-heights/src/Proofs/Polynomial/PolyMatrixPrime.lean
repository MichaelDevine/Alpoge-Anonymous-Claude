import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq57
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Polynomial.PolyMatrixDet65
import Proofs.Matrix.MatrixExp
import Proofs.Matrix.MatrixSubringPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix Polynomial
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
open AuxNs5964 (aux_sym_638 aux_lem_31479)
variable {p n : ℕ} {δ : aux_sym_5046 n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (grp : coprimeDef_27) (red : auxDef_6625) (rat : auxDef_14024) (aux_sym_7314 : auxDef_6781) (aux_sym_6291 : finsetCardDef_35) (aux_sym_9570 : auxDef_2518)
include aux_sym_3555 aux_sym_1247 aux_sym_7098 aux_sym_4813 grp red rat aux_sym_7314 aux_sym_6291 aux_sym_9570
theorem aux_lem_33071 (cn : aux_sym_4729.AuxNs6639.AuxNs539) (aux_sym_6407 : aux_sym_4729.AuxNs6639.auxDef_4563) (aux_sym_8571 : auxDef_13442) : coprimeDef_25 :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, aux_sym_5694⟩ := red D C g s
  obtain ⟨aux_sym_10146, -, aux_sym_7017⟩ := rat D C g s
  obtain ⟨aux_sym_10046, -, aux_sym_6291⟩ := aux_sym_6291 D C g s
  obtain ⟨aux_sym_4544, -, fin⟩ := aux_lem_4290 grp red rat aux_sym_7314 D C g s
  obtain ⟨aux_sym_6327, aux_sym_10425, aux_sym_9570⟩ := aux_sym_9570 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + 3 < p) => cn D C p e (by omega) c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 (grp' p e eg (by omega))
    (aux_sym_5694 p e eg (by omega)) (aux_sym_7017 p e eg (by omega)) (aux_sym_6291 p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + aux_sym_10146 + 2 * aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 aux_sym_8407 aux_sym_6691 =>
    aux_sym_6407 D C p e (by omega) _ c1 c2 aux_sym_6327 (aux_sym_8571 D _ s g.aux_sym_7269).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (aux_sym_5694 p e eg (by omega)) aux_sym_10425
      (aux_sym_9570 p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 aux_sym_8407 aux_sym_6691 _ (by omega)⟩
theorem aux_lem_21003 (cn : aux_sym_4729.AuxNs6639.AuxNs539) (aux_sym_6407 : aux_sym_4729.AuxNs6639.auxDef_4012) (aux_sym_8571 : auxDef_13442) : auxDef_3696 :=
  fun r₀ c₁ aux_sym_6612 _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, aux_sym_5694⟩ := red D C g s
  obtain ⟨aux_sym_10146, -, aux_sym_7017⟩ := rat D C g s
  obtain ⟨aux_sym_10046, -, aux_sym_6291⟩ := aux_sym_6291 D C g s
  obtain ⟨aux_sym_4544, -, fin⟩ := aux_lem_4290 grp red rat aux_sym_7314 D C g s
  obtain ⟨aux_sym_6327, aux_sym_10425, aux_sym_9570⟩ := aux_sym_9570 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + 3 < p) => cn D C p e (by omega) c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 (grp' p e eg (by omega))
    (aux_sym_5694 p e eg (by omega)) (aux_sym_7017 p e eg (by omega)) (aux_sym_6291 p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D.n) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun z : ℕ => aux_sym_4729.AuxNs6639.auxDef_222 D.n (aux_sym_4729.AuxNs6639.aux_decl_370 D.n) = z :=
    .intro _ (b := by unfold aux_sym_4729.AuxNs6639.auxDef_222 aux_sym_4729.AuxNs6639.aux_decl_230 aux_sym_4729.AuxNs6639.aux_sym_2291 aux_sym_4729.AuxNs6639.aux_decl_370 aux_sym_4729.AuxNs4390.K; infer_instance) rfl
  exact ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + 3 + (c₁ + (1 + (2 * aux_sym_10046 + aux_sym_4544 + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    aux_sym_6407 D C p e (by omega) _ c2 aux_sym_6327 r₀ c₁ _ (aux_sym_8571 D _ s g.aux_sym_7269).1 (k p e eg (by omega)) (aux_sym_5694 p e eg (by omega)) (aux_sym_9570 p e eg (by omega)) aux_sym_6612
      (hz ▸ Nat.le_add_left _ _)⟩
end aux_sym_6671.aux_sym_4504.aux_sym_8015
