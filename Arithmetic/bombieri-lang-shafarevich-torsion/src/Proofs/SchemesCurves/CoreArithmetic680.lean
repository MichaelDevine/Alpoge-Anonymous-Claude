import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.SchemesCurves.Ext
import Proofs.ArtinGalois.DualArtinGaloisPred154
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart24
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open Arithmetic2.AbelianHeights.AbelianVariety (sectionValue) in
theorem CanonicalHeights.P.coreArithmeticDef_680 (top : Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (mem : Arithmetic2.AbelianHeights.Dual.AllVarietiesOccurInFamilies) : CanonicalHeights.IsAbelianHeightsExistsPred90 := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (CoreArithmeticNs2522.core_arithmetic_eq_lem_4054 K X).1
  obtain ⟨H, R, -, -, h⟩ := CoreArithmeticNs2522.core_arithmetic_eq_lem_17226 (.inr top) (Module.finrank ℚ K + SchemesCurvesGaloisNs4.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.ratio_self, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (SchemesCurvesNs780.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : sectionValue (toMul P).left _ s = sectionValue (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold sectionValue at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
