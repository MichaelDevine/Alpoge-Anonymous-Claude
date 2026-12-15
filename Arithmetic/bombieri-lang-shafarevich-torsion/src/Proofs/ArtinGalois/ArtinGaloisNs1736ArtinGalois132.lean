import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart3
import Proofs.ArtinGalois.ArtinGaloisNs1736ArtinGaloisPred108
import Proofs.ArtinGalois.ArtinGaloisNs1736ArtinGaloisIff

namespace ArtinGaloisNs1736

open CategoryTheory NumberField IntermediateField SchemesCurvesGaloisNs4 CoreArithmeticNs2522

theorem artin_galois_prop_lem_132 {K : Ground} {A B : AbelianVariety K} (f : A.toGrp ≅ B.toGrp) :
    Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818 :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem artin_galois_iff_lem_842 {L b} (h : IsFinrankNeZeroPred18 L b) : IsArtinGaloisPropPred108 L b := by
  refine ⟨artin_galois_iff_lem_664 h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : CoreArithmeticNs3336 x A ↔ CoreArithmeticNs2522.CoreArithmeticNs3336 x A.abelianHeightsDef_818 :=
    and_congr_right' (and_congr_right' core_arithmetic_iff_lem_938)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (artin_galois_prop_lem_132 f)⟩

theorem artin_galois_eq_lem_6260 (h : CoreArithmeticNs2522.IsComputableExistsPred196) : IsComputableExistsPred196 := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, artin_galois_iff_lem_842 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => artin_galois_iff_lem_842 (h.2 b)⟩

end ArtinGaloisNs1736
