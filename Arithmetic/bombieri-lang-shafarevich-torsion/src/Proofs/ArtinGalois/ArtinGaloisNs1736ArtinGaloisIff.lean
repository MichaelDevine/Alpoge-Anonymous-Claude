import Proofs.ArtinGalois.ArtinGaloisNs1736CoreArithmeticIff
import Proofs.ArtinGalois.ArtinGaloisNs1736ArtinGaloisPred104
import Proofs.ArtinGalois.CoreArithmeticNs2522NormIff38

namespace ArtinGaloisNs1736

open NumberField IntermediateField SchemesCurvesGaloisNs4 CoreArithmeticNs2522

theorem artin_galois_iff_lem_664 {L b} (h : IsFinrankExistsPred182 L b) : IsArtinGaloisPropPred104 L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : CoreArithmeticNs3336 x A ↔ CoreArithmeticNs2522.CoreArithmeticNs3336 x A.abelianHeightsDef_818 :=
    and_congr_right' (and_congr_right' core_arithmetic_iff_lem_938)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨IsAbelianHeightsIffPred16 A, core_arithmetic_iff_lem_972.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (core_arithmetic_iff_lem_972.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem artin_galois_eq_lem_1830 : IsComputableExistsPred92 := ⟨CoreArithmeticNs2522.artin_galois_eq_lem_1830.1, fun c =>
  (CoreArithmeticNs2522.artin_galois_eq_lem_1830.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, artin_galois_iff_lem_664 h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => artin_galois_iff_lem_664 (h.2 b)⟩⟩

end ArtinGaloisNs1736
