import Proofs.ArtinGalois.ArtinGaloisNs1736AbsStruct18
import Proofs.AbelianHeights.ArtinGaloisNs1736AbelianHeights818
import Proofs.ArtinGalois.CoreArithmeticNs2522IdealNormIff

namespace ArtinGaloisNs1736

open NumberField IntermediateField SchemesCurvesGaloisNs4 CoreArithmeticNs2522

theorem core_arithmetic_iff_lem_972 {K : Ground} [NumberField K] {A : AbelianVariety K} {b : ℕ} {δ : 𝓞 K} :
    A.AbsStruct18 b δ ↔ CoreArithmeticNs2522.AbsStruct18 b (δ : K) A.abelianHeightsDef_818 :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => core_arithmetic_iff_lem_70.1 (h ((ideal_norm_iff_lem E δ).1 u)), fun h u =>
    (SchemesCurvesNs36.core_arithmetic_eq_lem_4310 w).elim fun E => core_arithmetic_iff_lem_70.2 (h ⟨E.p, E.e, E.above⟩ ((ideal_norm_iff_lem _ δ).2 u))⟩)

theorem artin_galois_iff_lem_196 {L b} (h : IsFinrankExistsPred130 L b) : IsArtinGaloisPropPred72 L b := by
  intro α _ δ d o
  have e {x} {A : AbelianVariety ℚ⟮α⟯} : CoreArithmeticNs3336 x A ↔ CoreArithmeticNs2522.CoreArithmeticNs3336 x A.abelianHeightsDef_818 :=
    and_congr_right' (and_congr_right' core_arithmetic_iff_lem_938)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : Algebraic2) = 2 * ((δ : ℚ⟮α⟯) : Algebraic2) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨IsAbelianHeightsIffPred16 A, core_arithmetic_iff_lem_972.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (core_arithmetic_iff_lem_972.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem artin_galois_eq_lem_2432 : IsComputableExistsPred152 := fun c => (CoreArithmeticNs2522.artin_galois_eq_lem_2432 c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, artin_galois_iff_lem_196 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => artin_galois_iff_lem_196 (h.2 b)⟩

end ArtinGaloisNs1736
