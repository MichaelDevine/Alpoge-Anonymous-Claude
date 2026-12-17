import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEqZero2
import Proofs.MvPolynomial.MvpolyLaurentAlgHomEq
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesMem

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

open AuxNs3344.AuxNs41.MvpolyPowerSeriesNs

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma submodule_eq_of_laurent_lem (hB : AuxNs1996) (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩}
    (hP : laurentCoeffFinsuppDef δ G X) {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (auxDef_10865 δ E)) = ⊤ := by
  let := hD.toField
  exact AuxNs3344.AuxNs41.MvpolyPolyNs14.submodule_eq_of_coeff_sum_lem hB hK hP hE fun c =>
    (AuxNs3344.AuxNs41.MvpolyLaurentNs2.coeff_sum_iff_of_laurent_lem hB hK hP hE c).mp

end Domain

theorem aux_lem_29225 : auxDef_8958 := by
  intro hB hK δ R _ G X hP
  refine ⟨auxDef_10865 δ (fun n => laurentDef_3 hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := of_laurent_ring_hom_lem_6 hB hP φ
  have hE := of_laurent_ring_hom_lem_2 hB hP φ
  simp only [← eq_of_laurent_ring_hom_lem_18 hP φ]
  exact ⟨AuxNs3344.AuxNs41.MvpolyLaurentNs2.coeff_sum_iff_of_laurent_lem hB hK hP' hE,
    AuxNs3344.AuxNs41.MvpolyPowerSeriesNs5.coeff_eq_zero_of_laurent_lem_12 hB hK hP' hE, submodule_eq_of_laurent_lem hB hK hP' hE⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513
