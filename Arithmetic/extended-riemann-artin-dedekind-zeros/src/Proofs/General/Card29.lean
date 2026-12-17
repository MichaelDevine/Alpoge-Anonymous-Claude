module

public import Proofs.Scheme.MeasureSchemeGalois2
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem of_card_lem_76 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : AuxNs2909 Z' := by
  choose g hg using aux_sym_5944.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact AuxNs2796.aux_lem_29502 aux_sym_5944 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
