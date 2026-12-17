module
public import Proofs.NumberField.NumberFieldPlacePoly27

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma aux_lem_23173 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : AuxNs235 N' T) (hN : N ≤ N') : AuxNs235 N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma of_number_field_lem_76 {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : numberFieldDef_32 z x v E)
    (hE : E ≤ E') : numberFieldDef_32 z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma aux_lem_28468 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : cardDef_46 N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    cardDef_46 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (aux_lem_23173 hD (hN g))
  exact ⟨p, hp, of_number_field_lem_76 hs (by linarith [he g F hQ])⟩

theorem aux_lem_16447 {G G' : ℕ → ℕ} (h : auxDef_1089 G) (hG : ∀ b, G b ≤ G' b) : auxDef_1089 G' := by
  refine aux_lem_28468 h hG fun g F _ _ _ => ?_
  have hL := log_le_lem_384 F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem aux_lem_27717 {G G' : ℕ → ℕ} (h : auxDef_8823 G) (hG : ∀ b, G b ≤ G' b) :
    auxDef_8823 G' := by
  refine aux_lem_28468 h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end AuxNs3019.Integral
