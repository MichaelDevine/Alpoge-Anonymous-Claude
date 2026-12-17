import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs4176

private theorem aux_lem_26631 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → auxDef_263) (p : ℝ) :
    aux_sym_10349 (auxDef_1178 1 (Z ∘ Prod.map f id)) (aux_sym_387 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, auxDef_1178 1 (Z ∘ Prod.map f id) x ω ≠ aux_sym_387 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [auxDef_1178, aux_sym_387, aux_sym_1256.aux_iff_lem_827.mpr (one_mem _)]
    rfl
  simp only [aux_sym_10349, Nat.cast_zero, zero_mul]
  exact (aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 h).le

end AuxNs4176

theorem aux_lem_21672 : auxDef_2443 := by
  intro aux_sym_4862 aux_sym_7429 aux_sym_9045 aux_sym_9893 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c aux_sym_5944 hf hint hab
    aux_sym_6647 hrep
  have hrows := (aux_sym_9893 K).1 σ
  have hsub : K.aux_sym_8586 Z (K.aux_sym_6674 σ ∘ f) b y e i c := by
    have h := (aux_sym_9045 K hK (Z ∘ Prod.map f id) (K.aux_sym_6674 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.aux_sym_6674 σ ∘ f) 1 b y e i 0 c (fun _ => aux_sym_5944 _) (AuxNs4176.aux_lem_26631 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (aux_sym_4862 K.S).mono hsub.2 le_rfl fun P hP h_step_10557 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((aux_sym_7429 K.S P (K.aux_sym_6674 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab aux_sym_6647).2]
  exact h_step_10557.2 E hE

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
