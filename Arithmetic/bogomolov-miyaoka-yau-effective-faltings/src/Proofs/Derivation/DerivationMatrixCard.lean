module
public import Proofs.NumberField.NumberFieldDerivationAlgHom
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs3001

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, aux_sym_1515⟩ := hx
  exact ⟨H, hH, ⟨aux_sym_8921.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, aux_sym_1515⟩

theorem aux_lem_29049 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (E : AuxNs1828) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, aux_sym_9536 g E.y (D (E.y i))) (hx : aux_sym_9536 g E.y x) :
    aux_sym_9536 (G (G g)) E.y (D x / x) := by
  obtain ⟨h_step_22263, -, -, -, -, -, -, h_step_3627, -⟩ := hL
  have h_step_14152 : aux_sym_9536 (G g) E.y (D x) := h_step_3627 E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : aux_sym_9536 (G g) E.y x⁻¹ := (h_step_22263 E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_step_22263 E (G g) _ _ h_step_14152 hinv).2.1

end AuxNs3001

theorem aux_lem_33295 : auxDef_6089 := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, aux_sym_9536 (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => AuxNs3001.aux_lem_29049 hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.aux_sym_582 2 g)
  have aux_sym_6395 : aux_sym_9536 (G^[3] g) E.y (aux_sym_7846 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨AuxNs3001.aux_sym_10705 (hG.aux_sym_117 _).le aux_sym_6395, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ aux_sym_6395 aux_sym_6395).2.2.2.1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
