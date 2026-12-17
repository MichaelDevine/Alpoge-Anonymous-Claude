module
public import Proofs.NumberField.NumberFieldPlaceDerivation3
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field

private theorem aux_le_lem_3525 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

private theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : aux_sym_5167.V.mvpolyDef_257 e r t) : aux_sym_5167.V.mvpolyDef_257 e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace AuxStruct121
variable (X : AuxStruct121)

private theorem aux_sym_7553 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.AuxNs32 g) : X.AuxNs32 g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => aux_sym_10705 h (h1 j), fun l => aux_sym_10705 h (h2 l),
    fun i => aux_sym_10705 h (h3 i)⟩

private theorem aux_sym_6680 {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (aux_sym_5952 : 0 ≤ J) (hX : X.aux_sym_7257 g J) : X.aux_sym_7257 g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) aux_sym_5952
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem aux_sym_1680 {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.AuxNs296 N J) : X.AuxNs296 N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (aux_le_lem_3525 _)).trans (hX.2 k)

private theorem aux_lem_14454 {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.AuxNs995 e r) : X.AuxNs995 e' r' :=
  hX.imp (aux_lem_7501 he) (aux_lem_22205 he hr)

end AuxStruct121

theorem aux_sym_3526 : auxDef_9063 := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, h_step_3968, g', hg', h_step_26619, h_step_20195⟩
  have aux_sym_5952 : 0 ≤ J := (Nat.cast_nonneg _).trans h_step_26619.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.aux_sym_3857 le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.aux_sym_266 (hG.aux_sym_582 k g') h₁
    exact ((hG.aux_le_lem_6 hs).trans (hG.aux_sym_3857 (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.aux_le_lem_6 hg₁).trans (hG.aux_sym_3857 (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.aux_sym_7553 hg hsize, X.aux_sym_6680 hg aux_sym_5952 h_step_3968, g' + g₁, by omega, X.aux_sym_1680 h₂ h_step_26619,
    fun hx => h_step_20195 (X.aux_lem_14454 h₃ h₄ hx)⟩
