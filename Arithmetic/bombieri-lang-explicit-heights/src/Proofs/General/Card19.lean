module
public import Proofs.NumberField.NumberFieldDerivationAlgHom
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix117

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open Fintype (card)

namespace AuxNs4010

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, he⟩

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  simp only [AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  simp only [AuxStruct13.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [AuxStruct13.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, aux_sym_290])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← aux_lem_585 z ha hi, mul_inv_cancel₀ ha0, aux_lem_319]
  exact eq_inv_of_mul_eq_one_right h1

end AuxNs4010

open AuxNs4010 in
theorem aux_lem_9235 : auxDef_6121 := by
  intro h_step_21497 G hG _ h_step_19832 h_step_42791 E g s γ _ c D τ₀ hc hs hD h_step_13602 F _ z w hz hz₀
  have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
  have hτ : card E.τ ≤ G g := hc.1.trans h_step_47354
  let S : Set E.K := {f | f ∈ gen c ∧ aux_sym_9536 (G g) E.y f}
  have hfin : S.Finite := (h_step_19832 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, aux_sym_9536 (G g) E.y (σ a)) →
      aux_sym_7846 D σ ∈ z.A ∧ (aux_sym_7846 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := h_step_42791 E (G g) s D σ hτ (hs.trans h_step_47354) (fun a i => aux_sym_10705 h_step_47354 (hD a i)) hσ
    exact ⟨hz _ (aux_sym_10705 hle h.1), hz _ (aux_sym_10705 hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (aux_sym_7846 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, h_step_13602 a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, h_step_41279, hσ⟩ := h_step_21497 F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => h_step_41279 ?_, h_step_41279, ?_⟩
  · change z.val (aux_sym_7846 D (Subtype.val ∘ σ)) = 0
    rw [h, aux_sym_290]
  intro b f hf aux_sym_6822
  let f₁ : S := ⟨f, hf, aux_sym_6822⟩
  have h_step_28212 : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have aux_sym_1515 : z.val (derivationDef_7 D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [derivationDef_7, h_step_28212, div_eq_mul_inv, aux_lem_585 z hm₁.1 hm₀.2, aux_sym_63 z hm₀.1 hm₀.2 h_step_41279]
  have hpos : 0 < w (j σ) := w.pos h_step_41279
  rw [aux_sym_1515, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
