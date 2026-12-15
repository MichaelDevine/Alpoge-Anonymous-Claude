module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Fintype (card)

namespace CoreArithmeticNs2358

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [CoreArithmeticNs62.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, artin_galois_eq_zero_lem_6])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z ha hi, mul_inv_cancel₀ ha0, tensor_liouville_eq_zero_lem_2]
  exact eq_inv_of_mul_eq_one_right h1

end CoreArithmeticNs2358

open CoreArithmeticNs2358 in
theorem core_arithmetic_le_lem_1950 : IsCoreArithmeticEqPred1302 := by
  intro h_step_hyp_24266 G hG _ h_step_hyp_22432 h_exists_hyp_344 E g s γ _ c D τ₀ hc hs hD h_step_hyp_15398 F _ z w hz hz₀
  have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have hτ : card E.τ ≤ G g := hc.1.trans h_le_hyp_13138
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize (G g) E.y f}
  have hfin : S.Finite := (h_step_hyp_22432 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, AlgOfSize (G g) E.y (σ a)) →
      abelianHeightsDef_608 D σ ∈ z.A ∧ (abelianHeightsDef_608 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := h_exists_hyp_344 E (G g) s D σ hτ (hs.trans h_le_hyp_13138) (fun a i => artin_galois_prop_lem_3028 h_le_hyp_13138 (hD a i)) hσ
    exact ⟨hz _ (artin_galois_prop_lem_3028 hle h.1), hz _ (artin_galois_prop_lem_3028 hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (abelianHeightsDef_608 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, h_step_hyp_15398 a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, h_le_hyp_11494, hσ⟩ := h_step_hyp_24266 F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => h_le_hyp_11494 ?_, h_le_hyp_11494, ?_⟩
  · change z.val (abelianHeightsDef_608 D (Subtype.val ∘ σ)) = 0
    rw [h, artin_galois_eq_zero_lem_6]
  intro b f hf matrix_eq_lem_1888
  let f₁ : S := ⟨f, hf, matrix_eq_lem_1888⟩
  have h_det_eq_hyp_6 : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have zmodDef_48 : z.val (coreArithmeticDef_200 D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [coreArithmeticDef_200, h_det_eq_hyp_6, div_eq_mul_inv, artin_galois_mem_lem_24 z hm₁.1 hm₀.2, abs_ne_zero_lem z hm₀.1 hm₀.2 h_le_hyp_11494]
  have hpos : 0 < w (j σ) := w.pos h_le_hyp_11494
  rw [zmodDef_48, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
