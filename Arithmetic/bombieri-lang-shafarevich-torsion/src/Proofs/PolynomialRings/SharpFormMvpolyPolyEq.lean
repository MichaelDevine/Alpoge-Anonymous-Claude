import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.AbelianHeights.AbelianHeightsNs502AbelianHeightsLe
import Proofs.WittSubspace.CorollariesInfPlaceProd

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open AbcStatement (ht)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502 (witt_subspace_le_lem_236 core_arithmetic_le_lem_262 abelian_heights_le_lem_1000 abelian_heights_le_lem_1128 abelian_heights_prop_lem_178
  abelian_heights_prop_of_mvpoly_poly_lem_98 log_height_le_lem_88)
open Fintype (card)

namespace PolynomialRingsNs520

theorem mvpoly_poly_eq_lem_1732 (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [Corollaries.witt_subspace_eq_lem_1570]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_860 {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.CoreArithmeticModelNs ρ c e) : 𝒮.CoreArithmeticModelNs ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem polynomial_rings_le_lem_1022 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := abelian_heights_le_lem_1000 h g m r s hs ha
  have h_le_hyp_724 : G g ≤ G (G g) := core_arithmetic_le_lem_262 h.1 1 (G g)
  have h_le_hyp_13138 : g ≤ G g := core_arithmetic_le_lem_262 h.1 1 g
  have val_fld_2938 : 1 ≤ G g := by have := witt_subspace_le_lem_236 h.1 g; omega
  set M := G (G (G g))
  set coreArithmeticDef_1410 := PolynomialRingsNs86.matrixLinearDef_702 M M
  set N := coreArithmeticDef_1410 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ coreArithmeticDef_1410 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_9180 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have val_fld_532 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have h_le_hyp_2834 : coreArithmeticDef_1410 ^ 3 ≤ K := by
    have core_arithmetic_eq_lem_23628 : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc coreArithmeticDef_1410 ^ 3 ≤ (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 := Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_23628
      _ ≤ (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K val_fld_2938) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have deriv_coeff_nat_deg_le_lem_6 : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * coreArithmeticDef_1410 ^ M ≤ G g * K := Nat.mul_le_mul h_le_hyp_13138 (by simp only [N] at val_fld_532; omega)
    _ ≤ 2 ^ G' g := hKG

end PolynomialRingsNs520

open PolynomialRingsNs520

theorem polynomial_rings_le_lem_1018 : PolynomialRingsNs520 := by
  intro _ hT hS a G G' core_arithmetic_exists_lem_630 h_eq_hyp_3202 h_step_hyp_20798 h_le_hyp_5670 F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha h_step_hyp_45532 zmodDef_48 hreg matrix_linear_eq_lem_10524
  have hG : ∀ b, b + 2 ≤ G b := witt_subspace_le_lem_236 core_arithmetic_exists_lem_630.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_step_hyp_7606 : 𝒮.PolynomialRingsNs10 ρ (G g) := abelian_heights_prop_of_mvpoly_poly_lem_98 𝒮 ρ h1 h_step_hyp_45532
  obtain ⟨κ, _, V', h_step_hyp_8916, hV'⟩ := h_le_hyp_5670 γ σ s r g 𝒮 ρ e ha' h_step_hyp_45532
  obtain ⟨ι, κ₂, _, _, Y, hι, h_le_hyp_1480, hY⟩ := h_step_hyp_20798 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl h_step_hyp_7606
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_step_hyp_26646 : card (γ ⊕ Bool) ≤ m := by
    have := h_step_hyp_45532.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_step_hyp_26646 (hι.trans h3)
    (fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (h2.trans h3) (h_step_hyp_8916 i))
    (fun i => CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h3 (h_le_hyp_1480 i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_hyp_34394, h_le_hyp_13870⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_hyp_47282, hw⟩ := h_eq_hyp_3202 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' h_step_hyp_45532 hvalid h_step_hyp_34394 (by rw [h_le_hyp_13870]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_step_hyp_47282 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with h_step_hyp_8686
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨polynomial_rings_prop_of_mvpoly_poly_lem_860 𝒮 ρ c e F zmodDef_48, hreg, matrix_linear_eq_lem_10524⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_step_hyp_41356 | ⟨h_step_hyp_7570, h_mem_hyp_2760⟩
  · left
    refine abelian_heights_prop_lem_178 (abelian_heights_le_lem_1128 core_arithmetic_exists_lem_630 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_step_hyp_41356
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_exists_hyp_20 : PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨h_step_hyp_7570, fun i => ?_⟩
    have := h_mem_hyp_2760 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, norm_le_lem_508, IsPolyCoeffNatDegLePred6, h_step_hyp_10274, h_submodule_mem_hyp_62⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h3 (h_le_hyp_1480 i)) h_exists_hyp_20
  have h_step_hyp_39136 : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, h_step_hyp_47282, hw, hzy, h_step_hyp_36240⟩ := (hY E (algebraMap ℚ E ∘ c)).2 norm_le_lem_508 (by rw [← h_step_hyp_39136]; exact h_submodule_mem_hyp_62)
  obtain ⟨hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566⟩ := polynomial_rings_le_lem_1022 core_arithmetic_exists_lem_630 g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image norm_le_lem_508, z, q, t₀, h_step_hyp_47282, hw, ?_, ?_, h_mem_hyp_4052, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using h_step_hyp_36240 b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF IsPolyCoeffNatDegLePred6) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, mvpoly_poly_eq_lem_1732]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)
      linarith
    have h_le_hyp_5608 : ((PolynomialRingsNs86.matrixLinearDef_702 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_38566
    calc ht (norm_le_lem_508 l) ≤ (PolynomialRingsNs86.matrixLinearDef_702 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast h_step_hyp_10274 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right h_le_hyp_5608 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end Arithmetic2.V.SharpForm
