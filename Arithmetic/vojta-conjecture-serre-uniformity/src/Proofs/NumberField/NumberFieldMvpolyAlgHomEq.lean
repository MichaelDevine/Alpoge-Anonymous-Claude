import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.NumberField.NumberFieldMvpolyPolyLe13
import Proofs.NumberField.NumberFieldPlacePolyEq2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_4157 (ht)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910 (aux_le_lem_2123 aux_sym_582 aux_le_lem_8986 aux_le_lem_10141 aux_lem_7501
  of_mvpoly_lem_436 aux_sym_6339)
open Fintype (card)

namespace AuxNs1612

theorem alg_hom_eq_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [AuxNs3019.alg_hom_eq_of_number_field_lem_2]

theorem alg_hom_of_mvpoly_lem_7 {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.AuxNs91 ρ c e) : 𝒮.AuxNs91 ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem aux_le_lem_5544 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := aux_le_lem_8986 h g m r s hs ha
  have h_step_2695 : G g ≤ G (G g) := aux_sym_582 h.1 1 (G g)
  have h_step_47354 : g ≤ G g := aux_sym_582 h.1 1 g
  have aux_sym_4939 : 1 ≤ G g := by have := aux_le_lem_2123 h.1 g; omega
  set M := G (G (G g))
  set aux_sym_5370 := AuxNs333.auxDef_6344 M M
  set N := aux_sym_5370 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ aux_sym_5370 := Nat.one_le_pow _ _ (by omega)
  have h_step_32709 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ aux_sym_5370 ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have aux_sym_1206 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (aux_sym_5370 ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (aux_sym_5370 ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have h_step_10424 : aux_sym_5370 ^ 3 ≤ K := by
    have aux_sym_10106 : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc aux_sym_5370 ^ 3 ≤ (N + 2) ^ 6 * aux_sym_5370 ^ 3 := Nat.le_mul_of_pos_left _ aux_sym_10106
      _ ≤ (N + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K aux_sym_4939) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have aux_sym_5406 : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * aux_sym_5370 ^ M ≤ G g * K := Nat.mul_le_mul h_step_47354 (by simp only [N] at aux_sym_1206; omega)
    _ ≤ 2 ^ G' g := hKG

end AuxNs1612

open AuxNs1612

theorem aux_lem_17371 : AuxNs1612 := by
  intro _ hT hS a G G' aux_sym_5024 h_step_18235 h_step_18403 h_step_20369 F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha h_step_40194 aux_sym_1515 hreg aux_sym_8282
  have hG : ∀ b, b + 2 ≤ G b := aux_le_lem_2123 aux_sym_5024.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_step_6674 : 𝒮.AuxNs32 ρ (G g) := of_mvpoly_lem_436 𝒮 ρ h1 h_step_40194
  obtain ⟨κ, _, V', h_step_7843, hV'⟩ := h_step_20369 γ σ s r g 𝒮 ρ e ha' h_step_40194
  obtain ⟨ι, κ₂, _, _, Y, hι, h_step_5484, hY⟩ := h_step_18403 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl h_step_6674
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_step_23577 : card (γ ⊕ Bool) ≤ m := by
    have := h_step_40194.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_step_23577 (hι.trans h3)
    (fun i => AuxNs3435.aux_sym_6714 (h2.trans h3) (h_step_7843 i))
    (fun i => AuxNs3435.aux_sym_10023 (AuxNs3435.aux_sym_6714 h3 (h_step_5484 i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_30317, h_step_50177⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_41793, hw⟩ := h_step_18235 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' h_step_40194 hvalid h_step_30317 (by rw [h_step_50177]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_step_41793 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with h_step_7631
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨alg_hom_of_mvpoly_lem_7 𝒮 ρ c e F aux_sym_1515, hreg, aux_sym_8282⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_step_36500 | ⟨h_step_6636, h_step_35791⟩
  · left
    refine aux_lem_7501 (aux_le_lem_10141 aux_sym_5024 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_step_36500
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_step_2799 : AuxNs333.mvpolyAevalDef_79 Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨h_step_6636, fun i => ?_⟩
    have := h_step_35791 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, aux_sym_4653, aux_sym_8921, h_step_9043, h_step_40408⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => AuxNs3435.aux_sym_6714 h3 (h_step_5484 i)) h_step_2799
  have h_step_34580 : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, h_step_41793, hw, hzy, h_step_31961⟩ := (hY E (algebraMap ℚ E ∘ c)).2 aux_sym_4653 (by rw [← h_step_34580]; exact h_step_40408)
  obtain ⟨hb1, hb2, h_step_52102, h_step_34045⟩ := aux_le_lem_5544 aux_sym_5024 g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image aux_sym_4653, z, q, t₀, h_step_41793, hw, ?_, ?_, h_step_52102, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using h_step_31961 b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF aux_sym_8921) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, alg_hom_eq_of_number_field_lem_7]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)
      linarith
    have h_step_20152 : ((AuxNs333.auxDef_6344 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast h_step_34045
    calc ht (aux_sym_4653 l) ≤ (AuxNs333.auxDef_6344 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast h_step_9043 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right h_step_20152 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end aux_sym_5167.V.AuxNs1303
