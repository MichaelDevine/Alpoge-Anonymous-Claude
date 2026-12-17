import Proofs.NumberField.NumberFieldPlaceMvpoly22
import Proofs.WittVector.WittNumberFieldMvpolyLe2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs1132 (of_witt_mvpoly_lem_23 aux_sym_6714)
open Fintype (card)

namespace AuxNs917

theorem of_number_field_mvpoly_lem_19 (hL : numberFieldDef_42) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : NumberFieldMvpolyStruct den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (aux_sym_5952 : 0 ≤ J) : NumberFieldMvpolyStruct den num k' B' ρ J c z τ M where
  aux_sym_7170 := ((hL F).2 B').2.2 B hB |>.trans h.aux_sym_7170
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  aux_sym_3930 := h.aux_sym_3930
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) aux_sym_5952)⟩

end AuxNs917

open AuxNs917 in
theorem aux_lem_3748 : AuxNs917 := by
  intro hL G G' hG aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have aux_sym_8921 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_step_13311 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, aux_sym_3163⟩ := aux_sym_4487 n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', h_step_19626, hk'⟩ := aux_sym_3163 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (aux_sym_6714 hden hgg) (fun l => aux_sym_6714 (hnum l) hgg) hr'
  have h_step_22640 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_step_2695 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have aux_sym_6640 : k ≤ G^[0] g := by simp; omega
    have h_step_9480 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.aux_sym_266 hn1 h0
    have aux_sym_4050 : t ≤ G^[2] g := ht.trans (hG.1.aux_le_lem_6 hng)
    have aux_sym_7550 : k * t ≤ G^[3] g := hG.1.aux_sym_351 (hG.1.up aux_sym_6640 (by norm_num)) aux_sym_4050
    have aux_sym_3753 : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have h_step_13465 : k * t + 1 ≤ G^[4] g := hG.1.aux_sym_266 aux_sym_7550 aux_sym_3753
    have h_step_47245 : a ≤ G^[5] g := hG.1.aux_sym_351 (hG.1.up aux_sym_6640 (by norm_num)) h_step_13465
    have h_step_39682 : n + g + k ≤ G^[2] g := hG.1.aux_sym_266 (hG.1.up hng (by norm_num)) (hG.1.up aux_sym_6640 (by norm_num))
    have h_step_10244 : n + g + k + κ ≤ G^[3] g := hG.1.aux_sym_266 h_step_39682 (hG.1.up h_step_9480 (by norm_num))
    have h_step_5128 : n + g + k + κ + a ≤ G^[6] g := hG.1.aux_sym_266 (hG.1.up h_step_10244 (by norm_num)) h_step_47245
    have h_step_22058 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.aux_le_lem_6 h_step_5128
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.aux_le_lem_2123 g; omega) (by norm_num)
    have h_step_30231 : 2 * a ≤ G^[6] g := hG.1.aux_sym_351 htwo h_step_47245
    have h_step_35050 : g + 2 * a ≤ G^[7] g := hG.1.aux_sym_266 (hG.1.up h0 (by norm_num)) h_step_30231
    have h_step_32644 : g' ≤ G^[8] g := hG.1.aux_sym_266 h_step_35050 h_step_22058
    exact hG.le (hG.1.aux_le_lem_6 h_step_32644) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_2695) h_step_22640.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm aux_sym_9871 => ?_⟩
  have aux_sym_5952 : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.aux_sym_7170)) h_step_22640.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (aux_le_lem_8466 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_step_7688 F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (of_number_field_mvpoly_lem_19 hL hP (le_max_left _ _) h_step_2695 aux_sym_5952.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_step_41104 h_step_33510
    exact of_witt_mvpoly_lem_23 (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (aux_sym_8921 _ _) (fun l => h_step_13311 l _ _) h_step_33510 hτ
      (aux_sym_9871 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104)) (le_max_right _ _)

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
