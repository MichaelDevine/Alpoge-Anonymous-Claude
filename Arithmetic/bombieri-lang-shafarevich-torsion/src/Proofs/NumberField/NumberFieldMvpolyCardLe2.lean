import Proofs.NumberField.NumberFieldPlaceMvpoly24
import Proofs.NumberField.NumberFieldMvpolyCard4

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open Fintype (card)

namespace AuxNs3315

theorem aux_le_lem_7960 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem aux_le_lem_2214 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := aux_le_lem_7960 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem aux_le_lem_5049 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end AuxNs3315

open AuxNs3315 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs1132 in
theorem aux_lem_6527 : AuxNs3315 := by
  intro hL a G G' aux_sym_5024 aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := aux_sym_5024.1
  have hmono := hG.1
  have aux_sym_8921 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_step_13311 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_12634⟩ := aux_sym_4487 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_step_19626, hk'⟩ := h_step_12634 k κ A
  set aux_sym_7356 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ aux_sym_7356 := by omega
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') A A κ E aux_sym_7356 Q r hσ hn hsize
    (aux_sym_6714 hden (by omega)) (fun l => aux_sym_6714 (hnum l) (by omega)) hr
  have h1 := aux_le_lem_2214 hG g
  have h2 := aux_le_lem_2214 hG (G g)
  have h3 := aux_le_lem_2214 hG (G (G g))
  have h4 := aux_le_lem_2214 hG (G (G (G g)))
  have h5 := aux_le_lem_2214 hG (G (G (G (G g))))
  have aux_sym_10106 := aux_le_lem_2214 hG (G (G (G (G (G g)))))
  have h7 := aux_le_lem_2214 hG (G (G (G (G (G (G g))))))
  have h_step_21241 := aux_le_lem_2214 hG (G (G (G (G (G (G (G g)))))))
  have h_step_256 := aux_le_lem_2214 hG (G (G (G (G (G (G (G (G g))))))))
  have aux_sym_4050 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have aux_sym_5044 : A ≤ G (G (G g)) := (aux_le_lem_5049 (by omega) aux_sym_4050).trans (aux_le_lem_7960 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_step_9849 : E + k' ≤ G (G (G (G (G g)))) := h_step_19626.trans (hmono hsum)
  have h_step_14182 : aux_sym_7356 ≤ G (G (G (G (G (G g))))) := by omega
  have aux_sym_7004 : G aux_sym_7356 ≤ G' g := by
    refine (hmono h_step_14182).trans (le_trans ?_ (aux_sym_5024.2 g))
    have aux_sym_1340 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [aux_sym_1340]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G aux_sym_7356 := by positivity
  have h_step_22640 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) aux_sym_7004) h_step_22640.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm aux_sym_9871
  have aux_sym_5952 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.aux_sym_7170)) h_step_22640.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (aux_sym_349.aux_le_lem_8466 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_step_7688 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs917.of_number_field_mvpoly_lem_19 hL hP (le_max_left _ _) aux_sym_7004 aux_sym_5952.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_step_41104 h_step_33510
    exact of_witt_mvpoly_lem_23 (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (aux_sym_8921 _ _) (fun l => h_step_13311 l _ _) h_step_33510 hτ
      (aux_sym_9871 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104)) (le_max_right _ _)

end aux_sym_5167.AuxNs108
