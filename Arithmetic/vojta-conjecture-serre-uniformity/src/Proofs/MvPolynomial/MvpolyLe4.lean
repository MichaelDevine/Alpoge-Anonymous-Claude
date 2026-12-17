module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21
public import Proofs.WittVector.WittMvpolyPrimeMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

namespace AuxNs3755

theorem aux_le_lem_64 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.aux_sym_582 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.aux_sym_351 h₂ hn
  exact hG.aux_sym_266 (hG.aux_sym_582 2 _) h₁

theorem aux_le_lem_7453 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.aux_sym_351 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.aux_sym_3857 le_rfl (by omega))
  exact hG.aux_sym_266 hak hD'

theorem aux_le_lem_10520 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.aux_sym_582 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.aux_sym_351 (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.aux_sym_266 h₀ h₁

end AuxNs3755

open AuxNs3755 in
theorem aux_lem_31754 : AuxNs3755 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : aux_sym_8606 G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_step_52658, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_step_12838 : D' ≤ G^[4] (g + n) := by
    have := hG.aux_le_lem_6 (aux_le_lem_64 hG (n := n) hs)
    exact h_step_52658.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le h_step_12838 (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, h_step_53554, he₀⟩ := elim s n (a * k) hn
  have h_step_47168 : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.aux_le_lem_6 (aux_le_lem_10520 hG (n := n) (k := k) (a := a) hs)
    exact h_step_53554.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up h_step_47168 (by norm_num)) (aux_le_lem_7453 hG h_step_12838)) (by norm_num),
    fun p _ hp c hc Q₀ h_step_38679 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, aux_sym_8921, h_step_36098, h_step_46070⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (aux_sym_1256.aux_sym_7932 p)
    (Q₀ ^ a) (pow_ne_zero a h_step_38679) (aux_mem_lem_748 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, aux_sym_8921.trans (le_max_left _ _), h_step_36098, fun i =>
    ⟨aux_sym_3449 (h_step_46070 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (aux_mem_lem_748 hR₀ a) (aux_lem_11466 𝓜 κ hF a) (J i) (h_step_46070 i).1
  exact ⟨R', aux_sym_3449 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
