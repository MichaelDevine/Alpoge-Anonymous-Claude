module

public import Proofs.Finset.FinsetCardLe6
public import Proofs.Finset.FinsetCardSumLe5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

lemma card_eq_lem_203 (G₁ G : Type) [Fintype G₁] [Fintype G] : card (aux_sym_6662 G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [aux_sym_248]
  ring

private lemma card_lem_117 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {aux_sym_4386 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : auxDef_200 aux_sym_4386 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (aux_sym_6094 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : auxDef_200 (card H * aux_sym_4386) s fun q => aux_sym_3752 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, h_step_34068, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ h_step_34068
  · have mem : ∀ u, pm q u ∈ aux_sym_1951 e := fun u => by
      rcases aux_sym_6094 q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v aux_sym_6589 using fun u => aux_iff_lem_1564.1 (mem u)
    exact aux_iff_lem_1564.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [aux_sym_6589]⟩

private lemma aux_le_lem_4479 {x d h c t lam : ℕ} {g y Ψ h_step_17131 Φ aux_sym_10766 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ aux_sym_10766)
    (hy0 : 0 ≤ y) (hy : y ≤ aux_sym_10766) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_step_44832 : g * h_step_17131 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_step_17131 ≤ (192 * lam + 24) * Φ + t * aux_sym_10766 ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ aux_sym_10766 := hy0.trans hy
  calc x * (3 * g) * h_step_17131 = 3 * x * (g * h_step_17131) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * aux_sym_10766 + c * aux_sym_10766) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * aux_sym_10766) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (aux_sym_10766 * aux_sym_10766) := by gcongr
    _ = (192 * lam + 24) * Φ + t * aux_sym_10766 ^ 2 := by ring

lemma exists_of_card_lem_3 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zmodDef k) {f₁ : G₁ → Equiv.Perm (zmodDef k)}
    {fl : G → Equiv.Perm (zmodDef k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7051 𝓕 p j fl β ld)
    (hR : aux_sym_995 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, AuxNs2832 hyp D (aux_sym_6662 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := aux_decl_866 D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (zmodDef k), fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy aux_sym_9143 sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_15337, sym, state, aux_sym_3103⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.aux_lt_lem_339 (by omega))
  have hXB : card X ≤ B := by exact_mod_cast h_step_15337.trans sd.nodes
  have aux_sym_8943 := sd.aux_le_lem_6891 h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast aux_sym_8943.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, h_step_12400, h_step_17131, aux_sym_6094, state', h_step_17023⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.aux_lt_lem_660 (by omega)) (aux_sym_3103.trans hΦ)
    sd.aux_le_lem_3293 (sd.aux_le_lem_10237 (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have h_step_56070 : card (zmodDef k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, h_step_34068, comm⟩ := card_lem_117 sym' ε h_step_12400 aux_sym_6094
  refine ⟨X, _, ‹_›, _, h_step_17131, by rwa [one_mul], ⟨Y, _, e, h_step_34068.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_eq_lem_203]
  push_cast
  exact aux_le_lem_4479 state.aux_sym_189 (h_step_56070 ▸ hk) h_step_15337 (by positivity) aux_sym_8943 aux_sym_3103 hc h_step_17023

end
end aux_sym_4249.AuxNs385.AuxNs429
