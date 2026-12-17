module

public import Proofs.Finset.FinsetCardLe21
public import Proofs.Finset.FinsetCardSumLe23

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

lemma card_eq_lem_203 (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (aux_sym_6662 G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [aux_sym_248, Fintype.sum_sum_type] <;> ring

private lemma card_lem_117 {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {aux_sym_4386 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : auxDef_200 aux_sym_4386 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (aux_sym_6094 : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    auxDef_200 (card H * aux_sym_4386) s fun q => aux_sym_3752 ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => aux_iff_lem_1564.2 ?_⟩
  choose σ v aux_sym_6589 using fun u => show ∃ σ, ∃ v : Y → zmodDef s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (aux_sym_6094 q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact aux_iff_lem_1564.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [aux_sym_6589]⟩

private lemma aux_le_lem_4479 {x d h c t lam : ℕ} {g y Ψ h_step_17131 Φ aux_sym_10766 : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ aux_sym_10766) (hy0 : 0 ≤ y) (hy : y ≤ aux_sym_10766) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (h_step_44832 : g * h_step_17131 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * h_step_17131 ≤ (192 * lam + 24) * Φ + t * aux_sym_10766 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ aux_sym_10766 ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ aux_sym_10766 ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * h_step_17131 = 3 * x * (g * h_step_17131) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (h_step_44832.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * aux_sym_10766 ^ 2 + 3 * c *      aux_sym_10766 ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg aux_sym_10766)]

lemma exists_of_card_lem_3 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zmodDef k)
    {f₁ : G₁ → Equiv.Perm (zmodDef k)} {fl : G → Equiv.Perm (zmodDef k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7051 𝓕 p j fl β ld) (hR : aux_sym_995 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, AuxNs2832 hyp D (aux_sym_6662 G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := aux_decl_866 D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (zmodDef k),
    fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy aux_sym_9143 sd hΦ aux_sym_6886 => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_15337, sym, state, aux_sym_3103⟩ := aux_sym_6886
  have hXB : card X ≤ B := by exact_mod_cast h_step_15337.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.aux_le_lem_6891 (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (zmodDef k) ≤ 4 * card D := by simpa [zmodDef] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right aux_sym_4386 (by omega)).trans_lt sd.aux_sym_5348)
  obtain ⟨pm, h_step_12400, h_step_17131, aux_sym_6094, st, h_step_17023⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.aux_lt_lem_660 (by omega)) (aux_sym_3103.trans hΦ)
    sd.aux_le_lem_3293 (sd.aux_le_lem_10237 (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := card_lem_117 sym' ε h_step_12400 aux_sym_6094
  refine ⟨X, _, ‹_›, fun q => aux_sym_3752 ε (pm q) (h_step_12400 q), h_step_17131, by simpa using h_step_15337,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_eq_lem_203, Nat.cast_mul, Nat.cast_ofNat]
  exact aux_le_lem_4479 state.aux_sym_189 hH h_step_15337 (by positivity) (sd.aux_le_lem_6891 (by omega)) aux_sym_3103 (by omega) h_step_17023

end
end aux_sym_4249.AuxNs385.AuxNs429
