import Proofs.General.AuxLemmas778
import Proofs.General.AuxLeLemmas21

open NumberField Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open Cone

theorem aux_lem_6007 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : PointHeightAt2 g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : PointHeightAt2 g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (aux_sym_10018.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem aux_sym_7553 {Q : System} {s s' : ℕ} (h : Q.AuxNs32 s) (hs : s ≤ s') : Q.AuxNs32 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, aux_sym_388 s P → aux_sym_388 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem aux_le_lem_7862 {H : ℕ → ℕ} (hH : aux_sym_8606 H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.aux_le_lem_4309 s)
  have a : 4 * g ≤ H^[3] s := hH.aux_sym_351 four (hg.trans (hH.aux_sym_582 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.aux_sym_266 a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.aux_sym_1341 (hH.aux_sym_32 b (by omega)), hH.aux_le_lem_55 (hH.aux_sym_32 (x := 4 * g + 2) (by omega) c)⟩

theorem aux_lem_803 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (aux_sym_10631 : auxDef_175) (aux_sym_8186 : auxDef_10378 System.AuxNs263)
    (aux_sym_4531 : auxDef_10378 System.AuxNs5246) (h_step_22333 : auxDef_10736) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (height : auxDef_14184 G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : PointHeightAt2 g s (1 / (s + 1)) (aux_sym_1727 (aux_sym_1727 G) s) := by
  have hH := hG.aux_sym_1727
  have le : s ≤ aux_sym_1727 G s := (hH.aux_sym_117 s).le
  have h := h_step_22333 g (aux_sym_1727 G s) (1 / ((aux_sym_1727 G s : ℕ) + 1)) (G (aux_sym_1727 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := aux_sym_10631 G (aux_sym_1727 G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (aux_sym_7553 size (hH.1 hg)) (aux_sym_8186 g S Q co cell pos hQ) (aux_sym_4531 g S Q co cell pos hQ)⟩
  refine aux_lem_6007 aux_sym_10018 h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := aux_le_lem_7862 hH hg
  have one : aux_sym_1727 G s ≤ (aux_sym_1727 G)^[1] s := le_rfl
  have a : G (aux_sym_1727 G s) ≤ (aux_sym_1727 G)^[2] s := (hG.aux_sym_5424 _).trans (hH.aux_le_lem_6 one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (aux_sym_1727 G)^[8] s :=
    hH.aux_sym_266 (hH.up c₁ (by norm_num)) (hH.aux_sym_266 c₂ c₂)
  have c := hH.aux_sym_266 (hH.up a (by norm_num : 2 ≤ 9)) (hH.aux_sym_351 (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.aux_sym_1554 (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem aux_lem_1834 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (H s)) : auxDef_1243 := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, aux_lem_6007 aux_sym_10018 (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end aux_sym_5167.aux_sym_7962.AuxNs3968
