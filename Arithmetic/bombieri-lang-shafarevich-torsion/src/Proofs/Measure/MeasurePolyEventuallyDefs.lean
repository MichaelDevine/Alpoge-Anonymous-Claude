module

public import Proofs.Measure.MeasureIntegralPoly2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs6356

structure aux_sym_8606 (x : aux_sym_8690 Λ M) (f : ℕ) (𝔟 : AuxNs4727 M) (ε : ℝ) : Prop where
  fin : 𝔟.AuxNs586
  aux_sym_3679 : aux_decl_247 x (aux_sym_8690.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.aux_sym_92 / Λ.Q f ≤ x.aux_sym_92.toReal + ε

theorem aux_sym_8606.mono {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {ε ε' : ℝ} (h : aux_sym_8606 x f 𝔟 ε) (le : ε ≤ ε') : aux_sym_8606 x f 𝔟 ε' :=
  ⟨h.fin, h.aux_sym_3679.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem aux_sym_8606.pull {x : aux_sym_8690 Λ M} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_8606 x f 𝔟 ε) : aux_sym_8606 x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.aux_lem_3952 Λ).2.1.2 h.fin
  aux_sym_3679 := by rw [aux_sym_8690.aux_lem_31100 f h.fin]; exact h.aux_sym_3679
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [AuxNs1460.Q, pow_succ']
    rw [(𝔟.aux_lem_3952 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem eventually_lem_15 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, aux_sym_8606 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, aux_sym_3679, dg⟩ := aux_sym_8690.aux_lem_14106 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, aux_sym_3679.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (aux_sym_8690.aux_iff_lem_1894 x (aux_sym_8690.gen Λ f₀ 𝔟 aux_sym_3679.1) ε).2 aux_sym_3679.2

omit [Infinite K] in
theorem aux_eq_lem_14373 (f : ℕ) (S : M.Sub Unit) (h) : (aux_sym_8690.gen Λ f (AuxNs4727.const S) h).1 = fun _ => S :=
  funext fun _ => AuxNs4727.aux_eq_lem_3140 S _

theorem aux_lem_28707 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : aux_sym_8606 (aux_sym_8690.aux_sym_2745 Λ S) f (AuxNs4727.const S) ε where
  fin := (AuxNs4727.aux_eq_zero_lem_212 S).1
  aux_sym_3679 := by rwa [show aux_sym_8690.gen Λ f (AuxNs4727.const S) _ = aux_sym_8690.aux_sym_2745 Λ S from Subtype.ext (aux_eq_lem_14373 f S _), aux_sym_5233]
  dg := by rw [(AuxNs4727.aux_eq_zero_lem_212 S).2, aux_sym_8690.aux_sym_6204]; simpa using hε

theorem aux_le_lem_321 {x : aux_sym_8690 Λ M} (hx : x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.AuxNs586),
    aux_decl_247 x (aux_sym_8690.gen Λ f 𝔡 h) ≤ η → x.aux_sym_92.toReal - ε ≤ 𝔡.aux_sym_92 / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : AuxNs4727 M), 0 ≤ 𝔡.aux_sym_92 / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.aux_le_lem_6648 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.aux_sym_92.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.aux_sym_92.toReal - ε) < x.aux_sym_92 := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h aux_sym_3679 => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (aux_sym_8690.aux_iff_lem_1894 x (aux_sym_8690.gen Λ f 𝔡 h) η).1 aux_sym_3679⟩)

theorem aux_lem_131 {x y : aux_sym_8690 Λ M} (le : y ≤ x) (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, aux_sym_8606 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, aux_sym_8606 y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := aux_le_lem_321 hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (eventually_lem_15 hy hδ).mono fun f ⟨𝔟, h_step_1602⟩ 𝔠 h_step_815 => ?_⟩
  have both := aux_le_lem_4938 y (aux_sym_8690.gen Λ f 𝔟 h_step_1602.fin) x (aux_sym_8690.gen Λ f 𝔠 h_step_815.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← aux_sym_8690.aux_eq_lem_1029, ← aux_sym_8690.aux_eq_lem_9138] at both
  have aux_sym_6609 := h_step_1602.aux_sym_3679
  have aux_sym_4507 := h_step_815.aux_sym_3679
  refine ⟨𝔟.aux_decl_208 𝔠, fun _ => inf_le_right, h_step_1602.fin.aux_decl_208 h_step_815.fin, ?_, ?_⟩
  · linarith [aux_le_lem_7355 x (aux_sym_8690.gen Λ f (𝔟.aux_decl_351 𝔠) (h_step_1602.fin.aux_decl_351 h_step_815.fin))]
  · have join := env f _ (h_step_1602.fin.aux_decl_351 h_step_815.fin)
      (by linarith [aux_le_lem_7355 y (aux_sym_8690.gen Λ f (𝔟.aux_decl_208 𝔠) (h_step_1602.fin.aux_decl_208 h_step_815.fin))])
    have sub := div_le_div_of_nonneg_right (AuxNs4727.drop h_step_1602.fin h_step_815.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h_step_1602.dg, h_step_815.dg]

theorem eventually_filter_mem_of_finset_lem (s : Finset (aux_sym_8690 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M))) (hs : ∀ x ∈ s, x.aux_sym_92 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : aux_sym_8690 Λ M → AuxNs4727 M, MonotoneOn F s ∧ ∀ x ∈ s, aux_sym_8606 x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : aux_sym_8690 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => AuxNs4727.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.aux_sym_92 ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have aux_sym_3561 : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (aux_eq_lem_1841 h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : aux_sym_8690 Λ M, x.aux_sym_92 ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : aux_sym_8690 Λ M → AuxNs4727 M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, aux_sym_8606 x f (F x) δ) → ∃ 𝔠, aux_sym_8606 x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨aux_sym_8690.aux_sym_2745 Λ ⊤, by simp [aux_sym_8690.aux_sym_6204], le_top.trans aux_sym_8690.aux_eq_lem_1504.ge,
          fun f δ F hδ _ _ => ⟨_, aux_lem_28707 f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := aux_lem_131 le hx (hs y (by simp)) hε
    filter_upwards [ext, ih aux_sym_3561 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h_step_815, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, h_step_12818, h_step_1602⟩ := ext 𝔠 h_step_815
    have aux_sym_6542 : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [aux_sym_6542 b hb', Function.update_self]; exact h_step_12818.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [aux_sym_6542 a ha', aux_sym_6542 b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [aux_sym_6542 a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem aux_le_lem_9291 (𝔟 : AuxNs4727 M) : 𝔟 ≤ AuxNs4727.const ⊤ := fun e => le_top.trans (AuxNs4727.aux_eq_lem_15885 e).ge
omit [Infinite K] in
theorem aux_le_lem_10657 (𝔟 : AuxNs4727 M) : AuxNs4727.const ⊥ ≤ 𝔟 := fun e => (AuxNs4727.aux_eq_lem_1469 e).le.trans bot_le

theorem eventually_filter_eq_of_finset_lem (s : Finset (aux_sym_8690 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (aux_sym_8690 Λ M)))
    (hs : ∀ x ∈ s, x.aux_sym_92 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : aux_sym_8690 Λ M → AuxNs4727 M, MonotoneOn F s ∧
      (∀ x ∈ s, aux_sym_8606 x f (F x) ε) ∧ F ⊤ = AuxNs4727.const ⊤ ∧ F ⊥ = AuxNs4727.const ⊥ := by
  classical
  filter_upwards [eventually_filter_mem_of_finset_lem s chain hs hε] with f ⟨F, mono, good⟩
  let G : aux_sym_8690 Λ M → AuxNs4727 M := fun x => if x = ⊤ ∨ x = ⊥ then AuxNs4727.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = AuxNs4727.const ⊤ := by simp [G, aux_sym_8690.aux_eq_lem_975]
  have bot : G ⊥ = AuxNs4727.const ⊥ := by simp [G, aux_sym_8690.aux_eq_lem_6889]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact aux_le_lem_9291 _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact aux_le_lem_10657 _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← aux_sym_8690.aux_eq_lem_1504]; exact aux_lem_28707 f ⊤ hε.le
      · rw [bot, ← aux_sym_8690.aux_eq_lem_16445]; exact aux_lem_28707 f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end AuxNs6356
end aux_sym_10033
end aux_sym_4249
