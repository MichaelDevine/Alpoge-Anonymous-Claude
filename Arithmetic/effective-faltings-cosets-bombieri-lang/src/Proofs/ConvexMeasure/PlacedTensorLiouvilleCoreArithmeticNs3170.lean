module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure172

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs2050

structure CoreArithmeticNs3170 (x : ConvexMeasureNs1758 Λ M) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (ε : ℝ) : Prop where
  fin : 𝔟.ConvexMeasureNs128
  sum_ne_zero_of_abs_lem : convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.matrix_linear_le_lem_12 / Λ.Q f ≤ x.matrix_linear_le_lem_12.toReal + ε

theorem CoreArithmeticNs3170.mono {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε ε' : ℝ} (h : CoreArithmeticNs3170 x f 𝔟 ε) (le : ε ≤ ε') : CoreArithmeticNs3170 x f 𝔟 ε' :=
  ⟨h.fin, h.sum_ne_zero_of_abs_lem.trans le, h.dg.trans (add_le_add_right le _)⟩

theorem CoreArithmeticNs3170.pull {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : CoreArithmeticNs3170 x f 𝔟 ε) : CoreArithmeticNs3170 x (f + 1) (𝔟.pull Λ) ε where
  fin := (𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h.fin
  sum_ne_zero_of_abs_lem := by rw [ConvexMeasureNs1758.inj_eq_lem_528 f h.fin]; exact h.sum_ne_zero_of_abs_lem
  dg := by
    have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ : (Λ.Q (f + 1) : ℝ) = Λ.q * Λ.Q f := by simp [ConvexMeasureNs412.Q, pow_succ']
    rw [(𝔟.combinatorics_graph_eq_lem_660 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg

theorem convex_measure_eventually_lem_108 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ 𝔟, CoreArithmeticNs3170 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, sum_ne_zero_of_abs_lem, dg⟩ := ConvexMeasureNs1758.polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, sum_ne_zero_of_abs_lem.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (ConvexMeasureNs1758.convex_measure_iff_lem_326 x (ConvexMeasureNs1758.gen Λ f₀ 𝔟 sum_ne_zero_of_abs_lem.1) ε).2 sum_ne_zero_of_abs_lem.2

omit [Infinite K] in
theorem convex_measure_le_lem_3802 (f : ℕ) (S : M.Sub Unit) (h) : (ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) h).1 = fun _ => S :=
  funext fun _ => MatrixLinearNs1896.convex_measure_eq_lem_1444 S _

theorem artin_galois_eq_lem_9084 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) : CoreArithmeticNs3170 (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) f (MatrixLinearNs1896.const S) ε where
  fin := (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1
  sum_ne_zero_of_abs_lem := by rwa [show ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) _ = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S from Subtype.ext (convex_measure_le_lem_3802 f S _), convex_measure_eq_zero_lem_548]
  dg := by rw [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2, ConvexMeasureNs1758.convex_measure_eq_zero_lem_658]; simpa using hε

theorem convex_measure_exists_lem_14 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ f 𝔡 (h : 𝔡.ConvexMeasureNs128),
    convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔡 h) ≤ η → x.matrix_linear_le_lem_12.toReal - ε ≤ 𝔡.matrix_linear_le_lem_12 / Λ.Q f := by
  have nonneg : ∀ f (𝔡 : MatrixLinearNs1896 M), 0 ≤ 𝔡.matrix_linear_le_lem_12 / Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.tendsto_le_lem_40 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.matrix_linear_le_lem_12.toReal - ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt : ENNReal.ofReal (x.matrix_linear_le_lem_12.toReal - ε) < x.matrix_linear_le_lem_12 := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h sum_ne_zero_of_abs_lem => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (ConvexMeasureNs1758.convex_measure_iff_lem_326 x (ConvexMeasureNs1758.gen Λ f 𝔡 h) η).1 sum_ne_zero_of_abs_lem⟩)

theorem convex_measure_nonempty_lem {x y : ConvexMeasureNs1758 Λ M} (le : y ≤ x) (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, CoreArithmeticNs3170 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, CoreArithmeticNs3170 y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := convex_measure_exists_lem_14 hx (ε := ε / 3) (by positivity)
  have hδ : 0 < min (ε / 3) (η / 2) := by positivity
  have δ₁ := min_le_left (ε / 3) (η / 2)
  have δ₂ := min_le_right (ε / 3) (η / 2)
  refine ⟨_, hδ, (convex_measure_eventually_lem_108 hy hδ).mono fun f ⟨𝔟, h_eq_hyp_258⟩ 𝔠 h_step_hyp_984 => ?_⟩
  have both := core_arithmetic_le_lem_3204 y (ConvexMeasureNs1758.gen Λ f 𝔟 h_eq_hyp_258.fin) x (ConvexMeasureNs1758.gen Λ f 𝔠 h_step_hyp_984.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← ConvexMeasureNs1758.convex_measure_eq_lem_492, ← ConvexMeasureNs1758.convex_measure_eq_lem_4150] at both
  have abs_le_lem_1434 := h_eq_hyp_258.sum_ne_zero_of_abs_lem
  have abs_exists_lem_216 := h_step_hyp_984.sum_ne_zero_of_abs_lem
  refine ⟨𝔟.convex_measure_prop_lem_8 𝔠, fun _ => inf_le_right, h_eq_hyp_258.fin.convex_measure_prop_lem_8 h_step_hyp_984.fin, ?_, ?_⟩
  · linarith [convex_measure_le_lem_3026 x (ConvexMeasureNs1758.gen Λ f (𝔟.core_arithmetic_eq_lem_224 𝔠) (h_eq_hyp_258.fin.core_arithmetic_eq_lem_224 h_step_hyp_984.fin))]
  · have join := env f _ (h_eq_hyp_258.fin.core_arithmetic_eq_lem_224 h_step_hyp_984.fin)
      (by linarith [convex_measure_le_lem_3026 y (ConvexMeasureNs1758.gen Λ f (𝔟.convex_measure_prop_lem_8 𝔠) (h_eq_hyp_258.fin.convex_measure_prop_lem_8 h_step_hyp_984.fin))])
    have sub := div_le_div_of_nonneg_right (MatrixLinearNs1896.drop h_eq_hyp_258.fin h_step_hyp_984.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [h_eq_hyp_258.dg, h_step_hyp_984.dg]

theorem mono_mem_lem_8 (s : Finset (ConvexMeasureNs1758 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M))) (hs : ∀ x ∈ s, x.matrix_linear_le_lem_12 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M, MonotoneOn F s ∧ ∀ x ∈ s, CoreArithmeticNs3170 x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val : ConvexMeasureNs1758 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => MatrixLinearNs1896.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs' : ∀ x ∈ s, x.matrix_linear_le_lem_12 ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have deriv_sum_eq_of_mvpoly_poly_lem_62 : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M)) := chain.mono (by simp)
    have cmp : ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (convex_measure_le_lem_460 h' h).ge
    obtain ⟨x, hx, le, least⟩ : ∃ x : ConvexMeasureNs1758 Λ M, x.matrix_linear_le_lem_12 ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, CoreArithmeticNs3170 x f (F x) δ) → ∃ 𝔠, CoreArithmeticNs3170 x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ ⊤, by simp [ConvexMeasureNs1758.convex_measure_eq_zero_lem_658], le_top.trans ConvexMeasureNs1758.convex_measure_eq_lem_700.ge,
          fun f δ F hδ _ _ => ⟨_, artin_galois_eq_lem_9084 f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := convex_measure_nonempty_lem le hx (hs y (by simp)) hε
    filter_upwards [ext, ih deriv_sum_eq_of_mvpoly_poly_lem_62 hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, h_step_hyp_984, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, h_step_hyp_14540, h_eq_hyp_258⟩ := ext 𝔠 h_step_hyp_984
    have core_arithmetic_eq_lem_15082 : ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [core_arithmetic_eq_lem_15082 b hb', Function.update_self]; exact h_step_hyp_14540.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [core_arithmetic_eq_lem_15082 a ha', core_arithmetic_eq_lem_15082 b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [core_arithmetic_eq_lem_15082 a ha']; exact (good a ha').mono (min_le_right _ _)

omit [Infinite K] in
theorem convex_measure_le_lem_3814 (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ MatrixLinearNs1896.const ⊤ := fun e => le_top.trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).ge
omit [Infinite K] in
theorem mono_eventually_lem_6 (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896.const ⊥ ≤ 𝔟 := fun e => (MatrixLinearNs1896.convex_measure_eq_lem_694 e).le.trans bot_le

theorem mono_mem_lem (s : Finset (ConvexMeasureNs1758 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M)))
    (hs : ∀ x ∈ s, x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M, MonotoneOn F s ∧
      (∀ x ∈ s, CoreArithmeticNs3170 x f (F x) ε) ∧ F ⊤ = MatrixLinearNs1896.const ⊤ ∧ F ⊥ = MatrixLinearNs1896.const ⊥ := by
  classical
  filter_upwards [mono_mem_lem_8 s chain hs hε] with f ⟨F, mono, good⟩
  let G : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M := fun x => if x = ⊤ ∨ x = ⊥ then MatrixLinearNs1896.const (x.1 OnePoint.infty) else F x
  have top : G ⊤ = MatrixLinearNs1896.const ⊤ := by simp [G, ConvexMeasureNs1758.convex_measure_eq_lem_468]
  have bot : G ⊥ = MatrixLinearNs1896.const ⊥ := by simp [G, ConvexMeasureNs1758.convex_measure_eq_lem_3132]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb' : b = ⊤
    · rw [hb', top]; exact convex_measure_le_lem_3814 _
    by_cases ha' : a = ⊥
    · rw [ha', bot]; exact mono_eventually_lem_6 _
    have h₁ : ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂ : ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h : a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← ConvexMeasureNs1758.convex_measure_eq_lem_700]; exact artin_galois_eq_lem_9084 f ⊤ hε.le
      · rw [bot, ← ConvexMeasureNs1758.convex_measure_eq_lem_7616]; exact artin_galois_eq_lem_9084 f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
