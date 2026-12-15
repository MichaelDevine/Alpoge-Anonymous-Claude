module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure172Part2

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

theorem CoreArithmeticNs3170.mono {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε ε' : ℝ} (h : CoreArithmeticNs3170 x f 𝔟 ε) (le : ε ≤ ε') :
    CoreArithmeticNs3170 x f 𝔟 ε' :=
  ⟨h.fin, h.sum_ne_zero_of_abs_lem.trans le, by linarith [h.dg]⟩

theorem CoreArithmeticNs3170.pull {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : CoreArithmeticNs3170 x f 𝔟 ε) :
    CoreArithmeticNs3170 x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h.fin, by rw [ConvexMeasureNs1758.inj_eq_lem_528]; exact h.sum_ne_zero_of_abs_lem, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.combinatorics_graph_eq_lem_660 Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [ConvexMeasureNs412.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem convex_measure_iff_lem_354 {x : ConvexMeasureNs1758 Λ M} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {ε : ℝ} :
    convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔟 h) ≤ ε ↔ MatrixLinearExpansionNs Λ x.1 f 𝔟 ε :=
  (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem convex_measure_eventually_lem_108 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, CoreArithmeticNs3170 x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := ConvexMeasureNs1758.polynomial_rings_prop_of_mvpoly_poly_lem_470 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (convex_measure_iff_lem_354 hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem convex_measure_le_lem_3802 (f : ℕ) (S : M.Sub Unit) (h) : (ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) h).1 = fun _ => S :=
  funext fun _ => MatrixLinearNs1896.convex_measure_eq_lem_1444 S _

theorem artin_galois_eq_lem_9084 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    CoreArithmeticNs3170 (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) f (MatrixLinearNs1896.const S) ε := by
  refine ⟨(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1, ?_, ?_⟩
  · rw [show ConvexMeasureNs1758.gen Λ f _ _ = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S from ConvexMeasureNs1758.ext fun s => congrFun (convex_measure_le_lem_3802 f S _) s, convex_measure_eq_zero_lem_548]
    exact hε
  · rw [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem convex_measure_exists_lem_14 {x : ConvexMeasureNs1758 Λ M} (hx : x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.ConvexMeasureNs128),
    convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f 𝔡 h) ≤ η → x.matrix_linear_le_lem_12.toReal - ε ≤ 𝔡.matrix_linear_le_lem_12 / Λ.Q f := by
  by_cases h0 : x.matrix_linear_le_lem_12.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.tendsto_le_lem_40 (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.matrix_linear_le_lem_12.toReal - ε) < x.matrix_linear_le_lem_12 := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [ConvexMeasureNs1758.matrix_linear_le_lem_12, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((convex_measure_iff_lem_354 h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem convex_measure_le_lem_670 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b c d : L) : convexMeasureDef_34 (a ⊓ b) (c ⊓ d) ≤
    convexMeasureDef_34 a c + convexMeasureDef_34 b d := by
  have h := mono_le_lem_122 b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (convex_measure_eq_zero_lem_780 _ (c ⊓ b) _).trans (add_le_add (mono_le_lem_122 a c b) h)

private theorem convex_measure_le_lem_712 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b c d : L) : convexMeasureDef_34 (a ⊔ b) (c ⊔ d) ≤
    convexMeasureDef_34 a c + convexMeasureDef_34 b d := by
  have h := convex_measure_le_lem_3904 b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (convex_measure_eq_zero_lem_780 _ (c ⊔ b) _).trans (add_le_add (convex_measure_le_lem_3904 a c b) h)

theorem convex_measure_nonempty_lem {x y : ConvexMeasureNs1758 Λ M} (le : y ≤ x) (hx : x.matrix_linear_le_lem_12 ≠ ∞) (hy : y.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, CoreArithmeticNs3170 x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, CoreArithmeticNs3170 y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := convex_measure_exists_lem_14 hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (convex_measure_eventually_lem_108 hy hδ).mono fun f ⟨h_step_hyp_46686, h₀⟩ 𝔠
      hc => ⟨h_step_hyp_46686.convex_measure_prop_lem_8 𝔠, MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => inf_le_right,
    h₀.fin.convex_measure_prop_lem_8 hc.fin, ?_, ?_⟩⟩
  · have h := convex_measure_le_lem_670 y x (ConvexMeasureNs1758.gen Λ f h_step_hyp_46686 h₀.fin) (ConvexMeasureNs1758.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← ConvexMeasureNs1758.convex_measure_eq_lem_492 f h₀.fin hc.fin] at h
    linarith [h₀.sum_ne_zero_of_abs_lem, hc.sum_ne_zero_of_abs_lem]
  have join : convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ f (h_step_hyp_46686.core_arithmetic_eq_lem_224 𝔠) (h₀.fin.core_arithmetic_eq_lem_224 hc.fin)) ≤ η := by
    have h := convex_measure_le_lem_712 y x (ConvexMeasureNs1758.gen Λ f h_step_hyp_46686 h₀.fin) (ConvexMeasureNs1758.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← ConvexMeasureNs1758.convex_measure_eq_lem_4150 f h₀.fin hc.fin] at h
    linarith [h₀.sum_ne_zero_of_abs_lem, hc.sum_ne_zero_of_abs_lem]
  have IsConvexMeasureLePred102 := MatrixLinearNs1896.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at IsConvexMeasureLePred102
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.core_arithmetic_le_lem_6550 f
  have key : (h_step_hyp_46686.convex_measure_prop_lem_8 𝔠).matrix_linear_le_lem_12 / Λ.Q f ≤ h_step_hyp_46686.matrix_linear_le_lem_12 / Λ.Q f + 𝔠.matrix_linear_le_lem_12 / Λ.Q f - (h_step_hyp_46686.core_arithmetic_eq_lem_224 𝔠).matrix_linear_le_lem_12 / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem core_arithmetic_exists_of_closed_abs_lem (s : Finset (ConvexMeasureNs1758 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, artin_galois_exists_of_submodule_matrix_lem⟩ := s.exists_min_image ConvexMeasureNs1758.artinGaloisDef_56 hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (ConvexMeasureNs1758.core_arithmetic_le_lem_5270 lt) (not_lt.2 (artin_galois_exists_of_submodule_matrix_lem z hz))⟩

theorem mono_mem_lem_8 (s : Finset (ConvexMeasureNs1758 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M)))
    (hs : ∀ x ∈ s, x.matrix_linear_le_lem_12 ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ConvexMeasureNs1758 Λ M → MatrixLinearNs1896 M, MonotoneOn F s ∧
        ∀ x ∈ s, CoreArithmeticNs3170 x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exact .of_forall
      fun _ => ⟨fun _ => MatrixLinearNs1896.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, h_step_hyp_40230⟩ := core_arithmetic_exists_of_closed_abs_lem s chain coeff_ne_zero_of_val_lem
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have h_step_hyp_14770 : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (ConvexMeasureNs1758 Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.matrix_linear_le_lem_12 ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with core_arithmetic_eq_lem_17194 | core_arithmetic_ne_zero_lem_178
  · refine (convex_measure_eventually_lem_108 (hs y hy) hε).mono fun f
      ⟨𝔟, h_eq_hyp_258⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [core_arithmetic_eq_lem_17194] using Finset.mem_erase.2 ⟨e, hx⟩
    exact h_eq_hyp_258
  obtain ⟨m, hm, h_step_hyp_7618⟩ := core_arithmetic_exists_of_closed_abs_lem _ h_step_hyp_14770 core_arithmetic_ne_zero_lem_178
  obtain ⟨δ, hδ, ext⟩ := convex_measure_nonempty_lem (h_step_hyp_40230 m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub h_step_hyp_14770 ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, h_step_hyp_37692⟩, E⟩ => ?_
  obtain ⟨𝔟, h_step_hyp_52282, h_eq_hyp_258⟩ := E (F m) ((h_step_hyp_37692 m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact h_step_hyp_52282.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (h_step_hyp_7618 b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (h_step_hyp_40230 a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact h_eq_hyp_258
    · simp only [e, ite_false]; exact (h_step_hyp_37692 x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem convex_measure_le_lem_3814 (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ MatrixLinearNs1896.const ⊤ :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]; exact le_top
omit [Infinite K] in
theorem mono_eventually_lem_6 (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896.const ⊥ ≤ 𝔟 :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_694]; exact bot_le

theorem mono_mem_lem (s : Finset (ConvexMeasureNs1758 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (ConvexMeasureNs1758 Λ M)))
    (hs : ∀ x ∈ s, x.matrix_linear_le_lem_12 ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : ConvexMeasureNs1758 Λ M →
        MatrixLinearNs1896 M, MonotoneOn F s ∧
      (∀ x ∈ s, CoreArithmeticNs3170 x f (F x) ε) ∧ F ⊤ = MatrixLinearNs1896.const ⊤ ∧ F ⊥ = MatrixLinearNs1896.const ⊥ := by
  classical
  have tb : (⊤ : ConvexMeasureNs1758 Λ M) = ⊥ → MatrixLinearNs1896.const (⊤ : M.Sub Unit) = MatrixLinearNs1896.const ⊥ :=
      fun e => congrArg MatrixLinearNs1896.const (by
    rw [← ConvexMeasureNs1758.convex_measure_eq_lem_468 (Λ := Λ) OnePoint.infty, e, ConvexMeasureNs1758.convex_measure_eq_lem_3132])
  refine (mono_mem_lem_8 s chain hs hε).mono fun f ⟨F, Fmono, h_step_hyp_37692⟩ =>
    ⟨fun z => if z = ⊤ then MatrixLinearNs1896.const ⊤ else if z =
        ⊥ then MatrixLinearNs1896.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact convex_measure_le_lem_3814 _ | exact mono_eventually_lem_6 _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with coreArithmeticDef_1672 coreArithmeticDef_2134
    · rw [coreArithmeticDef_1672, ← ConvexMeasureNs1758.convex_measure_eq_lem_700]; exact artin_galois_eq_lem_9084 f ⊤ hε.le
    · rw [coreArithmeticDef_2134, ← ConvexMeasureNs1758.convex_measure_eq_lem_7616]; exact artin_galois_eq_lem_9084 f ⊥ hε.le
    · exact h_step_hyp_37692 x hx
  · by_cases h : (⊥ : ConvexMeasureNs1758 Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end ConvexMeasureNs2050
end ConvexMeasureNs2026
end PlacedTensorLiouville
