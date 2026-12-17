module

public import Proofs.Measure.MeasureZmodPrimeEq79
public import Proofs.Measure.MeasurableMeasureIntegrableEq53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

abbrev aux_sym_10526 (G : aux_sym_6687 W j) (G' : aux_sym_6687 W (j + 1)) (α : ℝ≥0) : aux_sym_6687 W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem eq_zero_of_exp_nnreal_lem_2 (h : aux_sym_5591 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (aux_sym_197 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * aux_sym_6937 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (aux_decl_1019 k γ μ : ℝ) = (k * α * lo η l - μ) * aux_sym_6937 η l μ ∧
      (aux_decl_992 γ μ : ℝ) = μ * aux_sym_6937 η l μ := by
  have aux_sym_3434 := aux_sym_10720 h
  by_cases hw : μ ∈ aux_sym_3054 η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, aux_eq_lem_8295 hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (aux_sym_197 η) := aux_sym_7786 h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk aux_sym_3434.le]
    obtain ⟨on, off⟩ := aux_eq_lem_14235 (k := k)    (aux_sym_3434.trans hw.1) two
    rw [on, off, hγ, aux_eq_lem_8295 hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [aux_eq_zero_lem_2121 hw] using e μ
    simp [z, aux_decl_1019, aux_decl_992, aux_eq_zero_lem_2121 hw]

private theorem aux_le_lem_6667 (h : aux_sym_5591 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * aux_sym_6937 η l μ| ≤ η / k * aux_sym_6937 η l μ := by
  by_cases hw : μ ∈ aux_sym_3054 η l
  · rw [aux_eq_lem_8295 hw, NNReal.coe_one, mul_one, mul_one]
    have aux_sym_3434 := aux_sym_10720 h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [aux_sym_231, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.aux_decl_269] : (0 : ℝ) ≤ l) h.aux_sym_5940.le)
        (by linarith [h.aux_sym_2271] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div aux_sym_3434).2 hw.1.le, h.aux_sym_5940],
      by linarith [(div_le_iff₀ aux_sym_3434).2 up]⟩) hk.le
  · simp [aux_eq_zero_lem_2121 hw]

private def nnrealIndicatorDef_5 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)}.indicator (aux_sym_18 η l)
private theorem aux_lem_6037 (k : ℕ) : aux_sym_5666 p (nnrealIndicatorDef_5 η l k) :=
  (aux_lem_4157 η l).aux_decl_155 (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (aux_lem_4157 (p := p) η l).1)))

private theorem aux_eq_zero_lem_1827 (h : aux_sym_5591 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (nnrealIndicatorDef_5 η l k μ = 0 ∨ 2 * μ ≤ k * (nnrealIndicatorDef_5 η l k μ : ℝ) ∧ (nnrealIndicatorDef_5 η l k μ : ℝ) ≤ μ) ∧
      |(k * aux_sym_18 η l μ : ℝ) - k * nnrealIndicatorDef_5 η l k μ| ≤ 2 * aux_sym_231 η l * aux_sym_6937 η l μ ∧
      |(aux_decl_1019 k (nnrealIndicatorDef_5 η l k) μ : ℝ) - k * nnrealIndicatorDef_5 η l k μ| ≤ aux_sym_231 η l * aux_sym_6937 η l μ ∧
      |(aux_decl_992 (nnrealIndicatorDef_5 η l k) μ : ℝ) - 0| ≤ aux_sym_231 η l * aux_sym_6937 η l μ := by
  have aux_sym_3434 := aux_sym_10720 h
  have aux_sym_8999 : 0 ≤ aux_sym_231 η l * aux_sym_6937 η l μ := mul_nonneg (by rw [aux_sym_7786 h]; positivity) (by simp)
  have h_step_29435 : aux_sym_18 η l μ ≠ 0 → μ ∈ aux_sym_3054 η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)}
  by_cases hz : nnrealIndicatorDef_5 η l k μ = 0
  · obtain ⟨on, off⟩ := aux_eq_zero_lem_204 (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, aux_sym_8999], by simp [off, aux_sym_8999]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : aux_sym_18 η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), aux_eq_lem_8295 (h_step_29435 hp), NNReal.coe_one, mul_one]
    linarith [(h_step_29435 hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : nnrealIndicatorDef_5 η l k μ = aux_sym_18 η l μ := Set.indicator_of_mem hc _
  have hw := h_step_29435 (e ▸ hz)
  have aux_sym_3731 : 0 < μ := aux_sym_3434.trans hw.1
  have hl : aux_sym_231 η l ≤ 2 * lo η l := by simp only [aux_sym_231, lo]; nlinarith [h.aux_sym_5940, h.aux_sym_2271, h.aux_decl_269]
  have le : (aux_sym_18 η l μ : ℝ) ≤ μ := by
    rw [aux_sym_18, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) aux_sym_3731.le
  obtain ⟨on, off⟩ := aux_eq_lem_14235 (k := k) aux_sym_3731 (e ▸ hc : 2 * μ ≤ k * (nnrealIndicatorDef_5 η l k μ : ℝ))
  rw [aux_eq_lem_8295 hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos aux_sym_3731]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem of_nnreal_lem_427 {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • aux_sym_6937 η l) (aux_sym_10526 G G' α) := by
  have hb := ((O.aux_lem_27726 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem aux_sym_3310 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (g : aux_sym_2902 p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    aux_sym_4076 O γ g C s =
      O.Z.F (aux_decl_1019 C.card γ) (aux_decl_102 g s) ⊞₂ O.Z.F (aux_decl_992 γ) (aux_decl_102 g (zmod_aux s)) :=
  O.Z.card_indicator_ne_zero_of_zmod_lem (aux_lem_21082 g) hγ C e (ne_of_zmod_lem_13 s)

theorem nnreal_of_zmod_exp_lem_2 {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (aux_sym_197 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := zmodDef_68 (fun E => c • aux_sym_10526 G G' α E) (fun E => c • G.up (j + 1) E) g
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 = C.card ^ 2 * aux_sym_2804 (x s) ^ 2 -
      2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) + (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s)
        (zmodDef_68 (aux_sym_10526 G G' (α - (C.card : ℝ≥0)⁻¹)) (aux_sym_10526 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * aux_sym_197 η) / C.card := by
  intro c x
  have aux_sym_3434 := aux_sym_10720 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ aux_sym_3434.le
  have law := O.aux_decl_3 h hG
  have d₀ := aux_ne_zero_lem_724 g s
  have d₁ := aux_ne_zero_lem_724 g (zmod_aux s)
  have ind := lin_indep_zmod_lem_4 (aux_lem_21082 g) s
  have hq : O.Lift c (c • α • aux_sym_6937 η l) fun E => c • aux_sym_10526 G G' α E := by
    simpa using (of_nnreal_lem_427 h hG hG' hα).smul h hG c
  set γ := c • α • aux_sym_6937 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * aux_sym_6937 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have aux_sym_8338 := eq_zero_of_exp_nnreal_lem_2 h hα hk eγ
  have hon := aux_lem_5305 hq.aux_sym_8338 C.card
  have hoff := aux_lem_11750 hq.aux_sym_8338
  have aux_sym_5632 := aux_sym_3310 (O := O) hq.aux_sym_8338 g C (fun μ _ => (aux_sym_8338 μ).1) s
  have aux_sym_5711 := aux_lem_6493 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(aux_sym_8338 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_lem_17049 h hG hq, aux_lem_27662 h hG hq, aux_sym_5632, aux_eq_lem_15214, O.Z.aux_sym_2729 hon hoff ind, aux_sym_5711,
      aux_lem_6493 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(aux_sym_8338 μ).2.1]; ring,
      aux_lem_6493 O.Z law h d₀ hq.aux_sym_8338 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist_nnreal_of_zmod_lem h hG hq, aux_sym_5632, ← aux_sym_4274 (O.Z.F ((C.card : ℝ≥0) • γ) (aux_decl_102 g s)),
      ← aux_sym_7334 O.Z d₁, dist_of_lin_indep_zmod_lem O.Z ind hon hoff (hq.aux_sym_8338.smul _) aux_lem_25878, aux_sym_7334 O.Z d₁,
      ← aux_sym_2804, aux_sym_5711, dist_lem_12 O.Z law h d₀ hon (hq.aux_sym_8338.smul _) 0 (-1) fun μ _ => by
        simp [(aux_sym_8338 μ).2.1, eγ]; ring]
    ring
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  have aux_sym_5336 : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (aux_sym_197 η)]
  have aux_sym_5270 : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' aux_sym_5270]
    exact aux_sym_5336
  have aux_sym_5653 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos aux_sym_5270 aux_sym_3434).ne'
  have l₀ := of_nnreal_lem_427 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := of_nnreal_lem_427 h hG hG' (inv.trans hα)
  obtain ⟨mem, aux_sym_8744⟩ := nnreal_card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', h_step_44966⟩ := aux_eq_lem_14942 h hG l₀ l₁ g s
  have T := aux_sym_105 O h hG g
  rw [← (dist_eq_lem_82 h hG O.T ((aux_lem_18337 h hG g).1.smul _ _ mem) (AuxNs1563.aux_mem_lem_920 mem')).1, O.T.eq_of_nnreal_lem_456,
    ← AuxNs5555.aux_sym_8744, ← AuxNs5555.aux_sym_8744, aux_sym_8744, h_step_44966, aux_sym_7451 _ (aux_sym_4076 O γ g C s), smul_smul,
    inv_mul_cancel₀ aux_sym_5653, aux_sym_5632, aux_sym_7451, ← O.Z.aux_sym_3689 hon _ d₀, ← O.Z.aux_sym_3689 hoff _ d₁,
    T.dist_lem_19 (T.aux_lem_12636 (aux_lem_31246 O h hG g (hon.smul _) d₀) (aux_lem_31246 O h hG g (hoff.smul _) d₁))
      (T.aux_lem_12636 (aux_lem_31246 O h hG g l₀.aux_sym_8338 d₀) (aux_lem_31246 O h hG g l₁.aux_sym_8338 d₁))]
  have h_step_20779 : 0 ≤ η / C.card := div_nonneg h.aux_sym_5940.le aux_sym_5270.le
  have b₀ := dist_le_lem_59 O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.aux_sym_8338 h_step_20779 fun μ _ => by
    refine (aux_le_lem_6667 h aux_sym_5270 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (aux_sym_8338 μ).2.1]
    field_simp
    ring
  have b₁ := dist_le_lem_59 O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.aux_sym_8338 h_step_20779 fun μ _ => by
    refine (aux_le_lem_6667 h aux_sym_5270 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (aux_sym_8338 μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.aux_sym_5940.le (Real.sqrt_nonneg _)) aux_sym_5270.le)).1 ?_
  rw [dist_of_lin_indep_zmod_lem O.Z ind (hon.smul _) (hoff.smul _) l₀.aux_sym_8338 l₁.aux_sym_8338]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt aux_sym_6643, Real.sq_sqrt (by linarith)]
  ring

theorem of_zmod_finset_lem_2 {q : aux_sym_6687 W (j + 1)} (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) (g : aux_sym_2902 p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := zmodDef_68 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) g
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η) := by
  intro Φ
  have law := O.aux_decl_3 h hG
  have hψ' := aux_lem_6037 (p := p) (η := η) (l := l) C.card
  have aux_sym_8999 : 0 ≤ aux_sym_231 η l := by rw [aux_sym_7786 h]; exact mul_nonneg (aux_sym_10720 h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (aux_decl_102 g v)
  have swap : ∀ v, dist (F (aux_sym_18 η l) v) (F (nnrealIndicatorDef_5 η l C.card) v) ≤ 2 * aux_sym_231 η l * √(aux_sym_197 η) := fun v =>
    dist_le_lem_59 O.Z law h (aux_ne_zero_lem_724 g v) (hq.aux_sym_8338.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (aux_eq_zero_lem_1827 h C.card hμ).2.1
  have aux_sym_3265 : dist (aux_sym_4076 O (aux_sym_18 η l) g C s) (aux_sym_4076 O (nnrealIndicatorDef_5 η l C.card) g C s) ≤
      2 * aux_sym_231 η l * √(aux_sym_197 η) := by
    refine (dist_sum_le_lem_34 C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (aux_sym_197 η)]
    have aux_sym_5270 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ aux_sym_5270.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.aux_sym_3689 hq.aux_sym_8338 _ (aux_ne_zero_lem_724 g v), O.Z.aux_sym_3689 hψ' _ (aux_ne_zero_lem_724 g v),
      aux_sym_10020.dist_eq_of_nnreal_lem] at this
    rw [le_div_iff₀' aux_sym_5270]; exact_mod_cast this
  have han : dist (aux_sym_4076 O (nnrealIndicatorDef_5 η l C.card) g C s) (F (nnrealIndicatorDef_5 η l C.card) s) ≤
      aux_sym_231 η l * √(aux_sym_197 η) + aux_sym_231 η l * √(aux_sym_197 η) := by
    rw [aux_sym_3310 hψ' g C (fun μ hμ => (aux_eq_zero_lem_1827 h C.card hμ).1) s, ← aux_sym_4274 (F _ s),
      ← aux_sym_7334 O.Z (aux_ne_zero_lem_724 g (zmod_aux s))]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine dist_le_lem_59 O.Z law h (aux_ne_zero_lem_724 g _) ?_ ?_ aux_sym_8999 fun μ hμ => ?_
    exacts [aux_lem_5305 hψ' _, hψ'.smul _, by simpa using (aux_eq_zero_lem_1827 h C.card hμ).2.2.1,
      aux_lem_11750 hψ', aux_lem_25878, (aux_eq_zero_lem_1827 h C.card hμ).2.2.2]
  have aux_sym_843 : 6 * aux_sym_231 η l ≤ 7 * l := by rw [aux_sym_231]; nlinarith [h.aux_decl_269, h.aux_sym_2271]
  rw [dist_nnreal_of_zmod_lem h hG hq]
  refine (dist_triangle4 _ _ (F (nnrealIndicatorDef_5 η l C.card) s) _).trans
    ((add_le_add_three aux_sym_3265 han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_843 (Real.sqrt_nonneg (aux_sym_197 η))]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1557
