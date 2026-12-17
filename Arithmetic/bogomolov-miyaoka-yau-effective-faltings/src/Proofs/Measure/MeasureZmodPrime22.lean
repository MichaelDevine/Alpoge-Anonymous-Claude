module

public import Proofs.Measure.MeasureZmodPrimeEq11
public import Proofs.Measure.MeasurableMeasureIntegrableEq16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1557
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

abbrev aux_sym_10526 (G : aux_sym_6687 W j) (G' : aux_sym_6687 W (j + 1)) (α : ℝ≥0) : aux_sym_6687 W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem eq_zero_of_exp_nnreal_lem_2 (h : aux_sym_5591 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (aux_sym_197 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * aux_sym_6937 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (aux_decl_1019 k γ μ : ℝ) = (k * α * lo η l - μ) * aux_sym_6937 η l μ ∧ (aux_decl_992 γ μ : ℝ) = μ * aux_sym_6937 η l μ := by
  have aux_sym_3434 := aux_sym_10720 h
  by_cases hw : μ ∈ aux_sym_3054 η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [aux_eq_lem_8295 hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk aux_sym_3434.le
      have := hw.2.trans_eq (aux_sym_7786 h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := aux_eq_lem_14235 (aux_sym_3434.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right aux_sym_3434.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, aux_eq_lem_8295 hw, NNReal.coe_one]
      ring
    · rw [b, aux_eq_lem_8295 hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [aux_eq_zero_lem_2121 hw] using e μ
    simp [e₀, aux_eq_zero_lem_204 (k     := k) e₀, aux_eq_zero_lem_2121 hw]

private theorem aux_le_lem_6667 (h : aux_sym_5591 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * aux_sym_6937 η l μ| ≤ η / k * aux_sym_6937 η l μ := by
  by_cases hw : μ ∈ aux_sym_3054 η l
  · have aux_sym_3434 := aux_sym_10720 h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (aux_sym_7786 h)).le.trans (by gcongr; exact h.aux_sym_5122.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [aux_eq_lem_8295 hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) aux_sym_3434.le) hk.le)]
    gcongr
    rw [div_le_iff₀ aux_sym_3434]
    linarith
  · simp [aux_eq_zero_lem_2121 hw]

private def nnrealIndicatorDef_5 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)}.indicator (aux_sym_18 η l)
private theorem aux_lem_6037 (k : ℕ) : aux_sym_5666 p (nnrealIndicatorDef_5 η l k) := (aux_lem_4157 η l).aux_decl_155 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (aux_lem_4157 (p := p) η l).1).const_mul _))
private theorem aux_eq_zero_lem_1827 (h : aux_sym_5591 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (nnrealIndicatorDef_5 η l k μ = 0 ∨ 2 * μ ≤ k * (nnrealIndicatorDef_5 η l k μ : ℝ) ∧ (nnrealIndicatorDef_5 η l k μ : ℝ) ≤ μ) ∧
      |(k * aux_sym_18 η l μ : ℝ) - k * nnrealIndicatorDef_5 η l k μ| ≤ 2 * aux_sym_231 η l * aux_sym_6937 η l μ ∧
      |(aux_decl_1019 k (nnrealIndicatorDef_5 η l k) μ : ℝ) - k * nnrealIndicatorDef_5 η l k μ| ≤ aux_sym_231 η l * aux_sym_6937 η l μ ∧
      |(aux_decl_992 (nnrealIndicatorDef_5 η l k) μ : ℝ) - 0| ≤ aux_sym_231 η l * aux_sym_6937 η l μ := by
  have aux_sym_3731 : 0 < μ := zero_lt_one.trans_le hμ.1
  have aux_sym_8999 : 0 ≤ aux_sym_231 η l := mul_nonneg (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_5940])
  obtain ⟨small, supp⟩ := h.aux_lem_369 μ
  by_cases aux_sym_7269 : 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)
  · have e : nnrealIndicatorDef_5 η l k μ = aux_sym_18 η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)}) aux_sym_7269 _
    have hw : μ ∈ aux_sym_3054 η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at aux_sym_7269; simp at aux_sym_7269; linarith)
    obtain ⟨a, b⟩ := aux_eq_lem_14235 (γ := nnrealIndicatorDef_5 η l k) aux_sym_3731 (e ▸ aux_sym_7269)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.aux_sym_1247, h.aux_sym_5940, h.aux_sym_2271]
    rw [a, b, e, aux_eq_lem_8295 hw]
    refine ⟨.inr ⟨aux_sym_7269, small.trans (low.trans hw.1.le)⟩, by simpa using aux_sym_8999, ?_, ?_⟩ <;>
      simpa [abs_of_pos aux_sym_3731] using hw.2.le
  · have e : nnrealIndicatorDef_5 η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (aux_sym_18 η l μ : ℝ)}) aux_sym_7269 _
    obtain ⟨a, b⟩ := aux_eq_zero_lem_204 (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg aux_sym_8999 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg aux_sym_8999 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ aux_sym_3054 η l
    · rw [aux_eq_lem_8295 hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 aux_sym_7269]
    · simp [aux_eq_zero_lem_2121 hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem of_nnreal_lem_427 {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • aux_sym_6937 η l) (aux_sym_10526 G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.aux_lem_27726 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem aux_sym_3310 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    aux_sym_4076 O γ g C s = O.Z.F (aux_decl_1019 C.card γ) (aux_decl_102 g s) ⊞₂ O.Z.F (aux_decl_992 γ) (aux_decl_102 g (zmod_aux s)) :=
  O.Z.card_indicator_ne_zero_of_zmod_lem (aux_lem_21082 g) hγ C e (ne_of_zmod_lem_13 s)

theorem nnreal_of_zmod_exp_lem_2 {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : aux_sym_2902 p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (aux_sym_197 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := zmodDef_68 (fun E => c • aux_sym_10526 G G' α E) (fun E => c • G.up (j + 1) E) g
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 = C.card ^ 2 * aux_sym_2804 (x s) ^ 2 - 2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) +
      (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s) (zmodDef_68 (aux_sym_10526 G G' (α - (C.card : ℝ≥0)⁻¹)) (aux_sym_10526 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * aux_sym_197 η) / C.card := by
  intro c x
  have aux_sym_3434 := aux_sym_10720 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ aux_sym_3434.le
  have hq : O.Lift c (c • α • aux_sym_6937 η l) fun E => c • aux_sym_10526 G G' α E := by
    simpa using (of_nnreal_lem_427 h hG hG' hα).smul h hG c
  set γ := c • α • aux_sym_6937 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * aux_sym_6937 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have aux_sym_8338 := eq_zero_of_exp_nnreal_lem_2 h hα hk eγ
  have aux_sym_5632 := aux_sym_3310 (O := O) hq.aux_sym_8338 g C (fun μ _ => (aux_sym_8338 μ).1) s
  have law := O.aux_decl_3 h hG
  have d₀ := aux_ne_zero_lem_724 g s
  have d₁ := aux_ne_zero_lem_724 g (zmod_aux s)
  have ind := lin_indep_zmod_lem_4 (aux_lem_21082 g) s
  have on := aux_lem_5305 hq.aux_sym_8338 C.card
  have off := aux_lem_11750 hq.aux_sym_8338
  have h_step_29223 := aux_lem_6493 O.Z law h d₁ off 0 1 fun μ _ => by rw [(aux_sym_8338 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_lem_17049 h hG hq, aux_lem_27662 h hG hq, aux_sym_5632, aux_eq_lem_15214, O.Z.aux_sym_2729 on off ind, h_step_29223,
      aux_lem_6493 O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(aux_sym_8338 μ).2.1]; ring,
      aux_lem_6493 O.Z law h d₀ hq.aux_sym_8338 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist_nnreal_of_zmod_lem h hG hq, aux_sym_5632, ← aux_sym_4274 (O.Z.F (_ • γ) _), ← aux_sym_7334 O.Z d₁,
      dist_of_lin_indep_zmod_lem O.Z ind on off (hq.aux_sym_8338.smul _) aux_lem_25878, aux_sym_7334 O.Z d₁, ← aux_sym_2804, h_step_29223,
      dist_lem_12 O.Z law h d₀ on (hq.aux_sym_8338.smul _) 0 (-1) fun μ _ => by simp [(aux_sym_8338 μ).2.1, eγ]; ring]
    ring
  have aux_sym_5702 : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (aux_sym_197 η), h.aux_sym_5122.1, h.aux_sym_5940]) hk
  have aux_sym_5555 : (2 : ℝ) ≤ C.card := aux_sym_5702.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have aux_sym_5270 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' aux_sym_5270]
    linarith
  have aux_sym_5653 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos aux_sym_5270 aux_sym_3434).ne'
  have l₀ := of_nnreal_lem_427 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := of_nnreal_lem_427 h hG hG' (inv.trans hα)
  obtain ⟨mem, aux_sym_8744⟩ := nnreal_card_mem_of_zmod_lem h hG hq g C s
  obtain ⟨mem', h_step_44966⟩ := aux_eq_lem_14942 h hG l₀ l₁ g s
  have T := aux_sym_105 O h hG g
  rw [← (dist_eq_lem_82 h hG O.T ((aux_lem_18337 h hG g).1.smul _ _ mem) (AuxNs1563.aux_mem_lem_920 mem')).1, O.T.eq_of_nnreal_lem_456, ← AuxNs5555.aux_sym_8744, ← AuxNs5555.aux_sym_8744,
    aux_sym_8744, h_step_44966, aux_sym_7451 _ (aux_sym_4076 O γ g C s), smul_smul, inv_mul_cancel₀ aux_sym_5653, aux_sym_5632, aux_sym_7451, ← O.Z.aux_sym_3689 on _ d₀,
    ← O.Z.aux_sym_3689 off _ d₁,
    T.dist_lem_19 (T.aux_lem_12636 (aux_lem_31246 O h hG g (on.smul _) d₀) (aux_lem_31246 O h hG g (off.smul _) d₁))
      (T.aux_lem_12636 (aux_lem_31246 O h hG g l₀.aux_sym_8338 d₀) (aux_lem_31246 O h hG g l₁.aux_sym_8338 d₁))]
  have aux_sym_5940 : 0 ≤ η / C.card := div_nonneg h.aux_sym_5940.le aux_sym_5270.le
  have b₀ := dist_le_lem_59 O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.aux_sym_8338 aux_sym_5940 fun μ _ => by
    refine (aux_le_lem_6667 h aux_sym_5270 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (aux_sym_8338 μ).2.1]
    field_simp
    ring
  have b₁ := dist_le_lem_59 O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.aux_sym_8338 aux_sym_5940 fun μ _ => by
    refine (aux_le_lem_6667 h aux_sym_5270 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (aux_sym_8338 μ).2.2]
    ring
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.aux_sym_5940.le (Real.sqrt_nonneg _)) aux_sym_5270.le)).1 ?_
  rw [dist_of_lin_indep_zmod_lem O.Z ind (on.smul _) (off.smul _) l₀.aux_sym_8338 l₁.aux_sym_8338]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt aux_sym_6643, Real.sq_sqrt (by linarith)]
  ring

theorem of_zmod_finset_lem_2 {q : aux_sym_6687 W (j + 1)} (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := zmodDef_68 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) g
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η) := by
  intro Φ
  have law := O.aux_decl_3 h hG
  have ψ' := aux_lem_6037 (p := p) (η := η) (l := l) C.card
  have aux_sym_8999 : 0 ≤ aux_sym_231 η l := mul_nonneg (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_5940])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • aux_sym_18 η l) (aux_decl_102 g v))
      (O.Z.F ((C.card : ℝ≥0) • nnrealIndicatorDef_5 η l C.card) (aux_decl_102 g v)) ≤ 2 * aux_sym_231 η l * √(aux_sym_197 η) := fun v => dist_le_lem_59 O.Z law h (aux_ne_zero_lem_724 g v) (hq.aux_sym_8338.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (aux_eq_zero_lem_1827 h C.card hμ).2.1
  have aux_sym_3265 : dist (aux_sym_4076 O (aux_sym_18 η l) g C s) (aux_sym_4076 O (nnrealIndicatorDef_5 η l C.card) g C s) ≤ 2 * aux_sym_231 η l * √(aux_sym_197 η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (dist_sum_le_lem_34 _ s).trans (by rw [Finset.sum_empty]; positivity)
    have aux_sym_5270 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (dist_sum_le_lem_34 C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * aux_sym_231 η l * √(aux_sym_197 η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.aux_sym_3689 hq.aux_sym_8338 _ (aux_ne_zero_lem_724 g v), O.Z.aux_sym_3689 ψ' _ (aux_ne_zero_lem_724 g v), aux_sym_10020.dist_eq_of_nnreal_lem] at this
      rwa [le_div_iff₀' aux_sym_5270]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ aux_sym_5270.ne']
  have han : dist (aux_sym_4076 O (nnrealIndicatorDef_5 η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • nnrealIndicatorDef_5 η l C.card) (aux_decl_102 g s)) ≤
      aux_sym_231 η l * √(aux_sym_197 η) + aux_sym_231 η l * √(aux_sym_197 η) := by
    rw [aux_sym_3310 ψ' g C fun μ hμ => (aux_eq_zero_lem_1827 h C.card hμ).1, ← aux_sym_4274 (O.Z.F (_ • _) _),
      ← aux_sym_7334 O.Z (aux_ne_zero_lem_724 g (zmod_aux s))]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add
      (dist_le_lem_59 O.Z law h (aux_ne_zero_lem_724 g s) (aux_lem_5305 ψ' _) (ψ'.smul _) aux_sym_8999 fun μ hμ => by
        simpa using (aux_eq_zero_lem_1827 h C.card hμ).2.2.1)
      (dist_le_lem_59 O.Z law h (aux_ne_zero_lem_724 g _) (aux_lem_11750 ψ') aux_lem_25878 aux_sym_8999 fun μ hμ =>
        (aux_eq_zero_lem_1827 h C.card hμ).2.2.2))
  have aux_sym_843 : 6 * aux_sym_231 η l ≤ 7 * l := by rw [aux_sym_231]; nlinarith [h.aux_sym_1247, h.aux_sym_2271]
  rw [dist_nnreal_of_zmod_lem h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three aux_sym_3265 han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right aux_sym_843 (Real.sqrt_nonneg (aux_sym_197 η))]

end aux_sym_4249.aux_sym_1256.AuxNs1557
