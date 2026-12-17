module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open aux_sym_4157 WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def weierstrassComplexDef_15 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def weierstrassComplexDef_34 (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * weierstrassComplexDef_15 W L z - W.a₃) / 2

private lemma aux_sym_8791 (hL : weierstrassComplexDef_10 W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (weierstrassComplexDef_15 W L z) (weierstrassComplexDef_34 W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [weierstrassComplexDef_34, weierstrassComplexDef_15, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma eq_of_complex_lem_406 (s z : ℂ) :
    W.toAffine.negY (weierstrassComplexDef_15 W L z) (weierstrassComplexDef_34 W L s z) = weierstrassComplexDef_34 W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, weierstrassComplexDef_34]
  ring

private lemma aux_eq_lem_1840 (hL : weierstrassComplexDef_10 W L) {φ : ℂ →+ W.toAffine.Point}
    (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (weierstrassComplexDef_15 W L z) (weierstrassComplexDef_34 W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((aux_sym_5181 z).1 hφ) hz
  · have hxz : x = weierstrassComplexDef_15 W L z := by simpa [hφ, Point.xRep, weierstrassComplexDef_15] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (aux_sym_8791    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [eq_of_complex_lem_406] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : weierstrassComplexDef_10 W L) {φ : ℂ →+ W.toAffine.Point}
  (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL aux_sym_5181 hx

private lemma ne_of_complex_lem_9 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : weierstrassComplexDef_15 W L z ≠ weierstrassComplexDef_15 W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hz
  obtain ⟨t, -, h', ht⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((aux_sym_5181 _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((aux_sym_5181 _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma aux_eq_zero_lem_3 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, aux_sym_4074, h, hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (aux_sym_5181 _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, eq_of_complex_lem_406] at e
  have hy := e.2
  simp only [weierstrassComplexDef_34] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * aux_sym_4074

private lemma aux_ne_zero_lem_352 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hz
  refine h2 ((aux_sym_5181 _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [eq_of_complex_lem_406]
  simp only [weierstrassComplexDef_34, h0, mul_zero]

private lemma weierstrass_of_complex_lem_4 {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (weierstrassComplexDef_15 W L z) (weierstrassComplexDef_34 W L s z) h)
    (ht : φ w = .some (weierstrassComplexDef_15 W L w) (weierstrassComplexDef_34 W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have aux_sym_8036 := ne_of_complex_lem_9 hL aux_sym_5181 hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne aux_sym_8036] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne aux_sym_8036] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne aux_sym_8036, addX] at e1 e2
  have hd : weierstrassComplexDef_15 W L z - weierstrassComplexDef_15 W L w ≠ 0 := sub_ne_zero.2 aux_sym_8036
  generalize hl₁ : (weierstrassComplexDef_34 W L s z - weierstrassComplexDef_34 W L t w) / (weierstrassComplexDef_15 W L z - weierstrassComplexDef_15 W L w) = l₁
    at e1
  generalize hl₂ : (weierstrassComplexDef_34 W L s z - W.toAffine.negY (weierstrassComplexDef_15 W L w) (weierstrassComplexDef_34 W L t w)) /
    (weierstrassComplexDef_15 W L z - weierstrassComplexDef_15 W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [eq_of_complex_lem_406] at hl₂
  simp only [weierstrassComplexDef_34, weierstrassComplexDef_15] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def auxDef_7956 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma of_complex_lem_723 (w : ℂ) : (auxDef_7956 L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma aux_sym_2035 (w : ℂ) : IsConnected (auxDef_7956 L w)ᶜ :=
  (of_complex_lem_723 w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : weierstrassComplexDef_10 W L) {φ : ℂ →+ W.toAffine.Point}
  (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL aux_sym_5181 hx

private lemma eq_of_complex_lem_195 {w : ℂ} (hw : w ∉ L.lattice) (aux_sym_5848 : w + w ∉ L.lattice) {a b aux_sym_6198 aux_sym_6682 : ℂ}
    (ha : a ∈ (auxDef_7956 L w)ᶜ) (hb : b ∈ (auxDef_7956 L w)ᶜ) {h h'}
    (hsa : φ a = .some (weierstrassComplexDef_15 W L a) (weierstrassComplexDef_34 W L aux_sym_6198 a) h)
    (aux_sym_8090 : φ b = .some (weierstrassComplexDef_15 W L b) (weierstrassComplexDef_34 W L aux_sym_6682 b) h') : aux_sym_6198 = aux_sym_6682 := by
  obtain ⟨t, aux_sym_4050, h₀, ht⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hw
  have h_step_37359 := aux_ne_zero_lem_352 hL aux_sym_5181 hx hw aux_sym_5848
  have h_step_25680 : ∀ {z}, z ∈ (auxDef_7956 L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [auxDef_7956, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (auxDef_7956 L w)ᶜ →
      φ z = .some (weierstrassComplexDef_15 W L z) (weierstrassComplexDef_34 W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨aux_sym_10234, hz2, hz3, h_step_10556⟩ := h_step_25680 hz
    have hQ := aux_ne_zero_lem_352 hL aux_sym_5181 hx aux_sym_10234 h_step_10556
    simp only [f, weierstrass_of_complex_lem_4 hL aux_sym_5181 hx aux_sym_10234 hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (auxDef_7956 L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (h_step_25680 hz).1) fun z hz => aux_ne_zero_lem_352 hL aux_sym_5181 hx (h_step_25680 hz).1 (h_step_25680 hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (h_step_25680 hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (h_step_25680 hz).2.1)
    · exact (hP.mono fun z hz => (h_step_25680 hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (auxDef_7956 L w)ᶜ := by
    intro z hz
    obtain ⟨s, aux_sym_4074, h'', hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx (h_step_25680 hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * aux_sym_4074 + L.derivWeierstrassP w ^ 2 * aux_sym_4050
  have key : f a = f b := by
    rcases (aux_sym_2035 w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => h_step_37359 with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb aux_sym_8090] at key
  have aux_sym_9449 : t ≠ 0 := by rintro rfl; norm_num at aux_sym_4050
  exact mul_right_cancel₀ aux_sym_9449 (mul_right_cancel₀ h_step_37359 key)

private lemma eq_of_complex_lem_761 {a b aux_sym_6198 aux_sym_6682 : ℂ} (ha : a ∉ L.lattice) (aux_sym_2090 : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (weierstrassComplexDef_15 W L a) (weierstrassComplexDef_34 W L aux_sym_6198 a) h)
    (aux_sym_8090 : φ b = .some (weierstrassComplexDef_15 W L b) (weierstrassComplexDef_34 W L aux_sym_6682 b) h') : aux_sym_6198 = aux_sym_6682 := by
  obtain ⟨u, hu⟩ := (((of_complex_lem_723 (L := L) a).union (of_complex_lem_723 b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, auxDef_7956, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, h_step_6109, hu2⟩, -, aux_sym_1520, h_step_6804, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (auxDef_7956 L u)ᶜ := by
    intro c hc aux_sym_514 hm hp
    simp only [Set.mem_compl_iff, auxDef_7956, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, aux_sym_514⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact eq_of_complex_lem_195 hL aux_sym_5181 hx hu1 hu2 (hmem ha aux_sym_2090 hua h_step_6109) (hmem hb hb2 aux_sym_1520 h_step_6804) hsa aux_sym_8090

end Group

private lemma weierstrass_complex_iff_lem_2 (hL : weierstrassComplexDef_10 W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (aux_sym_5181 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (h_step_4507 : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (weierstrassComplexDef_15 W L z₀) (weierstrassComplexDef_34 W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, aux_sym_5181, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx hz
  have hy : weierstrassComplexDef_34 W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [weierstrassComplexDef_34, weierstrassComplexDef_15, aux_eq_zero_lem_3 hL aux_sym_5181 hx hz hz2]
    · rw [eq_of_complex_lem_761 hL aux_sym_5181 hx hz hz2 hz₀ h_step_4507 hs e₀]
      simp [weierstrassComplexDef_34, weierstrassComplexDef_15]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem aux_lem_17015 : auxDef_13195 := by
  intro h_step_26352 W L hL
  obtain ⟨φ, hsurj, aux_sym_5181, hx⟩ := h_step_26352 W L hL
  obtain ⟨z₀, hz₀⟩ := (aux_sym_2035 (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, auxDef_7956, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨aux_sym_10234, -, -, hz2⟩ := hz₀
  obtain ⟨s, aux_sym_4074, h, hs⟩ := aux_eq_lem_1840 hL aux_sym_5181 hx aux_sym_10234
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination aux_sym_4074) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact weierstrass_complex_iff_lem_2 hL hsurj aux_sym_5181 hx aux_sym_10234 hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine weierstrass_complex_iff_lem_2 hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) aux_sym_10234 hz2 ?_
    · simp [hz]
    · simp [aux_sym_5181]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (weierstrassComplexDef_15 W L z₀) (weierstrassComplexDef_34 W L (-1) z₀) = weierstrassComplexDef_34 W L 1 z₀ := by
        rw [eq_of_complex_lem_406, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end AuxNs3019.AuxNs6114.AuxNs791
