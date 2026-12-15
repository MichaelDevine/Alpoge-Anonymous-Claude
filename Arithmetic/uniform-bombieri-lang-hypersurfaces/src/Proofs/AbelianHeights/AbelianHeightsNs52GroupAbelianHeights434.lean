module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open AbcStatement WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def abelianHeightsDef_434 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def derivDef_130 (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * abelianHeightsDef_434 W L z - W.a₃) / 2

private lemma abelian_heights_prop_lem_590 (hL : IsAbelianHeightsEqPred336 W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (abelianHeightsDef_434 W L z) (derivDef_130 W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [derivDef_130, abelianHeightsDef_434, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma abelian_heights_eq_lem_1234 (s z : ℂ) :
    W.toAffine.negY (abelianHeightsDef_434 W L z) (derivDef_130 W L s z) = derivDef_130 W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, derivDef_130]
  ring

private lemma abelian_heights_exists_lem_22 (hL : IsAbelianHeightsEqPred336 W L) {φ : ℂ →+ W.toAffine.Point}
    (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (abelianHeightsDef_434 W L z) (derivDef_130 W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((det_exists_lem_30 z).1 hφ) hz
  · have hxz : x = abelianHeightsDef_434 W L z := by simpa [hφ, Point.xRep, abelianHeightsDef_434] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (abelian_heights_prop_lem_590    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [abelian_heights_eq_lem_1234] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : IsAbelianHeightsEqPred336 W L) {φ : ℂ →+ W.toAffine.Point}
  (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL det_exists_lem_30 hx

private lemma abelian_heights_ne_lem_30 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : abelianHeightsDef_434 W L z ≠ abelianHeightsDef_434 W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hz
  obtain ⟨t, -, h', ht⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((det_exists_lem_30 _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((det_exists_lem_30 _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma artin_galois_eq_zero_lem_2 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, det_eq_lem_132, h, hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (det_exists_lem_30 _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, abelian_heights_eq_lem_1234] at e
  have hy := e.2
  simp only [derivDef_130] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * det_eq_lem_132

private lemma combinatorics_graph_ne_zero_lem_152 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hz
  refine h2 ((det_exists_lem_30 _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [abelian_heights_eq_lem_1234]
  simp only [derivDef_130, h0, mul_zero]

private lemma deriv_eq_lem_300 {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (abelianHeightsDef_434 W L z) (derivDef_130 W L s z) h)
    (ht : φ w = .some (abelianHeightsDef_434 W L w) (derivDef_130 W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have coeff_ne_zero_of_val_lem := abelian_heights_ne_lem_30 hL det_exists_lem_30 hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne coeff_ne_zero_of_val_lem] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne coeff_ne_zero_of_val_lem] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne coeff_ne_zero_of_val_lem, addX] at e1 e2
  have hd : abelianHeightsDef_434 W L z - abelianHeightsDef_434 W L w ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  generalize hl₁ : (derivDef_130 W L s z - derivDef_130 W L t w) / (abelianHeightsDef_434 W L z - abelianHeightsDef_434 W L w) = l₁
    at e1
  generalize hl₂ : (derivDef_130 W L s z - W.toAffine.negY (abelianHeightsDef_434 W L w) (derivDef_130 W L t w)) /
    (abelianHeightsDef_434 W L z - abelianHeightsDef_434 W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [abelian_heights_eq_lem_1234] at hl₂
  simp only [derivDef_130, abelianHeightsDef_434] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def IsPrimeSpectrumAbsExistsPred6 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma abelian_heights_eq_lem_2482 (w : ℂ) : (IsPrimeSpectrumAbsExistsPred6 L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma abelian_heights_iff_lem_30 (w : ℂ) : IsConnected (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ :=
  (abelian_heights_eq_lem_2482 w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : IsAbelianHeightsEqPred336 W L) {φ : ℂ →+ W.toAffine.Point}
  (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL det_exists_lem_30 hx

private lemma abelian_heights_eq_lem_578 {w : ℂ} (hw : w ∉ L.lattice) (core_arithmetic_exists_lem_718 : w + w ∉ L.lattice) {a b polynomialRingsDef_692 artin_galois_le_lem_2234 : ℂ}
    (ha : a ∈ (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ) (hb : b ∈ (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ) {h h'}
    (hsa : φ a = .some (abelianHeightsDef_434 W L a) (derivDef_130 W L polynomialRingsDef_692 a) h)
    (finrank_le_lem_260 : φ b = .some (abelianHeightsDef_434 W L b) (derivDef_130 W L artin_galois_le_lem_2234 b) h') : polynomialRingsDef_692 = artin_galois_le_lem_2234 := by
  obtain ⟨t, polynomial_rings_eq_lem_2624, h₀, ht⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hw
  have h_mem_hyp_2872 := combinatorics_graph_ne_zero_lem_152 hL det_exists_lem_30 hx hw core_arithmetic_exists_lem_718
  have h_mem_hyp_2002 : ∀ {z}, z ∈ (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [IsPrimeSpectrumAbsExistsPred6, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ →
      φ z = .some (abelianHeightsDef_434 W L z) (derivDef_130 W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨matrix_linear_eq_lem_13028, hz2, hz3, h_step_hyp_11988⟩ := h_mem_hyp_2002 hz
    have hQ := combinatorics_graph_ne_zero_lem_152 hL det_exists_lem_30 hx matrix_linear_eq_lem_13028 h_step_hyp_11988
    simp only [f, deriv_eq_lem_300 hL det_exists_lem_30 hx matrix_linear_eq_lem_13028 hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (h_mem_hyp_2002 hz).1) fun z hz => combinatorics_graph_ne_zero_lem_152 hL det_exists_lem_30 hx (h_mem_hyp_2002 hz).1 (h_mem_hyp_2002 hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (h_mem_hyp_2002 hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (h_mem_hyp_2002 hz).2.1)
    · exact (hP.mono fun z hz => (h_mem_hyp_2002 hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (IsPrimeSpectrumAbsExistsPred6 L w)ᶜ := by
    intro z hz
    obtain ⟨s, det_eq_lem_132, h'', hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx (h_mem_hyp_2002 hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * det_eq_lem_132 + L.derivWeierstrassP w ^ 2 * polynomial_rings_eq_lem_2624
  have key : f a = f b := by
    rcases (abelian_heights_iff_lem_30 w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => h_mem_hyp_2872 with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb finrank_le_lem_260] at key
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; norm_num at polynomial_rings_eq_lem_2624
  exact mul_right_cancel₀ matrix_linear_exists_lem_1318 (mul_right_cancel₀ h_mem_hyp_2872 key)

private lemma abelian_heights_eq_lem_2222 {a b polynomialRingsDef_692 artin_galois_le_lem_2234 : ℂ} (ha : a ∉ L.lattice) (matrix_linear_eq_lem_2406 : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (abelianHeightsDef_434 W L a) (derivDef_130 W L polynomialRingsDef_692 a) h)
    (finrank_le_lem_260 : φ b = .some (abelianHeightsDef_434 W L b) (derivDef_130 W L artin_galois_le_lem_2234 b) h') : polynomialRingsDef_692 = artin_galois_le_lem_2234 := by
  obtain ⟨u, hu⟩ := (((abelian_heights_eq_lem_2482 (L := L) a).union (abelian_heights_eq_lem_2482 b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, IsPrimeSpectrumAbsExistsPred6, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, h_eventually_hyp_24, hu2⟩, -, combinatoricsGraphDef_132, h_eventually_hyp_30, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (IsPrimeSpectrumAbsExistsPred6 L u)ᶜ := by
    intro c hc norm_le_lem_26 hm hp
    simp only [Set.mem_compl_iff, IsPrimeSpectrumAbsExistsPred6, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, norm_le_lem_26⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact abelian_heights_eq_lem_578 hL det_exists_lem_30 hx hu1 hu2 (hmem ha matrix_linear_eq_lem_2406 hua h_eventually_hyp_24) (hmem hb hb2 combinatoricsGraphDef_132 h_eventually_hyp_30) hsa finrank_le_lem_260

end Group

private lemma surj_iff_lem_8 (hL : IsAbelianHeightsEqPred336 W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (det_exists_lem_30 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (h_step_hyp_5118 : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (abelianHeightsDef_434 W L z₀) (derivDef_130 W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, det_exists_lem_30, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx hz
  have hy : derivDef_130 W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [derivDef_130, abelianHeightsDef_434, artin_galois_eq_zero_lem_2 hL det_exists_lem_30 hx hz hz2]
    · rw [abelian_heights_eq_lem_2222 hL det_exists_lem_30 hx hz hz2 hz₀ h_step_hyp_5118 hs e₀]
      simp [derivDef_130, abelianHeightsDef_434]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem abelian_heights_eq_lem_1668 : IsAbelianHeightsEqPred1108 := by
  intro h_subset_hyp_140 W L hL
  obtain ⟨φ, hsurj, det_exists_lem_30, hx⟩ := h_subset_hyp_140 W L hL
  obtain ⟨z₀, hz₀⟩ := (abelian_heights_iff_lem_30 (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, IsPrimeSpectrumAbsExistsPred6, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨matrix_linear_eq_lem_13028, -, -, hz2⟩ := hz₀
  obtain ⟨s, det_eq_lem_132, h, hs⟩ := abelian_heights_exists_lem_22 hL det_exists_lem_30 hx matrix_linear_eq_lem_13028
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination det_eq_lem_132) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact surj_iff_lem_8 hL hsurj det_exists_lem_30 hx matrix_linear_eq_lem_13028 hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine surj_iff_lem_8 hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) matrix_linear_eq_lem_13028 hz2 ?_
    · simp [hz]
    · simp [det_exists_lem_30]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (abelianHeightsDef_434 W L z₀) (derivDef_130 W L (-1) z₀) = derivDef_130 W L 1 z₀ := by
        rw [abelian_heights_eq_lem_1234, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
