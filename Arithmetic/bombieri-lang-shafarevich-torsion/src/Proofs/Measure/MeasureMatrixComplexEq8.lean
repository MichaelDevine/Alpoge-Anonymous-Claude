import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Calculus.DerivTendstoEventually

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

namespace aux_sym_1518

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem aux_lem_15280 (X Y : E n →L[ℝ] E n) : G.aux_sym_1508 (X - Y) = G.aux_sym_1508 X - G.aux_sym_1508 Y := by
  unfold AuxNs3443.aux_sym_1508
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem aux_le_lem_6189 : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.aux_sym_1508 X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖aux_sym_9322 j‖ * ‖G.a' j‖ + c * ‖aux_sym_4629 (aux_sym_9322 j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.aux_sym_1508 X‖ ≤ ∑ j, (c * ‖aux_sym_9322 j‖ * ‖G.a' j‖ + c * ‖aux_sym_4629 (aux_sym_9322 j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold AuxNs3443.aux_sym_1508
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem complex_eq_lem_550 {Z₀ Z : AuxNs6851 n} (K₀ : AuxNs400 G Z₀) (K : AuxNs400 G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : AuxStruct121 n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • aux_decl_454 e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (aux_decl_454 e e' Y₁ u)) c y + G.rep (K₀.ι (aux_decl_454 e e' Y₂ u)) c y) := by
  simp only [AuxNs3443.rep, aux_decl_454, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : detNormDef) (h3 : complexSumDef_33) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.aux_sym_1508 X * G.Γ P = G.aux_sym_1508 (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.aux_sym_1508 X = G.aux_sym_1508 (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem aux_sym_296 (h2 : detNormDef) (h3 : complexSumDef_33) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : aux_sym_19 X = aux_sym_19 M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.aux_sym_1211 M * G.Γ P') w + (G.Γ A' * G.complexDef_100 M * G.Γ P') w) =
      (-I) • G.aux_sym_1508 (P * aux_sym_5531 n * A - P' * aux_sym_5531 n * A' - P' * (aux_sym_5531 n * X - X * aux_sym_5531 n) * A') w := by
  have hN : G.N = (-I) • G.aux_sym_1508 (aux_sym_5531 n) := (h3 n V G).2.2.2.2.1
  have hk : G.aux_sym_1211 M = G.aux_sym_1211 X := by unfold AuxNs3443.aux_sym_1211; rw [hX]
  have hk' : G.complexDef_100 M = G.complexDef_100 X := by unfold AuxNs3443.complexDef_100; rw [hX]
  have h5 : (-I) • G.aux_sym_1508 (aux_sym_5531 n * X - X * aux_sym_5531 n) = (2 : ℂ) • (G.aux_sym_1211 X + G.complexDef_100 X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have aux_sym_9003 : G.Γ A * G.N * G.Γ P = (-I) • G.aux_sym_1508 (P * aux_sym_5531 n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have aux_sym_6212 : G.Γ A' * G.N * G.Γ P' = (-I) • G.aux_sym_1508 (P' * aux_sym_5531 n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have aux_sym_2337 : (2 : ℂ) • (G.Γ A' * G.aux_sym_1211 X * G.Γ P' + G.Γ A' * G.complexDef_100 X * G.Γ P') =
      (-I) • G.aux_sym_1508 (P' * (aux_sym_5531 n * X - X * aux_sym_5531 n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have aux_sym_4882 : (2 : ℂ) • ((G.Γ A' * G.aux_sym_1211 X * G.Γ P') w + (G.Γ A' * G.complexDef_100 X * G.Γ P') w) =
      (-I) • G.aux_sym_1508 (P' * (aux_sym_5531 n * X - X * aux_sym_5531 n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) aux_sym_2337
  rw [hk, hk', aux_sym_4882, aux_sym_9003, aux_sym_6212, aux_lem_15280, aux_lem_15280]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem deriv_eq_of_complex_norm_lem (h : AuxStruct228) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → AuxNs6851 n} {Z₀ : AuxNs6851 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : AuxStruct121 n Z₀.M} {c : ∀ t : O, AuxStruct121 n (Z t).M}
    {φ : E n × B → E n} (hm : ComplexStruct2 O Z Z₀ Φ μ 𝓢) (hl : AuxNs245 O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : AuxNs400 G Z₀}
    {K : ∀ t, AuxNs400 G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, auxDef_10329 K₀ (K t) (Φ t) (e t) ∧ auxDef_10329 (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).aux_decl_536 X a → ∀ u, G.rep (K₀.ι (aux_decl_454 (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.complexDef_488 a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have aux_sym_5826 : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target aux_sym_5826
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv aux_sym_5826
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : auxDef_11905 (Φ ⟨t, ht⟩) := (h.aux_sym_9435 n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : detDef_3 c₀ := ((h.D1 n Z₀).1 c₀ hl.fld_224).1
  have st : detDef_3 (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.aux_sym_5811 ⟨t, ht⟩)).1
  have aux_sym_6682 : detDef_3 (aux_decl_16 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.aux_sym_918 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (aux_decl_16 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold aux_decl_16
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : aux_decl_16 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : aux_sym_79 c₀ (aux_decl_16 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold aux_sym_79
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 aux_sym_6682 _ ⟨hx, hxb⟩).2.2.2.2.1
  have aux_sym_1247 := ((h.D1 n Z₀).2.2.2.1 _ c₀ aux_sym_6682 s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 aux_sym_1247
  refine ⟨aux_sym_79 (aux_decl_16 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, aux_sym_1247, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.aux_sym_7320 n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end aux_sym_1518

theorem aux_lem_6686 : AuxStruct228 → complexDef_235 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.aux_sym_1637 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.fld_224).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, aux_sym_2511⟩ := aux_sym_1518.aux_le_lem_6189 G
  obtain ⟨hA, hA'⟩ := h.aux_sym_1489 n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := aux_sym_1518.deriv_eq_of_complex_norm_lem h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [DerivTendstoNs.aux_lem_17624 hl.isOpen hA hu (aux_sym_5531 n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub aux_sym_1386).2
  obtain ⟨P, p1, p2, h_step_26073, hP⟩ := aux_sym_1518.deriv_eq_of_complex_norm_lem h hm hl hp t ht y aux_sym_1386
  obtain ⟨P', p1', p2', hPs, hP'⟩ := aux_sym_1518.deriv_eq_of_complex_norm_lem h hm hl hp s hs y aux_sym_5010
  obtain ⟨X, hX1, hX2⟩ := hl.aux_sym_2737 ⟨s, hs⟩ y (t - s) aux_sym_5010
  have hb : ‖P * aux_sym_5531 n * fderiv ℝ (fun y' => φ (y', t)) y - P' * aux_sym_5531 n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (aux_sym_5531 n * X - X * aux_sym_5531 n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) aux_sym_5010).2 (t - s)).2.symm)
  have aux_sym_5446 : ∀ r, (K r).aux_decl_536 (K r).P.N fun _ => G.N := fun r =>
    (h.AuxNs4719 n V G (Z r) (K r)).1 _ ((h.aux_sym_753 n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have aux_sym_2730 := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.aux_sym_9435 n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.aux_sym_753 n V G (Z t)).2.2.1 _ (hl.aux_sym_5811 ⟨t, ht⟩) _ h_step_26073
  have d2 := (h.aux_sym_753 n V G (Z s)).2.2.1 _ (hl.aux_sym_5811 ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (aux_sym_5446 t) u
  have e2 := hP' _ _ (aux_sym_5446 s) u
  have aux_sym_7858 := hP' _ _ aux_sym_2730.1 u
  have aux_sym_755 := hP' _ _ aux_sym_2730.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at aux_sym_7858
  rw [(d2.2.2.2.2.2.2.1 _).2] at aux_sym_755
  have key := aux_sym_1518.complex_eq_lem_550 G K₀ (K s) (aux_decl_454 (e t) (e' t) (K t).P.N) (aux_decl_454 (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).aux_sym_1211 (μ s (t - s))) ((K s).complexDef_100 (μ s (t - s))) u c₀ y
  rw [e1, e2, aux_sym_7858, aux_sym_755] at key
  have aux_sym_4918 := key.trans (aux_sym_1518.aux_sym_296 G h.G2 h.aux_sym_8878 p1 p2 p1' p2' hX1 _)
  refine (congrArg norm aux_sym_4918).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((aux_sym_2511 _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end aux_sym_7646.aux_sym_8701
