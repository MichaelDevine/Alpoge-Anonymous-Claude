import Proofs.Measure.MeasurableLinearMapComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3200
open Metric Filter Topology Set

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a * τ < b :=
  ((continuous_const_mul a).continuousAt.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds

namespace aux_sym_5458
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : aux_sym_5458 G X e d)

def aux_sym_4292 (f : X → ℂ) : Prop := ∀ (g : G) i, DifferentiableOn ℂ (fun a => f (g • S.ψ i a)) (ball 0 1)
structure aux_sym_1473 (Ω : Set X) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (L : ι → Set X) (aux_sym_2504 : ι → G → Prop) (f : ι → X → ℂ) : Prop where
  fr : ∀ a h, aux_sym_2504 a h → ∀ x, h • x ∈ L a ↔ x ∈ S.Λ (s a)
  cls : ∀ a, ∀ x ∈ L a, ∃ h, h • S.y = x ∧ aux_sym_2504 a h
  den : ∀ h : G, h • S.y ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ u ∈ S.N r, aux_sym_2504 a (h * u)
  aux_sym_5198 : ∀ h : G, h • S.y ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ∀ u ∈ S.N η, ∀ v ∈ S.N η, aux_sym_2504 a (h * u) → aux_sym_2504 b (h * v) →
    ∀ x ∈ L a ∩ L b, S.q (h • S.y) x ≤ η → ∃ x' ∈ L a ∩ L b, S.q x x' ≤ r ∧ f a x' = f b x'
  aux_sym_5811 : ∀ a, S.aux_sym_4292 (f a)

section
variable {S} {Ω : Set X} {η r : ℝ} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {aux_sym_2504 : ι → G → Prop} {f : ι → X → ℂ}
theorem aux_sym_4292.aux_sym_192 {f : X → ℂ} (hf : S.aux_sym_4292 f) (h : G) : S.aux_sym_4292 fun x => f (h • x) := fun g i => by
  simpa only [mul_smul] using hf (h * g) i
theorem aux_sym_1473.aux_sym_192 (W : S.aux_sym_1473 Ω η r s L aux_sym_2504 f) (h : G) {m : X → ℂ} (hm : S.aux_sym_4292 m) : S.aux_sym_1473 {x | h • x ∈ Ω} η r s
    (fun a => {x | h • x ∈ L a}) (fun a g => aux_sym_2504 a (h * g)) fun a x => f a (h • x) * m x where
  fr a g hg x := by rw [← W.fr a _ hg, mul_smul]; rfl
  cls a x hx := by
    obtain ⟨g, e, hg⟩ := W.cls a _ hx
    exact ⟨h⁻¹ * g, by rw [mul_smul, e, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
  den g hg i := by simpa only [mul_assoc] using W.den (h * g) (by rwa [mul_smul]) i
  aux_sym_5198 g hg a b ha hb u hu v aux_sym_6589 fa fb x hx hq := by
    obtain ⟨z, hz, h1, h2⟩ := W.aux_sym_5198 (h * g) (by rwa [mul_smul]) a b ha hb u hu v aux_sym_6589 (by rwa [mul_assoc]) (by rwa [mul_assoc])
      (h • x) hx (by rwa [mul_smul, S.aux_sym_2212])
    obtain ⟨z, rfl⟩ : ∃ z', z = h • z' := ⟨h⁻¹ • z, by simp⟩
    exact ⟨z, hz, by rwa [S.aux_sym_2212] at h1, by rw [h2]⟩
  aux_sym_5811 a g i := (((W.aux_sym_5811 a).aux_sym_192 h) g i).mul (hm g i)
theorem aux_sym_1473.aux_sym_283 (W : S.aux_sym_1473 Ω η r s L aux_sym_2504 f) {a : ι} {g : G} (h : aux_sym_2504 a g) : g • S.y ∈ L a := (W.fr a g h _).2 (S.aux_mem_lem_494 _)
theorem aux_sym_1473.aux_decl_55 (W : S.aux_sym_1473 Ω η r s L aux_sym_2504 f) {a : ι} {x z : X} {τ σ : ℝ} (hx : x ∈ L a) (hz : z ∈ L a) (t0 : 0 < τ) (t1 : τ ≤ 1)
    (s1 : σ < 1) (hb : ∀ w ∈ L a, S.q x w ≤ τ → ‖f a w‖ ≤ 1) (h : S.c * S.q x z ≤ σ * τ) : ‖f a z - f a x‖ ≤ 2 * σ := by
  obtain ⟨g, rfl, hg⟩ := W.cls a x hx
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  rw [S.aux_sym_2212] at h
  have l : σ * τ < τ := by nlinarith
  obtain ⟨b, hb', rfl⟩ := S.dist_fld _ z ((W.fr a g hg z).1 hz) (by linarith)
  have n := (S.aux_sym_1807 _ b hb').2.2.1.trans h
  have := aux_sym_2220 ((W.aux_sym_5811 a g (s a)).mono (ball_subset_ball t1)) (M := 1) (z := b) (fun p hp => by
    obtain ⟨p1, -, -, aux_sym_2364⟩ := S.aux_sym_1807 _ p (ball_subset_ball t1 hp)
    exact hb _ ((W.fr a g hg _).2 p1) (by rw [S.aux_sym_2212]; exact aux_sym_2364.trans (mem_ball_zero_iff.1 hp).le))
    (mem_ball_zero_iff.2 (n.trans_lt l))
  rw [S.aux_sym_2052, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_left n (by positivity)).trans (le_of_eq ?_))
  field_simp
end

variable [ContinuousMul G] {η : ℝ}
omit S in
theorem split {O : Set G} (h : O ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, v * w ∈ O :=
  let ⟨V, h1, h2⟩ := exists_nhds_one_split h
  ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 h1, fun v a w b => h2 v (interior_subset a) w (interior_subset b)⟩

theorem aux_sym_78 (hη : 0 < η) : ∃ C ≥ 1, ∃ N ≥ 0, ∃ ρ₀ > 0, ∀ r ρ : ℝ, 0 ≤ r → S.c * r ≤ ρ → ρ ≤ ρ₀ →
    ∀ Ω (ι : Type) s L aux_sym_2504 (f : ι → X → ℂ) (ε : ℝ), S.aux_sym_1473 Ω η r s L aux_sym_2504 f → S.y ∈ Ω → 0 ≤ ε →
    (∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ C * ρ → S.q S.y z ≤ C * ρ → ‖f a z - f a x‖ ≤ ε) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ N * ε := by
  have c0 := S.aux_sym_65
  have c1 := S.c1
  obtain ⟨T, aux_sym_8380, O, hO, hT⟩ := S.aux_sym_2787
  obtain ⟨V, aux_sym_7121, aux_sym_9435, hV⟩ := split (inter_mem hO (S.nb.mem_of_mem hη))
  obtain ⟨r₀, aux_sym_6612, hr⟩ := S.nb.mem_iff.1 (aux_sym_7121.mem_nhds aux_sym_9435)
  have op : ∀ κ : G, IsOpen {g | κ⁻¹ * g ∈ V} := fun κ => aux_sym_7121.preimage (continuous_const_mul _)
  obtain ⟨δ, δ0, hδ⟩ := S.aux_decl_349 (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => op κ) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) hg (by simpa using aux_sym_9435)
  have aux_sym_1123 : IsCompact {g : G | g • S.y = S.y} := S.cp.of_isClosed_subset (by
    simpa only [S.aux_sym_6386] using isClosed_le S.qc (continuous_const (y := 0))) fun g (hg : _ = _) => by simp [hg, S.aux_sym_154]
  obtain ⟨N, aux_sym_3759, hN⟩ := aux_decl_49 aux_sym_1123 S.cn (one_smul G S.y) (fun κ => {g | κ⁻¹ * g ∈ V}) fun κ _ =>
    (op κ).mem_nhds (by simpa using aux_sym_9435)
  have C1 : 1 ≤ S.c * (2 * T + 1) := by nlinarith [mul_pos c0 aux_sym_8380]
  refine ⟨_, C1, 8 + 8 * N, by positivity, min δ (min r₀ (min 1 η / (2 * T))), by positivity,
    fun r ρ h0 h1 h2 Ω ι s L aux_sym_2504 f ε W hy e0 ho => ?_⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity), le_min_iff] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  have aux_sym_10106 : r ≤ ρ := by nlinarith
  have h7 : ρ ≤ S.c * (2 * T + 1) * ρ := by nlinarith
  have h_step_15507 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.aux_sym_2212 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ O ∩ S.N η ∧ aux_sym_2504 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨⟨a1, a2⟩, a3, aux_sym_6438⟩ ⟨⟨aux_sym_8407, aux_sym_6691⟩, aux_sym_5404, aux_sym_9087⟩ aux_sym_6198 aux_sym_6682 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ aux_sym_8407
    simp only [mul_smul, smul_left_cancel_iff, h_step_15507 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' : S.q S.y (g • x) ≤ ρ * (2 * T) := by nlinarith
    obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_9490, aux_sym_4648⟩ := W.aux_sym_5198 κ (hκ.symm ▸ hy) a b aux_sym_6198 aux_sym_6682 _ a2 _ aux_sym_6691 (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (aux_sym_6198 ▸ hx), e ▸ (W.fr b g' aux_sym_5404 z).2 (aux_sym_6682 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_step_39768 : S.q S.y w ≤ S.c * (2 * T + 1) * ρ := (S.aux_sym_626 _ (g • x) _ (by linarith)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w aux_sym_3055 _ (W.aux_sym_283 a3) h_step_39768 (aux_sym_6438.trans h7)
    have aux_sym_8753 := ho b _ (W.aux_sym_283 aux_sym_5404) w aux_sym_2416 (aux_sym_9087.trans h7) h_step_39768
    rw [← aux_sym_4648] at aux_sym_8753
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ V → P κ a g := fun p hp i => by
    obtain ⟨a, aux_sym_6198, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, aux_sym_6198, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (hr (S.nm (aux_sym_10106.trans h3) hu)), fa, by
      rw [mul_smul, h_step_15507 p hp]; exact (S.aux_le_lem_108 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with aux_sym_6198 | aux_sym_6198 <;> rcases two (s b) with aux_sym_6682 | aux_sym_6682
    · obtain ⟨o, u, aux_sym_4919, h⟩ := H0 κ hκ 1
      have h := h κ (by simpa using aux_sym_9435)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h aux_sym_6198 aux_sym_4919,
        H1 κ hκ _ _ _ _ hb h aux_sym_6682 aux_sym_4919, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb aux_sym_6198 aux_sym_6682]
    · linarith [H1 κ hκ _ _ _ _ hb ha aux_sym_6682 aux_sym_6198, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, aux_sym_4919, h⟩ := H0 κ hκ 0
      have h := h κ (by simpa using aux_sym_9435)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha aux_sym_4919 aux_sym_6198,
        H1 κ hκ _ _ _ _ h hb aux_sym_4919 aux_sym_6682, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  haveI : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have aux_sym_5587 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨κ, hκ, h⟩ := mem_iUnion₂.1 (hδ g (hq.trans h2))
    have u1 := H2 κ hκ a g _ _ ⟨mul_one (κ⁻¹ * g) ▸ hV _ h _ aux_sym_9435, hg, hq⟩ (hu κ hκ κ (by simpa using aux_sym_9435))
    have aux_sym_8753 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (by positivity) (fun κ hκ p hp =>
      H2 κ hκ _ _ _ _ (hu p hp.1 κ hp.2) (hu κ hκ κ (by simpa using aux_sym_9435))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz aux_sym_1323 aux_sym_1492
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), aux_sym_5587 a x hx aux_sym_1323, aux_sym_5587 b z hz aux_sym_1492,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem aux_decl_581 (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ Ω (ι : Type) s L aux_sym_2504 (f : ι → X → ℂ),
    S.aux_sym_1473 Ω η (τ ^ 2) s L aux_sym_2504 f → ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ ε := by
  have c0 := S.aux_sym_65
  have c1 := S.c1
  obtain ⟨C, C1, N, aux_sym_3759, ρ₀, aux_sym_9724, h⟩ := S.aux_sym_78 hη
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ < 1 ∧ N * (2 * σ) ≤ ε := by
    obtain ⟨σ, ⟨a, b⟩, c⟩ := (((small 1 one_pos).and (small (N * 2) hε)).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, by linarith, by linarith⟩
  obtain ⟨δ, ⟨d1, d2⟩, (d0 : 0 < δ)⟩ := (((small C one_pos).and (small (S.c * (S.c * (2 * C))) s0)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, d0, by nlinarith, ?_⟩
  filter_upwards [small S.c d0, small δ aux_sym_9724, small 1 one_pos, self_mem_nhdsWithin] with τ t1 t2 aux_sym_9222 (t0 : 0 < τ) Ω ι s L aux_sym_2504 f W
    p hp hb a b x hx z hz aux_sym_1323 aux_sym_1492
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : C * (δ * τ) ≤ τ := by nlinarith
  have := h _ (δ * τ) (sq_nonneg τ) (by nlinarith) t2.le _ _ _ _ _ _ (2 * σ) (W.aux_sym_192 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz aux_sym_1323 aux_sym_1492 => by
      simp only [Pi.one_apply, mul_one]
      refine W.aux_decl_55 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.aux_sym_626 _ (g • x) _ (by rw [S.aux_sym_2212]; linarith)).trans ?_)) ?_
      · rw [S.aux_sym_2212]; nlinarith
      · have := S.aux_sym_626 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        have u : S.q x z ≤ S.c * (2 * C) * (δ * τ) := by nlinarith
        rw [S.aux_sym_2212]
        nlinarith [mul_le_mul_of_nonneg_left u c0.le]) a b x hx z hz (S.aux_sym_2212 g _ _ ▸ aux_sym_1323) (S.aux_sym_2212 g _ _ ▸ aux_sym_1492)
  simpa using this.trans s2
end aux_sym_5458
end aux_sym_6671.aux_sym_3200
