import Proofs.Calculus.ComplexDerivEventually14

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915
open Metric Set aux_sym_6671.aux_sym_3200
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : aux_sym_5458 G X e d)

structure AuxNs4330 (η N : ℝ) : Prop where
  aux_sym_10046 : 4 ≤ S.c
  aux_sym_4538 : e ≤ S.c
  hη : 1 ≤ S.c * η
  aux_sym_3759 : 0 ≤ N
  one : 1 ∈ S.N 0
  mul : ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → ∀ u ∈ S.N r, ∀ v ∈ S.N s, u * v ∈ S.N (r + 2 * s)
  sec : ∀ s x, 0 ≤ s → s ≤ 1 → S.q S.y x ≤ s ^ 2 → ∃ g ∈ S.N (S.c * s), g • S.y = x
  aux_sym_4629 : ∀ r, ∀ u ∈ S.N r, ∀ κ : G, κ • S.y = S.y → κ⁻¹ * u * κ ∈ S.N r
  aux_sym_1457 : ∀ (v : G → ℂ) ε, (∀ κ p : G, κ • S.y = S.y → p • S.y = S.y → κ⁻¹ * p ∈ S.N (S.c ^ 9)⁻¹ → ‖v p - v κ‖ ≤ ε) →
    ∀ p : G, p • S.y = S.y → ‖v p - v 1‖ ≤ N * ε
  aux_sym_625 : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, S.B 0 (b 0) + S.B 1 (b 1) = a ∧ ∀ i, ‖b i‖ ≤ S.c * ‖a‖
  aux_sym_6050 : ∀ i b, ‖S.B i b‖ ≤ S.c * ‖b‖

theorem aux_sym_9569 {c x : ℝ} (aux_sym_10046 : 4 ≤ c) (x0 : 0 ≤ x) {i j : ℕ} (h : i < j) : 4 * (c ^ i * x) ≤ c ^ j * x := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right aux_sym_10046 (by positivity)).trans ((pow_succ' c i).ge.trans
    (pow_le_pow_right₀ (by linarith) h))) x0
theorem aux_sym_8472 {ρ ε r : ℝ} (h0 : 0 < ρ) (hρ : S.c * S.c * (4 * ρ) ≤ 1) (aux_sym_6612 : 0 ≤ r) (r1 : S.c * r ≤ ρ) (r2 : S.c * (S.c * r) ≤ ε * ρ)
    {u : G} (hu : u ∈ S.N r) (i : Fin 2) : ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.aux_sym_65
  have c1 := S.c1
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, aux_sym_6438⟩ := S.aux_sym_1807 i a (sub ha)
    have aux_sym_6135 := aux_sym_6438.trans_lt (mem_ball_zero_iff.1 ha)
    have aux_sym_1912 := S.aux_sym_8639 r aux_sym_6612 u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.aux_sym_626 S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      refine lt_of_lt_of_le ?_ hρ
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.aux_sym_10973 a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left aux_sym_1912 c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := aux_sym_2220 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

variable {S} {η N : ℝ} (Q : AuxNs4330 S η N)
include Q
theorem AuxNs4330.aux_sym_7793 : ∃ ρ > 0, ρ ≤ 1 ∧ S.c * S.c * (4 * ρ) ≤ 1 ∧ S.c ^ 3 * ρ = 1 := by
  have c0 := S.aux_sym_65
  obtain ⟨ρ, h0, h⟩ : ∃ ρ > 0, S.c ^ 3 * ρ = 1 := ⟨(S.c ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  exact ⟨ρ, h0, by linarith [aux_sym_9569 Q.aux_sym_10046 h0.le (show 0 < 3 by omega)], by linarith [aux_sym_9569 Q.aux_sym_10046 h0.le (show 2 < 3 by omega)], h⟩
theorem AuxNs4330.aux_sym_2787 {r : ℝ} (aux_sym_6612 : 0 ≤ r) (h_step_21241 : S.c ^ 8 * r ≤ 1) : ∀ u ∈ S.N r, ∀ v ∈ S.N r, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ S.c ^ 4 * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := fun u mu v mv => by
  have c0 := S.aux_sym_65
  have aux_sym_10046 := Q.aux_sym_10046
  obtain ⟨ρ, h0, h1, h2, h3⟩ := Q.aux_sym_7793
  have hr : S.c ^ 5 * r ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have p1 := aux_sym_9569 aux_sym_10046 aux_sym_6612 (show 1 < 3 by omega)
  have aux_sym_838 := aux_sym_9569 aux_sym_10046 aux_sym_6612 (show 3 < 4 by omega)
  have aux_sym_2364 := aux_sym_9569 aux_sym_10046 aux_sym_6612 (show 4 < 5 by omega)
  have p0 := mul_nonneg c0.le aux_sym_6612
  have h := fun u (m : u ∈ S.N r) => aux_sym_8472 S (ε := S.c⁻¹ / 4) h0 h2 aux_sym_6612 (by linarith) (by
    rw [div_mul_eq_mul_div, le_div_iff₀ four_pos, le_inv_mul_iff₀ c0]; linarith) m
  choose b hb hb' using Q.aux_sym_625
  obtain ⟨R, hR⟩ : ∃ R : ((S.B 0).coprod (-S.B 1)).NonlinearRightInverse, (R.nnnorm : ℝ) = S.c :=
    ⟨⟨fun a => (b a 0, -b a 1), ⟨S.c, c0.le⟩, fun a => norm_prod_le_iff.2 ⟨hb' a 0, (norm_neg _).trans_le (hb' a 1)⟩,
      fun a => by simpa using hb a⟩, rfl⟩
  have hu := h u mu
  have aux_sym_6589 := h v mv
  have hu' := S.aux_le_lem_108 aux_sym_6612 mu
  have hv' := S.aux_le_lem_108 aux_sym_6612 mv
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((aux_sym_6589 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; rw [hR]; ring
  have aux_sym_1323 := S.q0 S.y (u • S.y)
  have aux_sym_1492 := S.q0 S.y (v • S.y)
  obtain ⟨s, hs⟩ : ∃ s, s = S.q S.y (u • S.y) + S.q S.y (v • S.y) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * S.c * S.c * s) ⊆ ball 0 ρ := closedBall_subset_ball (by
    linarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * (S.c * r) by linarith) (show 0 ≤ 2 * S.c * S.c by positivity)])
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (aux_sym_6589 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.aux_sym_10473 a) (S.aux_sym_10473 b)).trans (le_of_eq ?_)
    rw [S.aux_sym_2052, S.aux_sym_2052, hs]; push_cast; rw [hR]; field_simp; ring)
  obtain ⟨p1', p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, aux_sym_6438⟩ := S.aux_sym_1807 0 _ (ball_subset_ball h1 p1')
  refine ⟨_, a1, _, (S.aux_sym_1807 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.aux_decl_130 (hu 0 _ p1').1).2, ← (S.aux_decl_130 (aux_sym_6589 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.aux_sym_626 _ (u • S.y) _ (by linarith)).trans ?_
    rw [S.aux_sym_2212, ← hs, pow_succ', mul_assoc]
    have := aux_sym_6438.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith [aux_sym_9569 aux_sym_10046 s0 (show 0 < 2 by omega), aux_sym_9569 aux_sym_10046 s0 (show 2 < 3 by omega)]) c0.le

variable {Ω : Set X} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {aux_sym_2504 : ι → G → Prop} {f : ι → X → ℂ}
theorem AuxNs4330.aux_sym_78 {r ρ ε : ℝ} (h0 : 0 ≤ r) (h1 : S.c * r ≤ ρ) (h2 : S.c ^ 20 * ρ ≤ 1) (W : S.aux_sym_1473 Ω η r s L aux_sym_2504 f) (hy : S.y ∈ Ω) (e0 : 0 ≤ ε)
    (ho : ∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ S.c ^ 6 * ρ → S.q S.y z ≤ S.c ^ 6 * ρ → ‖f a z - f a x‖ ≤ ε) :
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * ε := by
  have c0 := S.aux_sym_65
  have aux_sym_10046 := Q.aux_sym_10046
  have hN := Q.aux_sym_1457
  obtain ⟨r₁, aux_sym_6612, r1⟩ : ∃ r₁ > 0, S.c ^ 9 * r₁ = 1 := ⟨(S.c ^ 9)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  rw [inv_eq_of_mul_eq_one_right r1] at hN
  have aux_sym_10106 : r ≤ ρ := by nlinarith
  have aux_sym_9724 := h0.trans aux_sym_10106
  have aux_sym_5270 := aux_sym_9569 aux_sym_10046 aux_sym_6612.le (show 0 < 1 by omega)
  have aux_sym_5336 := aux_sym_9569 aux_sym_10046 aux_sym_6612.le (show 1 < 8 by omega)
  have aux_sym_5555 := aux_sym_9569 aux_sym_10046 aux_sym_6612.le (show 8 < 9 by omega)
  have aux_sym_7933 := aux_sym_9569 aux_sym_10046 aux_sym_9724 (show 0 < 4 by omega)
  have l1 := aux_sym_9569 aux_sym_10046 aux_sym_9724 (show 4 < 5 by omega)
  have aux_sym_1247 := aux_sym_9569 aux_sym_10046 aux_sym_9724 (show 5 < 6 by omega)
  have aux_sym_2187 := aux_sym_9569 aux_sym_10046 aux_sym_9724 (show 6 < 9 by omega)
  have aux_sym_3490 := aux_sym_9569 aux_sym_10046 aux_sym_9724 (show 9 < 20 by omega)
  have hT := Q.aux_sym_2787 (r := r₁ + 2 * r₁) (by positivity) (by linarith)
  have hη : r₁ + 2 * r₁ ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h5 : 2 * (S.c ^ 4 * ρ) ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h3 : ρ ≤ r₁ := le_of_mul_le_mul_left (show S.c ^ 9 * _ ≤ S.c ^ 9 * _ by linarith) (by positivity)
  have aux_sym_9435 : ∀ κ : G, κ⁻¹ * κ ∈ S.N r₁ := fun κ => (inv_mul_cancel κ).symm ▸ S.nm aux_sym_6612.le Q.one
  have hV := Q.mul r₁ r₁ aux_sym_6612.le (by linarith) aux_sym_6612.le
  have h7 : ρ ≤ S.c ^ 6 * ρ := by linarith
  have h_step_15507 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.aux_sym_2212 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ S.N (r₁ + 2 * r₁) ∧ aux_sym_2504 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨a1, a3, aux_sym_6438⟩ ⟨aux_sym_8407, aux_sym_5404, aux_sym_9087⟩ aux_sym_6198 aux_sym_6682 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ aux_sym_8407
    simp only [mul_smul, smul_left_cancel_iff, h_step_15507 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (add_le_add aux_sym_6438 aux_sym_9087) (by positivity))
    obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_9490, aux_sym_4648⟩ := W.aux_sym_5198 κ (hκ.symm ▸ hy) a b aux_sym_6198 aux_sym_6682 _ (S.nm hη a1) _ (S.nm hη aux_sym_8407) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (aux_sym_6198 ▸ hx), e ▸ (W.fr b g' aux_sym_5404 z).2 (aux_sym_6682 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_step_39768 : S.q S.y w ≤ S.c ^ 6 * ρ := (S.aux_sym_626 _ (g • x) _ (by linarith)).trans (by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w aux_sym_3055 _ (W.aux_sym_283 a3) h_step_39768 (aux_sym_6438.trans h7)
    have aux_sym_8753 := ho b _ (W.aux_sym_283 aux_sym_5404) w aux_sym_2416 (aux_sym_9087.trans h7) h_step_39768
    rw [← aux_sym_4648] at aux_sym_8753
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ S.N r₁ → P κ a g := fun p hp i => by
    obtain ⟨a, aux_sym_6198, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, aux_sym_6198, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (S.nm (aux_sym_10106.trans h3) hu), fa, by
      rw [mul_smul, h_step_15507 p hp]; exact (S.aux_le_lem_108 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with aux_sym_6198 | aux_sym_6198 <;> rcases two (s b) with aux_sym_6682 | aux_sym_6682
    · obtain ⟨o, u, aux_sym_4919, h⟩ := H0 κ hκ 1
      have h := h κ (aux_sym_9435 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h aux_sym_6198 aux_sym_4919,
        H1 κ hκ _ _ _ _ hb h aux_sym_6682 aux_sym_4919, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb aux_sym_6198 aux_sym_6682]
    · linarith [H1 κ hκ _ _ _ _ hb ha aux_sym_6682 aux_sym_6198, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, aux_sym_4919, h⟩ := H0 κ hκ 0
      have h := h κ (aux_sym_9435 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha aux_sym_4919 aux_sym_6198,
        H1 κ hκ _ _ _ _ h hb aux_sym_4919 aux_sym_6682, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  have : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have aux_sym_5587 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨g', m, e⟩ := Q.sec (r₁ / S.c) _ (by positivity) ((div_le_one c0).2 (by linarith)) (hq.trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := (S.c ^ 9) ^ 2) ?_ (by positivity)
      rw [← mul_pow, r1]; linarith))
    have hκ : (g'⁻¹ * g) • S.y = S.y := by rw [mul_smul, ← e, inv_smul_smul]
    have h := Q.aux_sym_4629 _ _ m _ hκ
    rw [mul_div_cancel₀ _ c0.ne', mul_assoc, mul_inv_cancel_left] at h
    generalize g'⁻¹ * g = κ at h hκ
    have u1 := H2 κ hκ a g _ _ ⟨S.nm (by linarith) h, hg, hq⟩ (hu κ hκ κ (aux_sym_9435 κ))
    have aux_sym_8753 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (fun κ p hκ hp m =>
      H2 κ hκ _ _ _ _ (hu p hp κ m) (hu κ hκ κ (aux_sym_9435 κ))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz aux_sym_1323 aux_sym_1492
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), aux_sym_5587 a x hx aux_sym_1323, aux_sym_5587 b z hz aux_sym_1492,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem AuxNs4330.aux_decl_581 {δ τ : ℝ} (t0 : 0 < τ) (s1 : S.c ^ 9 * δ < 1) (t1 : S.c * τ ≤ δ) (t2 : S.c ^ 20 * τ ≤ 1)
    (W : S.aux_sym_1473 Ω η (τ ^ 2) s L aux_sym_2504 f) : ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) :=
    fun p hp hb a b x hx z hz aux_sym_1323 aux_sym_1492 => by
  have c0 := S.aux_sym_65
  have aux_sym_10046 := Q.aux_sym_10046
  have d0 := (mul_pos c0 t0).trans_le t1
  have aux_sym_9222 := aux_sym_9569 aux_sym_10046 t0.le (show 0 < 20 by omega)
  have d1 := aux_sym_9569 aux_sym_10046 d0.le (show 0 < 6 by omega)
  have d2 := aux_sym_9569 aux_sym_10046 d0.le (show 6 < 9 by omega)
  have d3 := aux_sym_9569 aux_sym_10046 (mul_pos d0 t0).le (show 8 < 9 by omega)
  have aux_sym_5663 : 0 ≤ S.c ^ 8 * (δ * τ) := by positivity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : S.c ^ 6 * (δ * τ) ≤ τ := by rw [← mul_assoc]; exact mul_le_of_le_one_left t0.le (by linarith)
  have := Q.aux_sym_78 (ρ := δ * τ) (ε := 2 * (S.c ^ 9 * δ)) (sq_nonneg τ) (by nlinarith) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    t0.le (by linarith)) (by positivity)).trans t2) (W.aux_sym_192 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz aux_sym_1323 aux_sym_1492 => by
      simp only [Pi.one_apply, mul_one]
      refine W.aux_decl_55 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.aux_sym_626 _ (g • x) _ (by rw [S.aux_sym_2212]; linarith)).trans ?_)) ?_
      · rw [S.aux_sym_2212]; nlinarith
      · have := S.aux_sym_626 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        rw [S.aux_sym_2212]
        linarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add aux_sym_1323 aux_sym_1492) c0.le)) c0.le])
    a b x hx z hz (S.aux_sym_2212 g _ _ ▸ aux_sym_1323) (S.aux_sym_2212 g _ _ ▸ aux_sym_1492)
  simpa using this

theorem AuxNs4330.aux_sym_378 : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)), e * 2 = m ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ S.c ^ 4 * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ S.c ^ 4 ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have c0 := S.aux_sym_65
  choose b hb hb' using Q.aux_sym_625
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have n : ∀ j, ‖b' j‖ ≤ S.c := fun j => (hb' _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, rfl, fun a => ⟨?_, ?_⟩, fun w => ?_,
    fun j => ⟨(n j).trans (le_self_pow₀ S.c1 four_ne_zero), ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · rw [hT]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul (norm_le_pi_norm w j) ((Q.aux_sym_6050 _ _).trans
      (mul_le_mul_of_nonneg_left (n j) c0.le)) (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    linarith [mul_le_mul_of_nonneg_right Q.aux_sym_4538 (show 0 ≤ S.c ^ 2 * ‖w‖ by positivity), aux_sym_9569 Q.aux_sym_10046 (norm_nonneg w) (show 3 < 4 by omega),
      show 0 ≤ S.c ^ 3 * ‖w‖ by positivity]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

omit Q in
def auxDef_8095 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
variable (ap : auxDef_8095) {R B σ δ τ : ℝ} (aux_sym_6736 : 1 ≤ R) (hB : B = S.c * R * (S.c ^ 4 * 2)) (s0 : 0 < σ) (hδ : δ = S.c ^ 8 * σ * B)
  (s1 : S.c ^ 9 * δ < 1) (t0 : 0 < τ) (t1 : B * τ ≤ σ ^ 2) (W : S.aux_sym_1473 Ω η (τ ^ 2) s L aux_sym_2504 f)
include aux_sym_6736 hB s0 hδ s1 t0 t1
theorem AuxNs4330.aux_sym_4329 : S.c * R ≤ B ∧ 1 ≤ B ∧ R ≤ B ∧ S.c ^ 8 * σ ≤ δ ∧ S.c ^ 17 * σ < 1 ∧ B * τ ≤ σ ∧ τ ≤ B * τ := by
  have c0 := S.aux_sym_65
  have a : R ≤ S.c * R := le_mul_of_one_le_left (by linarith) S.c1
  have b : S.c * R ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ S.c1 (n := 4)])
  have c : S.c ^ 8 * σ ≤ δ := hδ ▸ le_mul_of_one_le_right (by positivity) (by linarith)
  have d : S.c ^ 17 * σ < 1 := by linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ S.c ^ 9 by positivity)]
  exact ⟨b, by linarith, a.trans b, c, d, t1.trans (pow_le_of_le_one s0.le (by linarith [aux_sym_9569 Q.aux_sym_10046 s0.le (show 0 < 17 by omega)])
    two_ne_zero), le_mul_of_one_le_left t0.le (by linarith)⟩
theorem AuxNs4330.aux_le_lem_6716 {ρ : ℝ} (h_step_16186 : ρ ≤ 1) (h_step_5528 : S.c ^ 3 * ρ = 1) : (0 < δ ∧ δ ≤ 2 * S.c ∧ B * τ < ρ ∧ σ ≤ 1 ∧ S.c * σ ≤ 1) ∧
    (S.c * σ + 2 * τ ^ 2 ≤ 2 * (S.c * σ) ∧ S.c * (B * τ) < 1 ∧ S.c * R * τ < 1 ∧ S.c ^ 2 * τ ≤ δ / 2) ∧ S.c * τ ≤ δ ∧
    S.c ^ 20 * τ ≤ 1 ∧ S.c * (2 * (S.c * σ)) ≤ ρ ∧ S.c * (S.c * (2 * (S.c * σ))) ≤ S.c ^ 8 * σ / 2 * ρ := by
  have c0 := S.aux_sym_65
  have aux_sym_10046 := Q.aux_sym_10046
  obtain ⟨a1, a2, -, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := Q.aux_sym_4329 aux_sym_6736 hB s0 hδ s1 t0 t1
  have aux_sym_5270 := aux_sym_9569 aux_sym_10046 s0.le (show 0 < 1 by omega)
  have aux_sym_5336 := aux_sym_9569 aux_sym_10046 s0.le (show 1 < 2 by omega)
  have aux_sym_5555 := aux_sym_9569 aux_sym_10046 s0.le (show 2 < 3 by omega)
  have aux_sym_3657 := aux_sym_9569 aux_sym_10046 s0.le (show 3 < 5 by omega)
  have aux_sym_4183 := aux_sym_9569 aux_sym_10046 s0.le (show 5 < 6 by omega)
  have aux_sym_7150 := aux_sym_9569 aux_sym_10046 s0.le (show 6 < 8 by omega)
  have aux_sym_7587 := aux_sym_9569 aux_sym_10046 s0.le (show 8 < 17 by omega)
  have aux_sym_9378 : S.c ^ 3 * σ ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have d0 : 0 < δ := by linarith
  have d1 := aux_sym_9569 aux_sym_10046 d0.le (show 0 < 9 by omega)
  have t2 : B * τ < ρ := by linarith
  have aux_sym_9222 : τ ^ 2 ≤ τ := pow_le_of_le_one t0.le (by linarith) two_ne_zero
  have aux_sym_9739 := mul_le_mul_of_nonneg_left (aux_sym_1912.trans aux_sym_6135) (show 0 ≤ S.c ^ 2 by positivity)
  have aux_sym_7625 := mul_le_mul_of_nonneg_left aux_sym_6135 c0.le
  have aux_sym_1493 : S.c * R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a1 t0.le]
  have t8 := mul_le_mul_of_nonneg_left (aux_sym_1912.trans t1) (show 0 ≤ S.c ^ 20 by positivity)
  have t9 := mul_le_one₀ aux_sym_6438.le (show 0 ≤ S.c ^ 3 * σ by positivity) (aux_sym_9378.trans h_step_16186)
  exact ⟨⟨d0, by linarith, t2, by linarith, by linarith⟩, ⟨by linarith, by linarith, aux_sym_1493, by linarith⟩,
    by linarith [mul_le_mul_of_nonneg_left aux_sym_1912 c0.le], by linarith, by linarith,
    by linarith [congrArg (S.c ^ 5 * σ * ·) h_step_5528]⟩
include ap W
theorem AuxNs4330.aux_decl_367 (h_step_54887 : ∀ x, S.q S.y x ≤ 1 → x ∈ Ω) (hf : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ S.c * (B + 2 * S.c) * τ → ‖f a x‖ ≤ 1) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ →
      ‖f a x - φ (S.A z)‖ ≤ (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) := by
  have c0 := S.aux_sym_65
  have aux_sym_10046 := Q.aux_sym_10046
  have aux_sym_3759 := Q.aux_sym_3759
  obtain ⟨m, i, b, T, T', hm, hT, aux_sym_10039, hb⟩ := Q.aux_sym_378
  obtain ⟨ρ, aux_sym_9724, h_step_16186, aux_sym_5470, h_step_5528⟩ := Q.aux_sym_7793
  obtain ⟨⟨d0, d1, t2, a1, a2⟩, ⟨a3, aux_sym_7625, aux_sym_1493, aux_sym_9739⟩, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := Q.aux_le_lem_6716 aux_sym_6736 hB s0 hδ s1 t0 t1 h_step_16186 h_step_5528
  have ho := Q.aux_decl_581 t0 s1 aux_sym_6438 aux_sym_6135 W
  rw [hm]
  have aux_sym_3848 : 0 < (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) := by positivity
  generalize (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) = ω at ho aux_sym_3848
  have hV := fun u (m : u ∈ S.N (2 * (S.c * σ))) => aux_sym_8472 S aux_sym_9724 aux_sym_5470 (by positivity) aux_sym_1912 a7 m
  have h_step_31829 : 0 ≤ S.c ^ 4 := by positivity
  clear aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_5470 h_step_5528 s1
  generalize S.c ^ 4 = β at hB aux_sym_10039 hb h_step_31829
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have h_step_45392 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have aux_sym_878 : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h h_step_45392.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ aux_sym_878 _ ((aux_sym_10039 w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.aux_sym_9041 h).trans n⟩
  have aux_sym_6589 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ ω) := fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have aux_sym_490 : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.aux_sym_626 _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, aux_sym_490 a x hx (hq.trans (mul_le_mul_of_nonneg_right d1 t0.le)), fun _ a' x' hx' hq' =>
        ho z (h_step_54887 z (by linarith)) aux_sym_490 a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using aux_sym_6589
  obtain ⟨Φ, hΦ, h_step_43071⟩ := ap _ ω (fun w => val (S.χ (κ • T w))) (fun w => v1 _) (fun w hw j => by
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := hp _ (aux_sym_2698 hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := Q.sec σ _ s0.le a1 (aux_sym_2416.trans t1)
    obtain ⟨a, aux_sym_6198, u, hu, fa⟩ := W.den g (h_step_54887 _ (by rw [e]; linarith)) (i j)
    have mv := hV _ (S.nm a3 (Q.mul _ _ (by positivity) a2 (sq_nonneg τ) g hg u hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact aux_sym_878 _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_step_31829)
    have aux_sym_9404 : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.aux_sym_5811 a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball h_step_16186 (aux_sym_9404 t ht), fun t ht => ?_⟩
    obtain ⟨m1, aux_sym_1112⟩ := mv _ (aux_sym_9404 t ht)
    obtain ⟨p1, p2⟩ := hp _ (aux_sym_2698 hw j ht)
    rw [norm_sub_rev]
    refine v2 _ p2 a _ ((W.fr a _ fa _).2 (by rw [aux_sym_6198]; exact (S.aux_sym_1807 _ _ (ball_subset_ball h_step_16186 (aux_sym_9404 t ht))).1)) ?_
    have aux_sym_9946 := aux_sym_1112 0 (mem_ball_self aux_sym_9724)
    have aux_sym_3185 := S.aux_sym_10973 (mv 0 (mem_ball_self aux_sym_9724)).1 (z := g • S.y) (by rw [e]; linarith [mul_le_mul_of_nonneg_left aux_sym_2416 c0.le])
    have aux_sym_8362 := S.aux_le_lem_108 (sq_nonneg τ) hu
    rw [S.aux_sym_2052] at aux_sym_9946 aux_sym_3185
    rw [sub_zero] at aux_sym_9946
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.aux_sym_2212, S.qs], e, (S.aux_sym_1569 _ aux_sym_3055).1] at aux_sym_3185
    have aux_sym_4723 : S.c ^ 8 * σ / 2 * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by rw [hδ]; ring))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.aux_decl_130 m1).2]
    refine ((S.aux_sym_1569 _ p1).2 _ (S.aux_decl_130 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le aux_sym_9946 aux_sym_3185).trans (by
      linarith [mul_le_mul_of_nonneg_left aux_sym_8362 c0.le, mul_le_mul_of_nonneg_right aux_sym_9739 t0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel) aux_sym_3848
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by linarith [mul_lt_mul_of_pos_left hz c0]
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 h_step_45392), (hT _).1, (S.aux_decl_130 (h.trans aux_sym_1493)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ h_step_45392, hκ]
    exact ((hT _).2.trans (S.aux_sym_10473 (h.trans aux_sym_1493))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := hw z hz
  have u1 := h_step_43071 _ aux_sym_3055
  have aux_sym_8753 := (hp _ (ball_subset_ball one_le_two aux_sym_3055)).2
  rw [aux_sym_2416] at u1 aux_sym_8753
  linarith [v2 z aux_sym_8753 a x hx hq, norm_sub_le_norm_sub_add_norm_sub (f a x) (val z) (Φ (κ⁻¹ • T' (S.A z)))]

theorem AuxNs4330.fin {j : G → X → ℂ} {w : X → ℝ} (J : S.AuxNs165 j w) {V ε : ℝ} (hV : Real.exp (S.c * (S.c * (B + 2 * S.c)) ^ 2) ≤ V)
    (hε : Real.exp S.c * (2 * V * S.c * δ) + (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) * V ≤ ε) {k : ℕ}
    (hk : k * τ ^ 2 = 1) (hf : ∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) (p : G) (h_step_54887 : ∀ x, S.q (p • S.y) x ≤ 1 → x ∈ Ω) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (p * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (p * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((p * g) • x) / j (p * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.aux_sym_65
  have c1 := S.c1
  obtain ⟨-, -, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := Q.aux_sym_4329 aux_sym_6736 hB s0 hδ s1 t0 t1
  have aux_sym_5270 := aux_sym_9569 Q.aux_sym_10046 s0.le (show 0 < 1 by omega)
  have aux_sym_5336 := aux_sym_9569 Q.aux_sym_10046 s0.le (show 1 < 8 by omega)
  have aux_sym_7587 := aux_sym_9569 Q.aux_sym_10046 s0.le (show 8 < 17 by omega)
  have aux_sym_5663 : 0 < δ := by linarith
  have d2 : S.c * δ < 1 := by linarith [aux_sym_9569 Q.aux_sym_10046 aux_sym_5663.le (show 1 < 9 by omega), mul_pos c0 aux_sym_5663]
  have h_step_20771 : S.c * τ < δ := by linarith [mul_le_mul_of_nonneg_left (aux_sym_1912.trans aux_sym_6135) c0.le]
  have t2 : R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a2 t0.le]
  have aux_sym_9222 : τ < 1 := by linarith
  have aux_sym_1489 := (Real.exp_pos _).trans_le hV
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = V := ⟨V, Complex.norm_of_nonneg aux_sym_1489.le⟩
  have aux_sym_1090 := norm_pos_iff.1 (hM ▸ aux_sym_1489)
  obtain ⟨φ, hφ, h⟩ := Q.aux_decl_367 ap aux_sym_6736 hB s0 hδ s1 t0 t1 (W.aux_sym_192 p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.aux_sym_82 _ _)) aux_sym_1090)
    (fun x hx => h_step_54887 _ (by rwa [S.aux_sym_2212])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, hM, div_le_one aux_sym_1489]
      exact (J.aux_sym_2926 hk hq (hf a _ hx)).trans hV
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (h_step_54887 _ (by rw [mul_smul, S.aux_sym_2212]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.aux_sym_283 fa, (S.aux_le_lem_108 (sq_nonneg τ) hu).trans_lt (by
      linarith [mul_lt_mul_of_pos_right h_step_20771 t0])⟩
  have aux_sym_7933 : S.c * S.q S.y x ≤ S.c * δ * τ := by linarith [mul_lt_mul_of_pos_left hq c0]
  have l1 : S.c * δ * τ < τ := mul_lt_of_lt_one_left t0 d2
  have aux_sym_1247 : S.c * S.q S.y x < 1 := by linarith
  have aux_sym_8407 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.aux_sym_2926 (R := 1) hk (by linarith [le_mul_of_one_le_left (S.q0 S.y x) c1]) (hf a _ hx)
  refine ⟨aux_sym_8407, ?_⟩
  have aux_sym_6691 := aux_sym_2220 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := V) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => (J.aux_sym_273 (x := g • S.χ a) (R := S.c * (B + 2 * S.c)) hk ((S.aux_sym_626 _ (g • S.y) _ (by linarith)).trans (by
      have := (S.aux_sym_9041 (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.aux_sym_2212, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right a2 t0.le, le_mul_of_one_le_left t0.le c1]) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.aux_sym_10648]
      exact pow_le_one₀ (J.aux_sym_6643 _).1.le (J.aux_sym_6643 _).2.1)).trans hV) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.aux_sym_10473 aux_sym_1247]))
  rw [(S.aux_decl_130 aux_sym_1247).2, S.aux_sym_551, sub_zero, norm_sub_rev] at aux_sym_6691
  have aux_sym_5404 : 2 * V / τ * ‖S.A x‖ ≤ 2 * V * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.aux_sym_10473 aux_sym_1247).trans aux_sym_7933) (by positivity)).trans (le_of_eq (by field_simp))
  have aux_sym_9087 := mul_le_mul_of_nonneg_right (h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.aux_sym_2212]; exact hq.le)) (norm_nonneg M)
  rw [← norm_mul, hM] at aux_sym_9087
  have aux_sym_7089 := mul_le_mul aux_sym_8407 (aux_sym_6691.trans aux_sym_5404) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at aux_sym_7089
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le aux_sym_7089 aux_sym_9087).trans hε)
  have n1 := J.aux_sym_82 p (g • x)
  have aux_sym_6544 := J.aux_sym_82 g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end aux_sym_4729.AuxNs915
