import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Metric Filter Topology Set

theorem matrix_linear_eq_lem_2540 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    {c z : E} {ρ M : ℝ} (hd : DifferentiableOn ℂ f (ball c ρ)) (hb : ∀ a ∈ ball c ρ, ‖f a‖ ≤ M) (hz : z ∈ ball c ρ) :
    ‖f z - f c‖ ≤ 2 * M / ρ * ‖z - c‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun a ha => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f a) (f c), hb a ha, hb c (mem_ball_self (pos_of_mem_ball hz))]) hz
  simpa only [dist_eq_norm] using this

theorem log_card_sum_le_lem {G : Type} [TopologicalSpace G] {K : Set G} (hc : IsCompact K) (hp : IsPreconnected K) {o : G} (ho : o ∈ K)
    (U : G → Set G) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) : ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ K, ‖v p - v o‖ ≤ N * ε := by
  refine hc.induction_on (p := fun S => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ S, ‖v p - v o‖ ≤ N * ε) ⟨0, le_rfl, fun _ _ _ _ _ h => h.elim⟩
    (fun s t st ⟨N, h0, h⟩ => ⟨N, h0, fun v ε a b p hp => h v ε a b p (st hp)⟩) ?_ fun x hx => ?_
  · rintro s t ⟨N, h0, h⟩ ⟨N', h_deriv_hyp_28, h'⟩
    refine ⟨N + N', by positivity, fun v ε a b p hp => ?_⟩
    have := mul_nonneg h0 a
    have := mul_nonneg h_deriv_hyp_28 a
    rcases hp with hp | hp
    · linarith [h v ε a b p hp]
    · linarith [h' v ε a b p hp]
  · obtain ⟨N, h0, h⟩ := hp.induction₂' (fun x p => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ‖v p - v x‖ ≤ N * ε) (fun z hz => by
          filter_upwards [inter_mem_nhdsWithin K (hU z hz)] with p hp
          exact ⟨⟨1, zero_le_one, fun v ε _ b => by simpa using b z hz p hp⟩,
            ⟨1, zero_le_one, fun v ε _ b => by simpa [norm_sub_rev] using b z hz p hp⟩⟩)
      (fun x y z _ _ _ ⟨N, h0, h⟩ ⟨N', h_deriv_hyp_28, h'⟩ => ⟨N + N', by positivity, fun v ε a b => by
        linarith [h v ε a b, h' v ε a b, norm_sub_le_norm_sub_add_norm_sub (v z) (v y) (v x)]⟩) ho hx
    exact ⟨K ∩ U x, inter_mem_nhdsWithin K (hU x hx), N + 1, by positivity, fun v ε a b p hp => by
      linarith [h v ε a b, b x hx p hp, norm_sub_le_norm_sub_add_norm_sub (v p) (v x) (v o)]⟩

def IsConvexMeasureIffPred (S : Set ℝ) : ℝ := sSup (insert (-2⁻¹) (min 2⁻¹ '' S))
theorem abs_iff_lem_156 {S : Set ℝ} {a : ℝ} : a < IsConvexMeasureIffPred S ↔ a < -2⁻¹ ∨ (a < 2⁻¹ ∧ ∃ b ∈ S, a < b) := by
  rw [IsConvexMeasureIffPred, lt_csSup_iff (BddAbove.insert _ ⟨2⁻¹, by rintro _ ⟨b, -, rfl⟩; exact min_le_left _ _⟩) (insert_nonempty _ _)]
  simp only [exists_mem_insert, exists_mem_image, lt_min_iff]
  tauto
theorem abs_le_lem_1258 (S : Set ℝ) : |IsConvexMeasureIffPred S| ≤ 2⁻¹ := abs_le.2 ⟨le_of_forall_lt fun _ h => abs_iff_lem_156.2 (.inl h),
  le_of_forall_lt fun _ h => (abs_iff_lem_156.1 h).elim (fun h => by linarith) And.left⟩
theorem abs_le_lem_700 {S : Set ℝ} {w δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, |b| ≤ 2⁻¹ ∧ |b - w| ≤ δ) : |IsConvexMeasureIffPred S - w| ≤ δ := by
  obtain ⟨b, hb⟩ := hn
  have h1 := abs_le.1 (h b hb).1
  have h2 := abs_le.1 (h b hb).2
  have h3 : b ≤ IsConvexMeasureIffPred S := le_of_forall_lt fun a ha => abs_iff_lem_156.2 (.inr ⟨by linarith, b, hb, ha⟩)
  have h4 : IsConvexMeasureIffPred S ≤ w + δ := le_of_forall_lt fun a ha => (abs_iff_lem_156.1 ha).elim (fun h => by linarith)
    fun ⟨_, b', hb', h'⟩ => by linarith [(abs_le.1 (h b' hb').2).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem measurable_abs_exists_of_cont_lem {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℝ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => IsConvexMeasureIffPred {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  refine measurable_of_Ioi fun a => IsOpen.measurableSet ?_
  have : (fun g => IsConvexMeasureIffPred {b | ∃ i, g ∈ U i ∧ V i g = b}) ⁻¹' Ioi a =
      {_g | a < -2⁻¹} ∪ {_g | a < 2⁻¹} ∩ ⋃ i, U i ∩ {g | a < V i g} := by
    ext g
    simp only [mem_preimage, mem_Ioi, abs_iff_lem_156, mem_union, mem_inter_iff, mem_iUnion, mem_setOf_eq]
    exact or_congr_right (and_congr_right' ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩)
  rw [this]
  exact isOpen_const.union (isOpen_const.inter (isOpen_iUnion fun i => (hU i).inter (isOpen_lt continuous_const (hV i))))
def IsCoreArithmeticExistsPred526 (S : Set ℂ) : ℂ := IsConvexMeasureIffPred (Complex.re '' S) + IsConvexMeasureIffPred (Complex.im '' S) * Complex.I
theorem norm_le_lem_954 (S : Set ℂ) : ‖IsCoreArithmeticExistsPred526 S‖ ≤ 1 := by
  have := Complex.norm_le_abs_re_add_abs_im (IsCoreArithmeticExistsPred526 S)
  have h : (IsCoreArithmeticExistsPred526 S).re = IsConvexMeasureIffPred (Complex.re '' S) ∧ (IsCoreArithmeticExistsPred526 S).im = IsConvexMeasureIffPred (Complex.im '' S) := by simp [IsCoreArithmeticExistsPred526]
  rw [h.1, h.2] at this
  linarith [abs_le_lem_1258 (Complex.re '' S), abs_le_lem_1258 (Complex.im '' S)]
theorem norm_le_lem_140 {S : Set ℂ} {w : ℂ} {δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b - w‖ ≤ δ) :
    ‖IsCoreArithmeticExistsPred526 S - w‖ ≤ 2 * δ := by
  have := Complex.norm_le_abs_re_add_abs_im (IsCoreArithmeticExistsPred526 S - w)
  have e : (IsCoreArithmeticExistsPred526 S - w).re = IsConvexMeasureIffPred (Complex.re '' S) - w.re ∧ (IsCoreArithmeticExistsPred526 S - w).im = IsConvexMeasureIffPred (Complex.im '' S) - w.im := by simp [IsCoreArithmeticExistsPred526]
  rw [e.1, e.2] at this
  have h1 := abs_le_lem_700 (w := w.re) (δ := δ) (hn.image Complex.re) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_re_le_norm b).trans (h b hb).1, (Complex.abs_re_le_norm (b - w)).trans (h b hb).2⟩)
  have h2 := abs_le_lem_700 (w := w.im) (δ := δ) (hn.image Complex.im) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_im_le_norm b).trans (h b hb).1, (Complex.abs_im_le_norm (b - w)).trans (h b hb).2⟩)
  linarith
theorem measurable_abs_exists_of_cont_lem_2 {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => IsCoreArithmeticExistsPred526 {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  have e : ∀ (p : ℂ → ℝ) g, p '' {b | ∃ i, g ∈ U i ∧ V i g = b} = {b | ∃ i, g ∈ U i ∧ p (V i g) = b} := fun p g => by
    ext b
    exact ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩
  simp only [IsCoreArithmeticExistsPred526, e]
  exact (Complex.measurable_ofReal.comp (measurable_abs_exists_of_cont_lem hU fun i => Complex.continuous_re.comp (hV i))).add
    ((Complex.measurable_ofReal.comp (measurable_abs_exists_of_cont_lem hU fun i => Complex.continuous_im.comp (hV i))).mul_const _)

structure IsMultiplicativeSpectrumPoint (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X] (e : ℕ) (d : Fin 2 → ℕ) where
  y : X
  q : X → X → ℝ
  N : ℝ → Set G
  Λ : Fin 2 → Set X
  A : X → Fin e → ℂ
  χ : (Fin e → ℂ) → X
  ψ : ∀ i, (Fin (d i) → ℂ) → X
  B : ∀ i, (Fin (d i) → ℂ) →L[ℂ] (Fin e → ℂ)
  c : ℝ
  c1 : 1 ≤ c
  q0 : ∀ x z, 0 ≤ q x z
  matrixLinearDef_906 : ∀ x z, q x z ≤ 0 ↔ z = x
  qs : ∀ x z, q x z = q z x
  sumDef_142 : ∀ (g : G) x z, q (g • x) (g • z) = q x z
  core_arithmetic_eq_lem_856 : ∀ x z w, q x z ≤ 1 → q x w ≤ c * (q x z + q z w)
  qc : Continuous fun g : G => q y (g • y)
  tr : ∀ x, ∃ g : G, g • y = x
  cp : IsCompact {g : G | q y (g • y) ≤ 1}
  cn : IsPreconnected {g : G | g • y = y}
  nb : (𝓝 (1 : G)).HasBasis (0 < ·) N
  nm : Monotone N
  euclid_norm_eq_lem_8 : ∀ r, 0 ≤ r → ∀ u ∈ N r, ∀ x, q y x ≤ 1 → q x (u • x) ≤ c * r
  prop_fld_28 : χ 0 = y
  norm_le_fld_2 : ∀ a ∈ ball 0 1, A (χ a) = a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ≤ c * q (χ a) (χ b) ∧ q (χ a) (χ b) ≤ ‖a - b‖
  prop_fld_736 : ∀ x, c * q y x < 1 → x ∈ χ '' ball 0 1
  polynomial_rings_eq_lem_1186 : ∀ i, ψ i 0 = y
  norm_le_fld_4 : ∀ i, ∀ a ∈ ball 0 1, ψ i a ∈ Λ i ∧ A (ψ i a) = B i a ∧ ‖a‖ ≤ c * q y (ψ i a) ∧ q y (ψ i a) ≤ ‖a‖
  prop_fld_82 : ∀ i, ∀ x ∈ Λ i, c * q y x < 1 → x ∈ ψ i '' ball 0 1
  hA : ∀ (g : G) i, DifferentiableOn ℂ (fun a => A (g • ψ i a)) (ball 0 1)
  artin_galois_eq_of_matrix_lem : ∀ a, ∃ b₀ b₁, B 0 b₀ + B 1 b₁ = a

namespace IsMultiplicativeSpectrumPoint
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : IsMultiplicativeSpectrumPoint G X e d)

theorem coeff_eq_lem_2 : 0 < S.c := one_pos.trans_le S.c1
theorem primeDef (x : X) : S.q x x = 0 := le_antisymm ((S.matrixLinearDef_906 x x).2 rfl) (S.q0 x x)
theorem convex_measure_eq_zero_lem_220 (i : Fin 2) : S.y ∈ S.Λ i := S.polynomial_rings_eq_lem_1186 i ▸ (S.norm_le_fld_4 i 0 (mem_ball_self one_pos)).1
theorem convex_measure_eq_zero_lem_750 : S.A S.y = 0 := S.prop_fld_28 ▸ (S.norm_le_fld_2 0 (mem_ball_self one_pos)).1
theorem core_arithmetic_eq_lem_90 {x : X} (h : S.c * S.q S.y x < 1) : S.A x ∈ ball 0 1 ∧ S.χ (S.A x) = x := by
  obtain ⟨a, ha, rfl⟩ := S.prop_fld_736 x h
  rw [(S.norm_le_fld_2 a ha).1]; exact ⟨ha, rfl⟩
theorem IsSumZmodLePred8 {x z : X} (h : S.c * S.q S.y x < 1) (h' : S.c * S.q S.y z < 1) : ‖S.A x - S.A z‖ ≤ S.c * S.q x z := by
  have := ((S.norm_le_fld_2 _ (S.core_arithmetic_eq_lem_90 h).1).2 _ (S.core_arithmetic_eq_lem_90 h').1).1
  rwa [(S.core_arithmetic_eq_lem_90 h).2, (S.core_arithmetic_eq_lem_90 h').2] at this
theorem norm_le_lem_1164 {x : X} (h : S.c * S.q S.y x < 1) : ‖S.A x‖ ≤ S.c * S.q S.y x := by
  have := S.IsSumZmodLePred8 h (z := S.y) (by simp [S.primeDef])
  rwa [S.convex_measure_eq_zero_lem_750, sub_zero, S.qs] at this
theorem norm_le_lem_1006 {a : Fin e → ℂ} (h : a ∈ ball 0 1) : S.q S.y (S.χ a) ≤ ‖a‖ := by
  have := ((S.norm_le_fld_2 0 (mem_ball_self one_pos)).2 a h).2
  rwa [S.prop_fld_28, zero_sub, norm_neg] at this
theorem convex_measure_exists_lem_6 {r : ℝ} (h : 0 ≤ r) {u : G} (hu : u ∈ S.N r) : S.q S.y (u • S.y) ≤ S.c * r := S.euclid_norm_eq_lem_8 r h u hu _ (by simp [S.primeDef])
theorem coeffSumDef_2 {U : Set G} (hU : IsOpen U) (h : ∀ g, g • S.y = S.y → g ∈ U) : ∃ δ > 0, ∀ g, S.q S.y (g • S.y) ≤ δ → g ∈ U := by
  obtain ⟨a, h0, ha⟩ := (S.cp.diff hU).exists_forall_le' S.qc.continuousOn (a := 0) fun g hg =>
    lt_of_not_ge fun h' => hg.2 (h g ((S.matrixLinearDef_906 _ _).1 h'))
  exact ⟨min 1 (a / 2), by positivity, fun g hg => by_contra fun n => by
    linarith [ha g ⟨hg.trans (min_le_left _ _), n⟩, hg.trans (min_le_right _ _)]⟩

theorem polynomial_rings_eq_lem_5700 : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ i, ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨ρ, h0, hρ⟩ : ∃ ρ > 0, S.c * S.c * (4 * ρ) = 1 := ⟨(S.c * S.c * 4)⁻¹, by positivity, by field_simp⟩
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  refine ⟨ρ, h0, by linarith, fun ε hε => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ : ∃ r > 0, S.c * r ≤ ρ ∧ S.c * (S.c * r) ≤ ε * ρ := ⟨min (ρ / S.c) (ε * ρ / S.c / S.c), by positivity,
    (le_div_iff₀' c0).1 (min_le_left _ _), (le_div_iff₀' c0).1 ((le_div_iff₀' c0).1 (min_le_right _ _))⟩
  filter_upwards [S.nb.mem_of_mem abelianHeightsDef_526] with u hu i
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, polynomial_rings_le_lem_1128⟩ := S.norm_le_fld_4 i a (sub ha)
    have polynomial_rings_le_lem_1056 := polynomial_rings_le_lem_1128.trans_lt (mem_ball_zero_iff.1 ha)
    have polynomial_rings_exists_lem_148 := S.euclid_norm_eq_lem_8 r abelianHeightsDef_526.le u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.core_arithmetic_eq_lem_856 S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      rw [← hρ, mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.IsSumZmodLePred8 a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_148 c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := matrix_linear_eq_lem_2540 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

theorem combinatorics_graph_exists_lem_98 : ∃ C > 0, ∃ O ∈ 𝓝 (1 : G), ∀ u ∈ O, ∀ v ∈ O, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ C * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := by
  have c0 := S.coeff_eq_lem_2
  obtain ⟨ρ, h0, h1, h⟩ := S.polynomial_rings_eq_lem_5700
  obtain ⟨R, hR⟩ := ((S.B 0).coprod (-S.B 1)).exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    let ⟨b, b', e⟩ := S.artin_galois_eq_of_matrix_lem a; ⟨(b, -b'), by simpa using e⟩)
  have n0 : (0 : ℝ) < R.nnnorm := hR
  have ev : ∀ᶠ u in 𝓝 (1 : G), S.q S.y (u • S.y) < min 1 (ρ / (4 * R.nnnorm * S.c)) :=
    S.qc.continuousAt.eventually_lt continuousAt_const (by simp only [one_smul, S.primeDef]; positivity)
  refine ⟨S.c * (1 + 2 * R.nnnorm * S.c), by positivity, _, (h ((R.nnnorm : ℝ)⁻¹ / 4) (by positivity)).and ev,
    fun u ⟨hu, hu'⟩ v ⟨core_arithmetic_eq_lem_15176, hv'⟩ => ?_⟩
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hu' hv'
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((core_arithmetic_eq_lem_15176 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; ring
  set s := S.q S.y (u • S.y) + S.q S.y (v • S.y) with hs
  have witt_subspace_eq_lem_336 := S.q0 S.y (u • S.y)
  have core_arithmetic_exists_lem_182 := S.q0 S.y (v • S.y)
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * R.nnnorm * S.c * s) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by rw [hs]; linarith)
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (core_arithmetic_eq_lem_15176 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.norm_le_lem_1164 a) (S.norm_le_lem_1164 b)).trans (le_of_eq ?_)
    rw [S.polynomial_rings_eq_lem_1186, S.polynomial_rings_eq_lem_1186, hs]; push_cast; field_simp; ring)
  obtain ⟨p1, p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, polynomial_rings_le_lem_1128⟩ := S.norm_le_fld_4 0 _ (ball_subset_ball h1 p1)
  refine ⟨_, a1, _, (S.norm_le_fld_4 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.core_arithmetic_eq_lem_90 (hu 0 _ p1).1).2, ← (S.core_arithmetic_eq_lem_90 (core_arithmetic_eq_lem_15176 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.core_arithmetic_eq_lem_856 _ (u • S.y) _ hu'.1.le).trans ?_
    rw [S.sumDef_142, mul_assoc]
    have := polynomial_rings_le_lem_1128.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith) c0.le
end IsMultiplicativeSpectrumPoint
end PureShimura.ConvexMeasureNs670
