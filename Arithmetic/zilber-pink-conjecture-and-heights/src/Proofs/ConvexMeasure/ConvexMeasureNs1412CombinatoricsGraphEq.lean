import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.ConvexMeasureNs1412
open Filter Topology Metric
open MatrixLinearNs2372 (ConvexMeasureNs1122)

theorem combinatorics_graph_eq_lem_4214 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero s0, (inv_smul_smul₀ s0 x).symm⟩
theorem combinatorics_graph_eq_lem_34 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (k : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨r, abelianHeightsDef_526, rfl⟩ := k
  exact ⟨r * s, mul_ne_zero abelianHeightsDef_526 s0, smul_smul r s x⟩

section
variable {N : ℕ} {μ : Type} [Fintype μ] {Ω : Set (Fin N → ℂ)} {p : (Fin N → ℂ) → μ → ℂ} {u : ℂ → μ → ℂ} {U V : Set ℂ}
  {y y' : ℂ → Fin N → ℂ} {t : ℂ}
def SchemesCurvesNs922 (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ) (u : ℂ → μ → ℂ) (U : Set ℂ) (y : ℂ → Fin N → ℂ) : Prop :=
  DifferentiableOn ℂ y U ∧ ∀ t ∈ U, y t ∈ Ω ∧ ConvexMeasureNs1122 (p (y t)) (u t)

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (li : sum_eq_lem_420 Ω p) (o : IsOpen U) (o' : IsOpen V) (c : Convex ℝ U) (c' : Convex ℝ V) (h : SchemesCurvesNs922 Ω p u U y) (h' : SchemesCurvesNs922 Ω p u V y')
    (hu : ContinuousAt u t) (m : t ∈ U) (m' : t ∈ V) (e : y t = y' t) : Set.EqOn y y' (U ∩ V) := by
  obtain ⟨Ψ, -, -, k⟩ := li _ (h.2 t m).1 _ (h.2 t m).2
  have n := o.mem_nhds m
  have n' := o'.mem_nhds m'
  refine ((h.1.analyticOnNhd o).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((h'.1.analyticOnNhd o').mono Set.inter_subset_right) (c.inter c').isPreconnected ⟨m, m'⟩ ?_
  have a := ((h.1.continuousOn.continuousAt n).prodMk hu).eventually k
  rw [e] at k
  have a' := ((h'.1.continuousOn.continuousAt n').prodMk hu).eventually k
  filter_upwards [a, a', n, n'] with s b b' l l'
  exact (b (h.2 s l).2).symm.trans (b' (h'.2 s l').2)

omit [Fintype μ] in
theorem core_arithmetic_exists_of_log_surj_lem {ι : Type} (W : ι → Set ℂ) (z : ι → ℂ → Fin N → ℂ) (o : ∀ i, IsOpen (W i)) (h : ∀ i, SchemesCurvesNs922 Ω p u (W i) (z i))
    (e : ∀ i j, Set.EqOn (z i) (z j) (W i ∩ W j)) (l : ∀ t ∈ U, ∃ i, t ∈ W i) : ∃ y, SchemesCurvesNs922 Ω p u U y ∧ ∀ i, ∀ t ∈ W i, y t = z i t := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : ℂ → Fin N → ℂ, ∀ i, ∀ t ∈ W i, y t = z i t :=
    ⟨fun t => if m : ∃ i, t ∈ W i then z m.choose t else 0, fun i t m =>
      (dif_pos ⟨i, m⟩).trans (e _ _ ⟨Exists.choose_spec (⟨i, m⟩ : ∃ i, t ∈ W i), m⟩)⟩
  refine ⟨y, ⟨fun t m => ?_, fun t m => ?_⟩, hy⟩ <;> obtain ⟨i, m⟩ := l t m
  · exact (((h i).1.congr (hy i)).differentiableAt ((o i).mem_nhds m)).differentiableWithinAt
  · rw [hy i t m]; exact (h i).2 t m

theorem core_arithmetic_eq_lem_236 (o : IsOpen Ω) (li : sum_eq_lem_420 Ω p) (hu : DifferentiableOn ℂ u (ball 0 1)) (hc : ∀ t ∈ ball (0 : ℂ) 1, u t ∈ ArtinGaloisNs2926 Ω p)
    (m : t ∈ ball (0 : ℂ) 1) : ∃ U ∈ 𝓝 t, ∃ y, SchemesCurvesNs922 Ω p u U y := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, k⟩ := hc t m
  obtain ⟨Ψ, a, b, c⟩ := li v core_arithmetic_eq_lem_15176 _ k
  have n : ∀ᶠ s in 𝓝 t, s ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds m
  have e : Ψ (u t) = v := c.self_of_nhds k
  have d : ∀ᶠ q in 𝓝 (u t), Ψ q ∈ Ω := a.continuousAt.preimage_mem_nhds (o.mem_nhds (e ▸ core_arithmetic_eq_lem_15176))
  exact ⟨_, ((hu.differentiableAt n).continuousAt.eventually (a.eventually_analyticAt.and (b.and d))).and n, Ψ ∘ u,
    fun s hs => (hs.1.1.differentiableAt.comp s (hu.differentiableAt (isOpen_ball.mem_nhds hs.2))).differentiableWithinAt,
    fun s hs => ⟨hs.1.2.2, hs.1.2.1 (hc s hs.2)⟩⟩

omit [Fintype μ] in
theorem matrix_linear_eq_lem_120 (IsHasSumEqPred : IsAnalyticExistsPred Ω p) (h : SchemesCurvesNs922 Ω p u U y) (l : V ⊆ U) (m : t ∈ U) {v} (core_arithmetic_eq_lem_15176 : v ∈ Ω) (k : ConvexMeasureNs1122 (p v) (u t)) :
    ∃ z, SchemesCurvesNs922 Ω p u V z ∧ z t = v := by
  obtain ⟨g, a, e, b⟩ := IsHasSumEqPred _ (h.2 t m).1 v core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_34 (h.2 t m).2 (combinatorics_graph_eq_lem_4214 k))
  exact ⟨g ∘ y, ⟨(a.differentiableOn.comp h.1 fun s n => (h.2 s n).1).mono l,
    fun s n => ⟨(b _ (h.2 s (l n)).1).1, combinatorics_graph_eq_lem_34 (combinatorics_graph_eq_lem_4214 (b _ (h.2 s (l n)).1).2) (h.2 s (l n)).2⟩⟩, e⟩
end

theorem cont_mem_lem_26 : IsSchemesCurvesExistsPred116 := fun N μ _ Ω p o li IsHasSumEqPred u hu hc v core_arithmetic_eq_lem_15176 k => by
  have matrix_linear_eq_lem_2250 : ∀ t ∈ ball (0 : ℂ) 1, ContinuousAt u t := fun t m => hu.continuousOn.continuousAt (isOpen_ball.mem_nhds m)
  have A : ∀ ρ : Set.Ioo (0 : ℝ) 1, ∃ y, SchemesCurvesNs922 Ω p u (ball 0 ρ.1) y ∧ y 0 = v := by
    rintro ⟨ρ, abelianHeightsDef_526, r1⟩
    choose U hU y hy using fun t (m : t ∈ closedBall (0 : ℂ) ρ) => core_arithmetic_eq_lem_236 o li hu hc (closedBall_subset_ball r1 m)
    obtain ⟨δ, d0, hd⟩ := lebesgue_number_lemma_of_metric (c := fun a : closedBall (0 : ℂ) ρ => interior (U a a.2))
      (isCompact_closedBall 0 ρ) (fun _ => isOpen_interior) fun t m => Set.mem_iUnion.2 ⟨⟨t, m⟩, mem_interior_iff_mem_nhds.2 (hU t m)⟩
    have B : ∀ s ∈ closedBall (0 : ℂ) ρ, ∀ r ≤ δ, ∀ w ∈ Ω, ConvexMeasureNs1122 (p w) (u s) → ∃ z, SchemesCurvesNs922 Ω p u (ball s r) z ∧ z s = w :=
      fun s hs r l w hw e => (hd s hs).elim fun a b => matrix_linear_eq_lem_120 IsHasSumEqPred (hy a a.2) ((ball_subset_ball l).trans (b.trans interior_subset))
        (interior_subset (b (mem_ball_self d0))) hw e
    have I : ∀ n : ℕ, ∀ R ≤ ρ, R ≤ n * δ → ∃ y, SchemesCurvesNs922 Ω p u (ball 0 R) y ∧ y 0 = v := by
      intro n
      induction n with
      | zero => exact fun R _ l => B 0 (mem_closedBall_self abelianHeightsDef_526.le) R (l.trans (by simpa using d0.le)) v core_arithmetic_eq_lem_15176 k
      | succ n ih =>
        intro R l l'
        rcases le_or_gt R δ with q | q
        · exact B 0 (mem_closedBall_self abelianHeightsDef_526.le) R q v core_arithmetic_eq_lem_15176 k
        obtain ⟨w, hw, polynomial_rings_lt_lem_158⟩ := ih (R - δ) (by linarith) (by push_cast at l'; linarith)
        have s1 : ball (0 : ℂ) (R - δ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
        choose z hz z0 using fun s : ball (0 : ℂ) (R - δ) => B s (ball_subset_closedBall (ball_subset_ball (by linarith) s.2)) δ
          le_rfl _ (hw.2 s s.2).1 (hw.2 s s.2).2
        have E : ∀ s : ball (0 : ℂ) (R - δ), Set.EqOn (z s) w (ball s δ ∩ ball 0 (R - δ)) := fun s =>
          matrix_linear_eq_of_mvpoly_poly_lem_8 li isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _) (hz s) hw (matrix_linear_eq_lem_2250 _ (s1 s.2)) (mem_ball_self d0) s.2 (z0 s)
        obtain ⟨x, hx, x0⟩ := core_arithmetic_exists_of_log_surj_lem (U := ball 0 R) _ z (fun _ => isOpen_ball) hz (fun s s' t ht => by
          have m := (convex_ball (0 : ℂ) (R - δ)).midpoint_mem s.2 s'.2
          have d : dist s.1 s'.1 < δ + δ := (dist_triangle_left _ _ t).trans_lt (add_lt_add ht.1 ht.2)
          have m1 : midpoint ℝ s.1 s'.1 ∈ ball s.1 δ := by
            rw [mem_ball, dist_midpoint_left, Real.norm_two]; linarith
          have log_sum_prod_exists_lem : midpoint ℝ s.1 s'.1 ∈ ball s'.1 δ := by
            rw [mem_ball, dist_midpoint_right, Real.norm_two]; linarith
          exact matrix_linear_eq_of_mvpoly_poly_lem_8 li isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _) (hz s) (hz s') (matrix_linear_eq_lem_2250 _ (s1 m)) m1 log_sum_prod_exists_lem
            ((E s ⟨m1, m⟩).trans (E s' ⟨log_sum_prod_exists_lem, m⟩).symm) ht) fun t ht => by
          obtain ⟨s, a, b⟩ := exists_dist_lt_lt (x := t) (z := 0) d0 (sub_pos.2 q) (by rwa [sub_add_cancel])
          exact ⟨⟨s, b⟩, a⟩
        exact ⟨x, hx, ((x0 ⟨0, mem_ball_self (sub_pos.2 q)⟩ 0 (mem_ball_self d0)).trans (z0 _)).trans polynomial_rings_lt_lem_158⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (ρ / δ)
    exact I n ρ le_rfl ((div_le_iff₀ d0).1 hn)
  choose y hy sumDef_200 using A
  obtain ⟨x, hx, x0⟩ := core_arithmetic_exists_of_log_surj_lem (U := ball 0 1) _ y (fun _ => isOpen_ball) hy (fun r r' =>
    matrix_linear_eq_of_mvpoly_poly_lem_8 li isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _) (hy r) (hy r') (matrix_linear_eq_lem_2250 _ (mem_ball_self one_pos))
      (mem_ball_self r.2.1) (mem_ball_self r'.2.1) ((sumDef_200 r).trans (sumDef_200 r').symm)) fun t ht => by
    obtain ⟨r, a, b⟩ := exists_between (mem_ball.1 ht)
    exact ⟨⟨r, dist_nonneg.trans_lt a, b⟩, a⟩
  exact ⟨x, (x0 ⟨2⁻¹, by norm_num, by norm_num⟩ 0 (mem_ball_self (by norm_num))).trans (sumDef_200 _), hx⟩

theorem convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14 := fun N μ _ Ω f o IsMvpolyPolyCardExistsPred10 hf convexMeasureDef_662 hc v core_arithmetic_eq_lem_15176 => by
  obtain ⟨m, hm⟩ : ∃ m, f (0, v) m ≠ 0 := Function.ne_iff.1 (hc v core_arithmetic_eq_lem_15176).1
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have n := isOpen_ball.mem_nhds z0
  have polynomial_rings_prop_lem_664 := (hf.differentiableAt ((isOpen_ball.prod o).mem_nhds (Set.mk_mem_prod z0 core_arithmetic_eq_lem_15176))).hasFDerivAt
  generalize fderiv ℂ f (0, v) = T at polynomial_rings_prop_lem_664
  have ch : ∀ {a : ℂ → ℂ} {y : ℂ → Fin N → ℂ} {a' y'}, HasDerivAt a a' 0 → HasDerivAt y y' 0 → a 0 = 0 → y 0 = v →
      HasDerivAt (fun t => f (a t, y t)) (T (a', y')) 0 := fun {a y a' y'} ha hy e e' =>
    HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t => (a t, y t)) 0 (by simpa only [e, e'] using polynomial_rings_prop_lem_664) (ha.prodMk hy)
  rw [(ch (hasDerivAt_id' 0) (hasDerivAt_const 0 v) rfl rfl).deriv]
  refine ⟨T (1, 0) m / f (0, v) m, funext fun i => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : (ℂ × (Fin N → ℂ)) →L[ℂ] ℂ, ∀ x, l x = T x i * f (0, v) m - T x m * f (0, v) i :=
    ⟨f (0, v) m • (ContinuousLinearMap.proj i).comp T - f (0, v) i • (ContinuousLinearMap.proj m).comp T, fun x => by
      simp [mul_comm]⟩
  have I : ∀ j : ℕ, ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω) ∧
      l (0, deriv y 0) = j * l (1, 0) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => v, rfl, differentiableOn_const v, fun _ _ => core_arithmetic_eq_lem_15176, by
        rw [deriv_const, Nat.cast_zero, zero_mul]; exact map_zero l⟩
    | succ j ih =>
      obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := ih
      obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := convexMeasureDef_662 (fun t => f (t, y t)) (hf.comp (differentiableOn_id.prodMk core_arithmetic_le_lem_1694) fun t ht => ⟨ht, y2 t ht⟩)
        (fun t ht => (hc _ (y2 t ht)).2 t ht) v core_arithmetic_eq_lem_15176 ⟨1, one_ne_zero, by simp only [sumDef_200, one_smul]⟩
      refine ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, fun t ht => (complexAnalyticDef_38 t ht).1, ?_⟩
      have a := hasDerivAt_pi.1 (ch (hasDerivAt_id' 0) (core_arithmetic_le_lem_1694.hasDerivAt n) rfl sumDef_200)
      have b := hasDerivAt_pi.1 (ch (hasDerivAt_const 0 0) (abelianHeightsDef_260.hasDerivAt n) rfl polynomial_rings_lt_lem_158)
      have c := (((a i).fun_mul (b m)).fun_sub ((a m).fun_mul (b i))).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (eventually_of_mem n fun t ht => by
          obtain ⟨s, -, e⟩ := (complexAnalyticDef_38 t ht).2
          simp only at e ⊢
          rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring))
      have e : l (1, deriv y 0) = l (1, 0) + l (0, deriv y 0) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      simp only [sumDef_200, polynomial_rings_lt_lem_158] at c
      rw [hl (1, deriv y 0)] at e
      rw [hl (0, deriv w 0), Nat.cast_succ]
      linear_combination h_val_hyp_172 + e - c
  obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10.subset_ball v
  have J : ∀ j : ℕ, j * ‖l (1, 0)‖ ≤ ‖l‖ * C := fun j => by
    obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := I j
    have s : ‖deriv y 0‖ ≤ C / 1 := Complex.norm_deriv_le_div_of_mapsTo_ball core_arithmetic_le_lem_1694 (fun t ht => by
      have := hC (y2 t ht)
      rw [sumDef_200]
      first | exact this | exact ball_subset_closedBall this) one_pos
    have q := l.le_of_opNorm_le_of_le le_rfl (x := (0, deriv y 0)) (b := C) (by simpa using s)
    rwa [h_val_hyp_172, norm_mul, Complex.norm_natCast] at q
  have K : l (1, 0) = 0 := by
    by_contra h
    obtain ⟨j, hj⟩ := exists_nat_gt (‖l‖ * C / ‖l (1, 0)‖)
    exact (J j).not_gt ((div_lt_iff₀ (norm_pos_iff.2 h)).1 hj)
  rw [hl] at K
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
  exact sub_eq_zero.1 K

end PureShimuraBounds.TensorLiouvilleNs194.ConvexMeasureNs1412
