import Proofs.Measure.MeasurableMatrixComplexLe
import Proofs.Measure.MeasurableMeasureIntegrable173
import Proofs.Matrix.MatrixDetTrace45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3200
open Matrix Complex Metric Filter Topology MeasureTheory
open W (aux_sym_11009 aux_sym_2804)
open aux_sym_10278 (aux_decl_452 aux_sym_10170 aux_sym_10769 aux_sym_8323 auxDef_144 AuxNs1720 auxDef_11313 auxDef_4686 auxDef_3462 auxDef_3720 aux_sym_6047 measureDef)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 auxDef_10560)
variable {D : AuxStruct54} {gp : auxDef_144}

theorem aux_sym_6847 : D.co D.y₀ D.y₀ = 0 := by
  have := L.aux_eq_lem_4620 D.mem (L.aux_lem_11511 D.mem).1
  rw [← (L.aux_lem_11511 D.mem).2] at this
  rw [this]; ext i; simp [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_sym_135]
theorem aux_sym_5119 {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem aux_sym_10475 : Continuous fun p : aux_sym_5046 D.n ℝ × aux_sym_3583 D.n ℂ => (D.aux_sym_68 D.y₀ * p.1.map ofReal * D.e2 p.2 * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (aux_sym_10665.P.aux_lem_23687.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def aux_sym_2124 (gp : auxDef_144) (D : AuxStruct54) (g : AuxNs233 gp D) : aux_sym_6047 D.n := g.1
theorem measure_lem [MeasurableSpace (AuxNs233 gp D)] [BorelSpace (AuxNs233 gp D)] {ν} (h : measureDef D ν) : ∃ μ : Measure (AuxNs233 gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (aux_sym_2124 gp D) ∧ μ.map (aux_sym_2124 gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := aux_sym_2124 gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : aux_sym_6047 D.n => ((g.1 * of a : aux_sym_5046 D.n ℝ) : aux_sym_6047 D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : aux_sym_5458 (AuxNs233 gp D) D.X e d} {l : aux_sym_3583 D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem aux_sym_212 (cn : auxDef_10560) (aux_sym_3546 : aux_sym_8323) (J : S.AuxNs165 (fun g x => aux_sym_10170 D g x) fun x => aux_decl_156 D x) (aux_sym_2778 : S.y.1 = D.y₀) :
    ∀ g : AuxNs233 gp D, aux_sym_10170 D (g⁻¹).1 S.y = star (aux_sym_10170 D g S.y) := fun g => by
  have aux_sym_5270 : aux_sym_6806 D S.y = 1 := by simp [aux_sym_6806, aux_sym_2778, aux_sym_6847, AuxStruct54.e2, L.aux_eq_zero_lem_1359]
  have a := ((aux_sym_3546 D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (aux_sym_5026 g)
  have b := J.aux_decl_130 g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((aux_sym_3546 D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, aux_sym_5270, aux_sym_10665.P.aux_eq_lem_13875 cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    aux_sym_10665.P.aux_eq_lem_13875 cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem aux_sym_4182 [MeasurableSpace (AuxNs233 gp D)] (em : MeasurableEmbedding (aux_sym_2124 gp D)) :
    ∀ x : D.X, Measurable fun g : AuxNs233 gp D => aux_sym_10170 D (g⁻¹).1 x := fun x => by
  have aux_sym_1889 : (fun (g : aux_sym_6047 D.n) i j => (of g)⁻¹ i j) ∘ aux_sym_2124 gp D = fun g => aux_sym_2124 gp D g⁻¹ := rfl
  have m : Measurable fun g : AuxNs233 gp D => aux_sym_2124 gp D g⁻¹ := by rw [← aux_sym_1889]; exact aux_lem_18589.comp em.measurable
  have c : Continuous fun a : aux_sym_5046 D.n ℝ => aux_sym_10170 D a x := (aux_sym_10475.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : aux_sym_6047 D.n => aux_sym_10170 D a x := c
  exact (c'.measurable.comp m :)
theorem aux_sym_10311 (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : AuxNs233 gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.aux_lem_6194 D).1 D.y₀ (aux_sym_3129 D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem aux_sym_8152 (cn : auxDef_10560) (hq : ∀ x z, S.q x z = √(aux_decl_452 D x z)) :
    ∀ R, ∃ M, ∀ (s : AuxNs233 gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖aux_sym_10170 D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    aux_sym_10475.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem aux_sym_7321 (aux_sym_3546 : aux_sym_8323) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (aux_sym_2778 : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : AuxNs233 gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (aux_sym_3546 D D.y₀ (aux_sym_3129 D).2).2.2.2 (-a.arg)
  rw [← L.aux_sym_8511, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, aux_lem_12599 ((b _ S.y.2).trans (by rw [aux_sym_2778, aux_sym_6847, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (nu : AuxNs1720) (cl : auxDef_11313) (ha : auxDef_4686) (ke : auxDef_3462) : auxDef_3720 :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := aux_sym_251 tr aux_sym_3546 gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨aux_sym_5026 (1 : AuxNs233 gp D), mul_one _, one_mulVec _, (aux_sym_3129 D).2⟩, fun v _ h => L.aux_sym_8482 ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (AuxNs233 gp D) := borel _
  have : BorelSpace (AuxNs233 gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := measure_lem (gp := gp) hν
  have c0 := S.aux_sym_65
  have aux_sym_2778 : S.y.1 = D.y₀ := congrArg _ hy
  have aux_sym_6666 : ∀ g : AuxNs233 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, aux_sym_9577, aux_sym_10729⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := aux_eq_lem_3107 (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at aux_sym_5336
  simp only [em.setIntegral_map, em.integral_map] at aux_sym_5555 aux_sym_3657 aux_sym_9236
  rw [← aux_sym_2778] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
  obtain ⟨u, u1, aux_sym_8753⟩ := J.proj (aux_sym_212 cn aux_sym_3546 J aux_sym_2778) (aux_sym_4182 em) (aux_sym_10311 hA) (aux_sym_8152 cn hq) (aux_sym_7321 aux_sym_3546 hA aux_sym_2778) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos aux_sym_9577 t0) aux_sym_5336 aux_sym_5555 aux_sym_3657 (le_trans (setIntegral_mono_set aux_sym_5336.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => aux_sym_10729.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((aux_sym_5119 t2 t0 aux_sym_9577).2 o))))) aux_sym_9236) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (aux_sym_10665.P.aux_sym_8271 ch).2 fun v aux_sym_6589 => ?_, fun h aux_sym_442 => ?_⟩
  · obtain ⟨r, aux_sym_6612, r1, K, K1, K2, aux_sym_5953⟩ := aux_sym_10665.P.aux_sym_3679 ch aux_sym_6589
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(aux_decl_452 D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (aux_sym_5953 ha)⟩, fun _ => rfl⟩, ⟨aux_sym_3129 D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T aux_sym_6612 (fun g => (((aux_sym_10665.P.aux_sym_8271 ch).1 (aux_sym_10665.P.mem_of_complex_lem_2 cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (aux_sym_10170 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, aux_sym_5953 ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v aux_sym_6612) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := aux_sym_8753 ⟨h, aux_sym_442⟩
  rw [← ex] at v1 v3
  clear u1 aux_sym_8753 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
  refine ⟨(congrArg (aux_sym_2804 D k U) (aux_sym_6666 ⟨h, aux_sym_442⟩)).ge.trans ((J.aux_sym_2804 ⟨h, aux_sym_442⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, aux_sym_442⟩ : AuxNs233 gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ aux_sym_838 => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * aux_decl_452 D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (aux_sym_5119 t2 t0 (by positivity)).1 (by rw [← aux_sym_2778, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.aux_sym_9041 (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have aux_sym_6212 := (S.aux_decl_130 (x := g • S.y) (by linarith)).2
    simp only [aux_sym_6212]
    rw [aux_sym_6666, aux_sym_2778]
    exact aux_sym_838 g g.2 (by rw [← aux_sym_6666]; exact lt _ (by nlinarith [S.c1, mul_pos aux_sym_9577 t0]))
  rwa [S.aux_sym_551, aux_sym_6666, aux_sym_2778] at this
end aux_sym_6671.aux_sym_3200
