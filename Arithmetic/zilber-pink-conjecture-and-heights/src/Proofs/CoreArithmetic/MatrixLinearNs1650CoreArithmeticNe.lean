module
public import Proofs.PolynomialRings.MatrixLinearNs1650PointsArtinGalois744
public import Proofs.ConvexMeasure.HeightsCardEventually6Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

variable {X : WittSubspaceNs304} {D : primeZmodDef_28} {R : ConvexMeasureNs2052} {τ : Fin 7 → ℝ≥0}

private theorem core_arithmetic_ne_lem_66 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : WittSubspaceNs122 n, β.core_arithmetic_mem_lem_6 = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem core_arithmetic_ne_zero_lem_46 {n : ℕ} {t : WittSubspaceNs122 n → ℝ≥0} (β : WittSubspaceNs122 n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem core_arithmetic_prop_lem_3962 (s : CoreArithmeticNs3364) (h0 : ConvexMeasureNs1540 R τ 0) :
    (s.M (V := ArtinGaloisNs1088 convexMeasureDef_58) R.n).CoreArithmeticNs186 fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs := by
  simp only [CoreArithmeticNs3364.M, ArtinGaloisJoinNs.abs_iff_lem_158, ArtinGaloisJoinNs.core_arithmetic_iff_lem_948, List.mem_map]
  refine ⟨⟨h0, Or.inl (core_arithmetic_ne_zero_lem_46 none (by simp [CoreArithmeticNs3364.convex_measure_eq_lem_7024]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (core_arithmetic_ne_zero_lem_46 β (by simp [CoreArithmeticNs3364.convex_measure_eq_lem_7024]))⟩, h0, Or.inr (core_arithmetic_ne_zero_lem_46 β (by simp))⟩

private theorem core_arithmetic_prop_lem_1902 (s : CoreArithmeticNs3364) (h0 : ConvexMeasureNs1540 R τ 0) :
    (s.CoreArithmeticNs16 (V := ArtinGaloisNs1088 convexMeasureDef_58) R.n).CoreArithmeticNs186 fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs := by
  refine ⟨core_arithmetic_prop_lem_3962 s h0, ?_⟩
  simp only [ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, ArtinGaloisJoinNs.core_arithmetic_iff_lem_948, List.mem_map]
  refine ⟨⟨h0, Or.inr (core_arithmetic_ne_zero_lem_46 none (by simp [CoreArithmeticNs3364.core_arithmetic_prop_lem_2]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (core_arithmetic_ne_zero_lem_46 β (by simp [CoreArithmeticNs3364.convex_measure_eq_lem_7024]))⟩

theorem CoreArithmeticNs3364.core_arithmetic_eq_lem_22676 (s : CoreArithmeticNs3364) (h0 : ConvexMeasureNs1540 R τ 0) (hn : 0 < R.n) {x : CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)} (hx : x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) :
    (s.S R.n x).CoreArithmeticNs186 fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs := by
  obtain ⟨h_step_hyp_7150, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := h_step_hyp_7150.1
    obtain ⟨β, hβ⟩ := core_arithmetic_ne_lem_66 hn l
    refine ⟨⟨core_arithmetic_prop_lem_3962 s h0, hadm, Or.inl (core_arithmetic_ne_zero_lem_46 β ?_)⟩, core_arithmetic_prop_lem_1902 s h0⟩
    simp [CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := h_step_hyp_7150.2.1
    obtain ⟨β, hβ⟩ := core_arithmetic_ne_lem_66 hn l
    refine ⟨⟨core_arithmetic_prop_lem_3962 s h0, h0, Or.inr (core_arithmetic_ne_zero_lem_46 β ?_)⟩, core_arithmetic_prop_lem_1902 s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [CoreArithmeticNs3364.core_arithmetic_prop_lem_2, hβ] using this

private theorem abs_eq_lem_394 (s : CoreArithmeticNs3364) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (CoreArithmeticModNs.map f) = s.M n := by
  simp [CoreArithmeticNs3364.M, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_18496, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, List.map_map, Function.comp_def,
    CoreArithmeticModNs.map, CoreArithmeticNs3364.convex_measure_eq_lem_7024, hf]

private theorem core_arithmetic_eq_lem_18718 (s : CoreArithmeticNs3364) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.CoreArithmeticNs16 (V := V) n).map (CoreArithmeticModNs.map f) = s.CoreArithmeticNs16 n := by
  rw [CoreArithmeticNs3364.CoreArithmeticNs16, CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, ← ArtinGaloisJoinNs.map, abs_eq_lem_394 s n f hf]
  simp [ArtinGaloisJoinNs.core_arithmetic_eq_lem_9694, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, List.map_map, Function.comp_def, CoreArithmeticModNs.map, CoreArithmeticNs3364.convex_measure_eq_lem_7024,
    CoreArithmeticNs3364.core_arithmetic_prop_lem_2, hf]

private theorem core_arithmetic_eq_lem_2270 (s : CoreArithmeticNs3364) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : CoreArithmeticNs2806 V) : (s.S n a).map (CoreArithmeticModNs.map f) = s.S n (a.map f) := by
  have hM := abs_eq_lem_394 s n f hf
  have hO := core_arithmetic_eq_lem_18718 s n f hf
  simp only [ArtinGaloisJoinNs.map] at hM hO
  cases a <;>
    simp only [CoreArithmeticNs3364.S, CoreArithmeticNs2806.map, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_19058, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, hM, hO] <;>
    simp [CoreArithmeticModNs.map, CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, CoreArithmeticNs3364.core_arithmetic_prop_lem_2, hf]

theorem CoreArithmeticNs3364.core_arithmetic_eq_lem_19948 (s : CoreArithmeticNs3364) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 V)) : (x.polynomial_rings_eq_lem_4 (s.S n)).map (CoreArithmeticModNs.map f) = (x.map (CoreArithmeticNs2806.map f)).polynomial_rings_eq_lem_4 (s.S n) := by
  rw [ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.abs_eq_lem_692, ArtinGaloisJoinNs.abs_eq_lem_692]
  congr 1
  funext a
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, ← ArtinGaloisJoinNs.map, core_arithmetic_eq_lem_2270 s n f hf]

private theorem core_arithmetic_eventually_lem_10 (i m : ℕ) : tensor_liouville_le_lem_2 i m 0 = 0 := by
  funext l
  simp [tensor_liouville_le_lem_2]

private theorem core_arithmetic_le_lem_6470 (W : CoreArithmeticNs1734 X R τ) (s : CoreArithmeticNs3364) (hn : 0 < R.n) (h0 : ConvexMeasureNs1540 R τ 0) {q : polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58)}
    (hq : (q.1.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) ∧ q.2.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.primeDef_32, |ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) -
      ConvexMeasureNs2062.rel (((q.1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 p.1 _))).polynomial_rings_eq_lem_4 (s.S R.n)).eval (primeZmodDef_38 (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 p.1 _))).polynomial_rings_eq_lem_4 (s.S R.n)).eval (primeZmodDef_38 (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have core_arithmetic_eq_lem_7230 : ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)), x.CoreArithmeticNs186 (fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) →
      (x.polynomial_rings_eq_lem_4 (s.S R.n)).CoreArithmeticNs186 fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs :=
    fun x hx => ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (fun _ ha => s.core_arithmetic_eq_lem_22676 h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (core_arithmetic_eq_lem_7230 _ hq.1) (core_arithmetic_eq_lem_7230 _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, CoreArithmeticNs3364.core_arithmetic_eq_lem_19948 s R.n _ (core_arithmetic_eventually_lem_10 p.1 _), CoreArithmeticNs3364.core_arithmetic_eq_lem_19948 s R.n _ (core_arithmetic_eventually_lem_10 p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem CoreArithmeticNs1734.approx (W : CoreArithmeticNs1734 X R τ) (hD : IsPrimeZmodExistsPred18 X D) (hn : 0 < R.n) (h0 : ConvexMeasureNs1540 R τ 0) (𝒲 : List (polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58)))
    (h_step_hyp_14136 : ∀ q ∈ 𝒲, (q.1.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) ∧ q.2.CoreArithmeticNs186 fun x => x.ConvexMeasureSitesNs2 ∧ x.ConvexMeasureNs1540 R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : CoreArithmeticNs3364, ∀ᶠ p in R.primeDef_32, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 p.1 _))) (q.2.map (CoreArithmeticNs2806.map (tensor_liouville_le_lem_2 p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(h_step_hyp_14136 q hq).1.mono fun _ h => h.1, (h_step_hyp_14136 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have h_step_hyp_47996 := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => core_arithmetic_le_lem_6470 W s hn h0 (h_step_hyp_14136 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.matrix_linear_mem_of_mvpoly_poly_lem_134.eventually_ge_atTop σ₀, W.small 1, h_step_hyp_47996] with p hex h_eq_hyp_6070 h_step_hyp_47216 hp
  obtain ⟨core_arithmetic_eq_lem_15176, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (tensor_liouville_le_lem_2 p.1 _) hex.1 hex.2 h_eq_hyp_6070 (by simpa using h_step_hyp_47216)
  exact ⟨_, hv₀.trans_le core_arithmetic_eq_lem_15176, fun q hq' => key core_arithmetic_eq_lem_15176 (hp q hq') (hq q hq')⟩

end PlacedTensorLiouville.MatrixLinearNs1650
