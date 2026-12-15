import Proofs.MatrixLinear.AAbsSumExists

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure ArtinGaloisNs2632 {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  matrix_linear_le_lem_238 : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def PolynomialRingsNs748 {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem matrix_linear_mem_of_submodule_lem {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace ArtinGaloisNs2632
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArtinGaloisNs2632 ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem IsSubmoduleIffPred : ArtinGaloisNs950 (PolynomialRingsNs748 ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => matrix_linear_mem_of_submodule_lem _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => matrix_linear_iff_lem_1120.2 fun s m => ?_,
    fun S a φ => matrix_linear_mem_of_submodule_lem _ fun s => matrix_linear_mem_of_submodule_lem _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, matrix_linear_iff_lem_1120.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ IsSubmoduleSubmoduleIffPred4 S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem prod_mem_of_submodule_lem_12 (h : ∀ b, PolynomialRingsNs748 ρ (W b)) (s : ConvexMeasureNs1308 W H) : ConvexMeasureNs1308 W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.matrix_linear_le_lem_238,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem norm_le_of_matrix_abs_lem_2 (F : CoreArithmeticNs2402 W) (s : ConvexMeasureNs1308 W (ρ φ₁ H)) (c : ℝ) : PolynomialRingsNs748 ρ (ev (ρ φ₁ H) c) := fun φ x m => submodule_matrix_mem_lem_30.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.deg_ne_lem s n (submodule_matrix_mem_lem_30.1 m)
  rw [← R.r2, submodule_matrix_mem_lem_30.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem mvpolyPolyIdealDef_2 [FiniteDimensional ℝ G] (F : CoreArithmeticNs2402 W) (h : ∀ b, PolynomialRingsNs748 ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : MatrixLinearNs718 e f) {l : Fin r → ℝ}
    (convexMeasureDef_642 : ∀ i, 0 < l i) (matrix_linear_eq_lem_6810 : StrictAnti l) (s : ConvexMeasureNs1308 W (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, MatrixLinearNs1204 z (ev (MatrixLinearNs718.submoduleAbsDef e f t) 2)) ∧ PolynomialRingsNs748 ρ (ev (MatrixLinearNs718.submoduleAbsDef e f t) 2) := by
  have st : ∀ z ∈ W 0, MatrixLinearNs1204 z (ev (MatrixLinearNs718.submoduleAbsDef e f t) 2) := fun z => E.artin_galois_exists_of_submodule_lem convexMeasureDef_642 (fun i a j b => matrix_linear_eq_lem_6810 (up i a j b))
    (fun i => F.artin_galois_eq_lem_4852 (F.polynomial_rings_lt_lem_158 s (E.submodule_ne_zero_lem l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.deg_ne_lem s n k
      exact_mod_cast (q 0).1 m
  have s' := R.prod_mem_of_submodule_lem_12 h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.linear_recurrence_le_lem convexMeasureDef_642 matrix_linear_eq_lem_6810 (R.IsSubmoduleIffPred.map u h1) (fun c => by
    convert R.norm_le_of_matrix_abs_lem_2 F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, submodule_matrix_mem_lem_30, submodule_matrix_mem_lem_30, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.polynomial_rings_lt_lem_158 s (lie_self _))) (st _ (F.polynomial_rings_lt_lem_158 s' (lie_self _))) ▸ this⟩
end ArtinGaloisNs2632

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def MatrixLinearNs2718 (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => CoreArithmeticNs2378 κ θ ⁅matrixDef_200 y N, u⁆ u, fun a b => by
  simp only [matrixDef_200, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [matrixDef_200, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem sum_le_lem_1288 (h : N ∈ CoreArithmeticNs100 κ θ y w a) (h' : N' ∈ CoreArithmeticNs100 κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ CoreArithmeticNs100 κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ MatrixLinearNs2718 κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem sum_mem_lem_1728 {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ CoreArithmeticNs100 κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ CoreArithmeticNs100 κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ MatrixLinearNs2718 κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((MatrixLinearNs2718 κ θ y u).map_smul _ _).symm⟩
theorem matrix_linear_mem_lem_240 (C : SchemesCurvesNs156 κ θ) (a0 : 0 ≤ a) (h : N ∈ CoreArithmeticNs100 κ θ y w a) : N ∈ CoreArithmeticNs100 κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.complex_analytic_le_lem_20 u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure CombinatoricsGraphNs12 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  convexMeasureDef_606 : ∀ y ∈ X, MatrixLinearNs2362 κ (θ y) y (p y)
  mvpolyPolyDef_720 : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅complexAnalyticDef_2 e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  polynomial_rings_le_lem_176 : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  norm_le_of_matrix_abs_lem_2 : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  artin_galois_eq_lem_4852 : ∀ Z S, MatrixLinearNs1204 Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  polynomial_rings_eq_lem_5700 : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace CombinatoricsGraphNs12
variable (M : CombinatoricsGraphNs12 κ θ ex X p T)
include M
theorem matrix_linear_eq_lem_1942 (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.mvpolyPolyDef_720, map_add, map_smul, M.lie]
theorem abs_exists_lem_168 (Z y u v : G) : CoreArithmeticNs2378 κ (θ (ex Z y)) (ex Z u) (ex Z v) = CoreArithmeticNs2378 κ (θ y) u v := by
  rw [SchemesCurvesNs156.ideal_eq_lem_78, SchemesCurvesNs156.ideal_eq_lem_78, M.matrix_linear_eq_lem_1942, M.iso]
theorem core_arithmetic_eq_zero_lem_780 (v : G) : ex 0 v = v := by simpa using M.norm_le_of_matrix_abs_lem_2 0 0 v (by simp)
theorem cont_mem_lem_20 (st : ∀ b, MatrixLinearNs1204 Z (W b)) {b : ℤ} {x : G} (h : x ∈ matrixLinearDef_1292 W (θ y) b) : ex Z x ∈ matrixLinearDef_1292 W (θ (ex Z y)) b :=
  ⟨M.artin_galois_eq_lem_4852 _ _ (st _) _ h.1, mem_comap.2 (M.matrix_linear_eq_lem_1942 Z y x ▸ M.artin_galois_eq_lem_4852 _ _ (st _) _ h.2)⟩
end CombinatoricsGraphNs12

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem cont_sum_eq_lem (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem closed_eq_lem_4 {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (CoreArithmeticNs100 κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * CoreArithmeticNs2378 κ θ u u ≤ MatrixLinearNs2718 κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem matrix_linear_eventually_lem_144 {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : MatrixLinearNs2362 κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ CoreArithmeticNs100 κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ CoreArithmeticNs100 κ θ y w 0 := by
  have : Continuous fun N' => 16 * (CoreArithmeticNs2378 κ θ (N' - N) (N' - N) * CoreArithmeticNs2378 κ θ y y) :=
    continuous_const.mul (((cont_sum_eq_lem _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact matrix_linear_mem_lem_240 P.toSchemesCurvesNs156 (half_pos c0).le (matrix_linear_mem_lem_2368 P c0 h m d)

namespace CombinatoricsGraphNs12
variable (M : CombinatoricsGraphNs12 κ θ ex X p T) (hy : y ∈ X) (SchemesCurvesNs116 : CoreArithmeticNs1322 (θ y) y E w)
include M hy SchemesCurvesNs116
theorem cone_2 (st : MatrixLinearNs1204 Z (ev w 2)) (h : N ∈ CoreArithmeticNs100 κ (θ y) y w 0) : ex Z N ∈ CoreArithmeticNs100 κ (θ y) y w 0 := by
  have P := M.convexMeasureDef_606 y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.artin_galois_eq_lem_4852 _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ CoreArithmeticNs100 κ (θ y) y w c → ex Z N ∈ CoreArithmeticNs100 κ (θ y) y w 0 := fun N c c0 h => by
    have matrix_linear_le_lem_368 : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ CoreArithmeticNs100 κ (θ y) y w 0} := ⟨closed_eq_lem_4.preimage matrix_linear_le_lem_368, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := SchemesCurvesNs116.tot_deg_ne_zero_lem_2 P ht fun u m => by
        obtain ⟨v, q⟩ := SchemesCurvesNs116.combinatoricsGraphDef_306 P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((matrix_linear_le_lem_368.tendsto t).eventually (matrix_linear_eventually_lem_144 P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.core_arithmetic_eq_zero_lem_780] using matrix_linear_mem_lem_240 P.toSchemesCurvesNs156 c0.le h⟩).ge (Set.mem_univ 1)
  have matrix_linear_le_lem_368 : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact closed_eq_lem_4.mem_of_tendsto (b := 𝓝[>] 0) ((matrix_linear_le_lem_368.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (sum_le_lem_1288 h (SchemesCurvesNs116.tensor_liouville_prop_lem_2 P) q.le))

theorem IsMatrixLinearPropPred (F : CoreArithmeticNs2402 W) (D : Dual κ W) (st : ∀ z ∈ W 0, MatrixLinearNs1204 z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ CoreArithmeticNs100 κ (θ y) y w 0,
    ∃ y', T N x y' ∧ CoreArithmeticNs2378 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.convexMeasureDef_606 y hy
  refine ⟨2 * CoreArithmeticNs2378 κ (θ y) (y - θ y E) (y - θ y E) + 2 * CoreArithmeticNs2378 κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => matrix_exists_lem_156 (M.convexMeasureDef_606 y h) F D).2 (fun x => ∀ N ∈ CoreArithmeticNs100 κ (θ y) y w 0, ∃ y', T N x y' ∧
      CoreArithmeticNs2378 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.cone_2 hy SchemesCurvesNs116 (st _ (neg_mem m)) k)
    have := M.polynomial_rings_eq_lem_5700 Z _ _ _ a
    rw [← M.abs_exists_lem_168 Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, combinatorics_graph_eq_lem_5482, -, a1, a2, a3, -, -, polynomial_rings_le_lem_1128⟩ := SchemesCurvesNs116.split P le_rfl k
    refine ⟨_, a3 ▸ M.polynomial_rings_le_lem_176 y hy r e t combinatorics_graph_eq_lem_5482 fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.matrix_linear_eq_lem_3416] at polynomial_rings_le_lem_1128
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at polynomial_rings_le_lem_1128 ⊢
    generalize y - θ y E = u
    have := P.complex_analytic_le_lem_20 (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end CombinatoricsGraphNs12

end PureShimura.N.A
