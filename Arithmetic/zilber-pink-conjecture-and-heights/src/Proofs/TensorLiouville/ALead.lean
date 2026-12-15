import Proofs.MatrixLinear.AArtinGaloisNs2632

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology

theorem lead {A : Type} {𝓕 : Filter A} {r : ℕ} {τ γ : A → Fin r → ℝ} {γ₀ : Fin r → ℝ} {k : Fin r}
    (h1 : Tendsto (τ · k) 𝓕 atTop) (h2 : ∀ i, k < i → Tendsto (fun p => τ p k - τ p i) 𝓕 atTop)
    (h3 : ∀ i, Tendsto (γ · i) 𝓕 (𝓝 (γ₀ i))) (h4 : ∀ i < k, ∀ᶠ p in 𝓕, γ p i = 0) (h5 : 0 < γ₀ k) :
    Tendsto (fun p => ∑ i, (Real.exp (τ p i) - 1) * γ p i) 𝓕 atTop := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have := tendsto_finset_sum (x := 𝓕) (f := fun i p => (Real.exp (-(τ p k - τ p i)) - Real.exp (-τ p k)) * γ p i)
    (a := fun i => if i = k then γ₀ k else 0) Finset.univ fun i _ => by
      rcases lt_trichotomy i k with h | rfl | h
      · rw [if_neg h.ne]
        exact tendsto_const_nhds.congr' ((h4 i h).mono fun p q => by simp [q])
      · simpa using ((e.comp h1).const_sub 1).mul (h3 i)
      · simpa [h.ne'] using ((e.comp (h2 i h)).sub (e.comp h1)).mul (h3 i)
  refine ((Real.tendsto_exp_atTop.comp h1).atTop_mul_pos (by simpa using h5) this).congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
  simp

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
namespace CombinatoricsGraphNs12
variable (M : CombinatoricsGraphNs12 κ θ ex X p T)
include M

theorem shift (F : CoreArithmeticNs2402 W) (D : Dual κ W) {s : Finset ℤ} (s0 : 0 ∈ s) {ψ : ℤ → ℝ} (p0 : ψ 0 = 0)
    (add : ∀ b ∈ s, ∀ c ∈ s, b + c ∈ s → ψ (b + c) = ψ b + ψ c) (hy : y ∈ X)
    (hs : ∀ b, ∀ x ∈ matrixLinearDef_1292 W (θ y) b, x ≠ 0 → b ∈ s) : ∃ x ∈ X, (∃ v : ℤ → G, x = ∑ b ∈ s, Real.exp (-ψ b) • v b ∧
      ∀ b, v b ∈ matrixLinearDef_1292 W (θ y) b ∧ CoreArithmeticNs2378 κ (θ y) (v b) (v b) ≤ CoreArithmeticNs2378 κ (θ y) y y) ∧
    (∀ q : G →ₗ[ℝ] G, (∀ x, q (θ y x) = θ y (q x)) → (∀ b, ∀ x ∈ W b, q x ∈ W b) → q y ∈ W 0 → q x = q y) ∧
    ∃ g : G →ₗ[ℝ] G, y = g x ∧ ∀ b, ∀ v ∈ matrixLinearDef_1292 W (θ x) b, g v = Real.exp (ψ b) • v := by
  have P := M.convexMeasureDef_606 y hy
  obtain ⟨H, -, h⟩ := deriv_sum_eq_of_coeff_lem P.toSchemesCurvesNs156 F D (R := s) hs ψ add fun b m n => by
    have := add b m _ n (by simpa using s0)
    rw [add_neg_cancel, p0] at this
    linarith
  obtain ⟨π, h1, h2, h3, h4⟩ := tot_deg_sum_prod_exists_lem P.toSchemesCurvesNs156 F D hs
  have e : ∀ b, ∀ x ∈ matrixLinearDef_1292 W (θ y) b, ex (-H) x = Real.exp (-ψ b) • x := fun b x m =>
    M.norm_le_of_matrix_abs_lem_2 _ _ _ (by rw [neg_lie, h b x m, neg_smul])
  have e1 : ex (-H) y = ∑ b ∈ s, Real.exp (-ψ b) • π b y :=
    (congrArg _ (h2 y).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => e b _ (h3 b y).1))
  refine ⟨_, M.mem (-H) y hy, ⟨_, e1, fun b => h3 b y⟩, fun q a1 a2 a3 => ?_, ex H, (M.inv _ _).symm, fun b v m => ?_⟩
  · have k := h4 q fun b x m => ⟨a2 _ _ m.1, mem_comap.2 (a1 x ▸ a2 _ _ m.2)⟩
    have linear_recurrence_eq_lem_476 : q y ∈ matrixLinearDef_1292 W (θ y) 0 := ⟨a3, mem_comap.2 (by rwa [← a1, P.fix])⟩
    simp [e1, k, h1 _ 0 _ linear_recurrence_eq_lem_476, s0, p0]
  · have k := M.cont_mem_lem_20 (matrix_linear_prop_lem_716 P.toSchemesCurvesNs156 F D h) m
    have linear_recurrence_eq_lem_486 := M.inv (-H) v
    rw [M.inv] at k
    rw [neg_neg, e b _ k] at linear_recurrence_eq_lem_486
    nth_rw 2 [← linear_recurrence_eq_lem_486]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem matrixDef_10 {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArtinGaloisNs2632 ρ φ₁) (F : CoreArithmeticNs2402 W) (D : Dual κ W) (h : ∀ b, PolynomialRingsNs748 ρ (W b))
    (hy : y ∈ X) : ∃ (r : ℕ) (e : Fin r → G) (b : Fin r → ℤ), p y r e ∧ Or (θ y) y e ∧ MatrixLinearNs718 e (θ y ∘ e) ∧ StrictAnti b ∧
      (∀ i, 0 < b i ∧ e i ≠ 0 ∧ e i ∈ matrixLinearDef_1292 W (θ y) (b i)) ∧ y - ∑ i, (e i + θ y (e i)) ∈ matrixLinearDef_1292 W (θ y) 0 ∧
      ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j ∉ t, i < j) →
        (∀ z ∈ W 0, MatrixLinearNs1204 z (ev (MatrixLinearNs718.submoduleAbsDef e (θ y ∘ e) t) 2)) ∧ PolynomialRingsNs748 ρ (ev (MatrixLinearNs718.submoduleAbsDef e (θ y ∘ e) t) 2) := by
  have P := M.convexMeasureDef_606 y hy
  obtain ⟨H, a1, a2, -⟩ := ArtinGaloisStruct218 P.toSchemesCurvesNs156 F D
  obtain ⟨r, e, l, matrix_linear_eq_lem_6810, convexMeasureDef_642, combinatorics_graph_eq_lem_5482, O, rfl⟩ := P.spec H a1
  have E := O.matrix_linear_exists_lem P.toSchemesCurvesNs156 (M.wt y hy r e combinatorics_graph_eq_lem_5482)
  choose b hb _ using fun i => F.deg_ne_lem a2 (convexMeasureDef_642 i).2 (O.artin_galois_eq_lem_7136 l i)
  refine ⟨r, e, b, combinatorics_graph_eq_lem_5482, O, E, fun i j k => ?_, fun i => ⟨?_, (convexMeasureDef_642 i).2, matrix_linear_eq_zero_of_det_lem_6 P.toSchemesCurvesNs156 F a2 a1 (hb i ▸ O.artin_galois_eq_lem_7136 l i)⟩,
    matrix_linear_eq_zero_of_det_lem_6 P.toSchemesCurvesNs156 F a2 a1 ?_, fun t => R.mvpolyPolyIdealDef_2 F h E (fun i => (convexMeasureDef_642 i).1) matrix_linear_eq_lem_6810 a2⟩
  · exact Int.cast_lt (R := ℝ).1 (by linarith [matrix_linear_eq_lem_6810 k, hb i, hb j])
  · exact Int.cast_pos (R := ℝ).1 (by linarith [(convexMeasureDef_642 i).1, hb i])
  · rw [MatrixLinearNs718.sum_eq_lem_1654 (m := 0) (by simpa [-lie_sub] using O.tensorLiouvilleDef_12 P)]
    simp

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, MatrixLinearNs1204 u S) (matrix_linear_prop_lem_2132 : MatrixLinearNs1204 z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * CoreArithmeticNs2378 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ CoreArithmeticNs2378 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → CoreArithmeticNs2378 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → CoreArithmeticNs2378 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub matrix_linear_prop_lem_2132 red

theorem mvpoly_poly_ne_zero_of_finrank_compact_lem : ∃ (a : Option ι → ℤ) (ψ : G → ℤ → ℝ) (x : G → G), ∃ x₀ ∈ X, CoreArithmeticNs2402 (CoreArithmeticNs632 bs a) ∧ Dual κ (CoreArithmeticNs632 bs a) ∧
    Tendsto x 𝒰 (𝓝[X] x₀) ∧ a none = 0 ∧
    (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
    (∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter G) atTop) ∧
    (∀ᶠ y in (𝒰 : Filter G), x y - z ∈ S ∧ ∃ g : G →ₗ[ℝ] G, y = g (x y) ∧
      ∀ b, ∀ v ∈ matrixLinearDef_1292 (CoreArithmeticNs632 bs a) (θ (x y)) b, g v = Real.exp (ψ y b) • v) ∧
    ∀ y ∈ X, y - z ∈ S → ∀ (r : ℕ) (b : Fin r → ℤ) (v : Fin r → G), StrictAnti b →
      (∀ i, 0 < b i ∧ v i ∈ matrixLinearDef_1292 (CoreArithmeticNs632 bs a) (θ y) (b i)) → y - ∑ i, (v i + θ y (v i)) ∈ matrixLinearDef_1292 (CoreArithmeticNs632 bs a) (θ y) 0 → ∀ i, v i ∈ S := by
  classical
  obtain ⟨a, ψ, C, C0, a0, lo, val, add, log_eventually_lem_8⟩ := exp_eventually_lem_10 𝒰 χ h0 (red.mono fun y h => h.2.2.1.1)
  obtain ⟨F, D, f1, f2⟩ := matrix_linear_eventually_of_ideal_prime_lem (bs := bs) c0 h0 a0 val (red.mono fun y h => ⟨(M.convexMeasureDef_606 y h.1).toSchemesCurvesNs156, h.2.2.1⟩)
  have h_mem_hyp_2710 : ∀ y, y - z ∈ S → ∀ x ∈ S, θ y x ∈ S := fun y h x m => by
    have : MatrixLinearNs1204 y S := fun x m => by simpa using add_mem (sub _ h x m) (matrix_linear_prop_lem_2132 x m)
    exact M.mvpolyPolyDef_720 y x ▸ add_mem m (smul_mem _ _ (this _ (this x m)))
  obtain ⟨y₁, m1, log_sum_prod_exists_lem, -⟩ := red.exists
  obtain ⟨q, q0, witt_subspace_eq_lem_336⟩ := rel (M.convexMeasureDef_606 y₁ m1).toSchemesCurvesNs156 (h_mem_hyp_2710 y₁ log_sum_prod_exists_lem)
  replace witt_subspace_eq_lem_336 := fun y (h : y ∈ X) k => witt_subspace_eq_lem_336 _ (M.convexMeasureDef_606 y h).toSchemesCurvesNs156 (h_mem_hyp_2710 y k)
  have matrixLinearDef_906 : ∀ y, y - z ∈ S ↔ q y = q z := fun y => by rw [← q0, map_sub, sub_eq_zero]
  have core_arithmetic_exists_lem_182 := f1 q (red.mono fun y h x => (witt_subspace_eq_lem_336 y h.1 h.2.1 x).2)
  have matrix_linear_ne_zero_lem_334 := f2 (q z) (red.mono fun y h => by rw [← (matrixLinearDef_906 y).1 h.2.1, ← (witt_subspace_eq_lem_336 y h.1 h.2.1 y).1, (M.convexMeasureDef_606 y h.1).fix])
  have nu : ∀ y ∈ X, CoreArithmeticNs2378 κ (θ y) y y = CoreArithmeticNs2378 κ (θ y₁) y₁ y₁ := fun y h => (M.lt ⊤ fun y _ v => ⟨v, trivial, by simp⟩).2
    (fun y => CoreArithmeticNs2378 κ (θ y) y y = CoreArithmeticNs2378 κ (θ y₁) y₁ y₁) (fun x _ Z _ k => (M.abs_exists_lem_168 Z x x x).trans k) y₁ m1 y h rfl
  have ms : ∀ {b}, b ∈ Finset.univ.image a ↔ b ∈ Set.range a := by simp
  choose! x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 using fun y (h : y ∈ X) => M.shift F D (ms.2 ⟨none, a0⟩) (add y).1
    (fun b m c n k => (add y).2 b (ms.1 m) c (ms.1 n) (ms.1 k)) h fun b v m n => ms.2 (tensor_liouville_ne_zero_lem_34 (M.convexMeasureDef_606 y h).toSchemesCurvesNs156 F D b v m n)
  have mvpolyPolyDef_182 : ∀ᶠ y in (𝒰 : Filter G), ∀ i j, a i ≤ a j → ψ y (a i) ≤ ψ y (a j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h.eq_or_lt.elim
      (fun e => .of_forall fun y => e ▸ le_rfl) fun e =>
        ((log_eventually_lem_8 _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ e).eventually_ge_atTop 0).mono fun _ => sub_nonneg.1
  have IsMvpolyPolyCardExistsPred10 : ∀ i, ∃ l, Tendsto (fun y => bs.repr (x y) i) (𝒰 : Filter G) (𝓝 l) := fun i => by
    refine ((isCompact_closedBall (0 : ℝ) (∑ b ∈ Finset.univ.image a, √(C' * CoreArithmeticNs2378 κ (θ y₁) y₁ y₁ * C))).ultrafilter_le_nhds'
      (𝒰.map fun y => bs.repr (x y) i) (Ultrafilter.mem_map.2 ?_)).imp fun _ => And.right
    refine (red.and (lo.and mvpolyPolyDef_182)).mono fun y ⟨h, l1, sqrtNormIntegralDef⟩ => mem_closedBall_zero_iff.2 ?_
    obtain ⟨v, e, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_le_lem_5742 y h.1
    simp only []
    rw [e, map_sum, Finsupp.finset_sum_apply]
    refine norm_sum_le_of_le _ fun b m => Real.abs_le_sqrt ?_
    obtain ⟨j, rfl⟩ := ms.1 m
    have := h.2.2.2 _ (C * Real.exp (ψ y (a j)) ^ 2) _ (by positivity) ((core_arithmetic_eq_lem_15176 (a j)).2.trans_eq (nu y h.1)) (fun k n =>
      matrix_linear_eq_zero_lem_262 F D (core_arithmetic_eq_lem_15176 _).1 (lt_of_not_ge fun u => n.not_ge ((l1 (some k)).trans (by
        have := (h.2.2.1.1 (some k)).le
        have := sqrtNormIntegralDef _ _ u
        gcongr))) (tensor_liouville_mem_lem_48 k)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.exp_neg, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  choose l hl using IsMvpolyPolyCardExistsPred10
  have lim : Tendsto x 𝒰 (𝓝 (∑ i, l i • bs i)) := by
    simpa only [bs.sum_repr] using tendsto_finset_sum Finset.univ fun i _ => (hl i).smul_const (bs i)
  have wittSubspaceDef_836 := red.mono fun y h => x1 y h.1
  refine ⟨a, ψ, x, _, M.cl.mem_of_tendsto lim wittSubspaceDef_836, F, D, tendsto_nhdsWithin_iff.2 ⟨lim, wittSubspaceDef_836⟩, a0, add, log_eventually_lem_8,
    red.mono fun y h => ⟨(matrixLinearDef_906 _).2 ((core_arithmetic_le_lem_5916 y h.1 q (fun v => (witt_subspace_eq_lem_336 y h.1 h.2.1 v).1) core_arithmetic_exists_lem_182 ((matrixLinearDef_906 y).1 h.2.1 ▸ matrix_linear_ne_zero_lem_334)).trans
      ((matrixLinearDef_906 y).1 h.2.1)), core_arithmetic_le_lem_306 y h.1⟩, fun y h k r b v matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_15176 h0 i => (q0 _).1 ?_⟩
  have P := M.convexMeasureDef_606 y h
  refine core_arithmetic_le_lem_808 P.toSchemesCurvesNs156 F D P.fix (fun v => (witt_subspace_eq_lem_336 y h k v).1) core_arithmetic_exists_lem_182 ((matrixLinearDef_906 y).1 k ▸ matrix_linear_ne_zero_lem_334) (s := Finset.univ)
    (b := fun o : Option (Fin r ⊕ Fin r) => o.elim 0 (Sum.elim b fun i => -b i))
    (v := fun o => o.elim (y - ∑ i, (v i + θ y (v i))) (Sum.elim v fun i => θ y (v i))) ?_
    (by simp [Fintype.sum_option, Finset.sum_add_distrib]) (Finset.mem_univ (some (Sum.inl i))) (core_arithmetic_eq_lem_15176 i).1.ne' ?_
  · rintro (_ | j | j)
    exacts [h0, (core_arithmetic_eq_lem_15176 j).2, matrix_linear_eq_zero_lem_1080 P.toSchemesCurvesNs156 (core_arithmetic_eq_lem_15176 j).2]
  · rintro (_ | j | j) - n
    exacts [(core_arithmetic_eq_lem_15176 i).1.ne, fun e => n (matrix_linear_eq_lem_6810.injective e ▸ rfl), ((neg_lt_zero.2 (core_arithmetic_eq_lem_15176 j).1).trans (core_arithmetic_eq_lem_15176 i).1).ne]

variable [T2Space G]
theorem ideal_exists_of_prime_lem {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArtinGaloisNs2632 ρ φ₁) (matrix_linear_le_lem_1950 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      CoreArithmeticNs1322 (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∀ k, PolynomialRingsNs748 ρ (U k)) ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ CoreArithmeticNs100 κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ CoreArithmeticNs100 κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ CoreArithmeticNs2378 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, log_eventually_lem_8, sum_exists_of_lin_indep_lem, polynomialRingsDef_504⟩ := M.mvpoly_poly_ne_zero_of_finrank_compact_lem bs 𝒰 c0 h0 sub matrix_linear_prop_lem_2132 red
  have P := M.convexMeasureDef_606 x₀ m0
  obtain ⟨r, e, b, combinatorics_graph_eq_lem_5482, O, E, matrix_linear_eq_lem_6810, hb, e0, id⟩ := M.matrixDef_10 R F D (fun b φ v m => submodule_iff_lem_102.2 fun i n =>
    submodule_iff_lem_102.1 m i fun k => n (matrix_linear_le_lem_1950 φ v i k)) m0
  obtain ⟨l1, sqrtNormIntegralDef⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (sum_exists_of_lin_indep_lem.mono fun _ => And.left)
  have coreArithmeticDef_1410 := polynomialRingsDef_504 x₀ m0 z0 r b e matrix_linear_eq_lem_6810 (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have det_eq_lem_342 := fun k => O.det_eq_lem_342 P E (σ k)
  have mvpolyPolyDef_182 : Monotone fun k => ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have combinatoricsGraphDef_120 : ∀ k i, e i ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [submodule_matrix_mem_lem_30, O.matrix_linear_mem_lem_1588, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨submodule_matrix_mem_lem_30.2 (det_eq_lem_342 k).top, sum_mem fun i _ => coreArithmeticDef_1410 i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  obtain ⟨B, hB⟩ := M.IsMatrixLinearPropPred m0 (det_eq_lem_342 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, det_eq_lem_342 r, fun P => E.zmod_exists_lem_60 _, mvpolyPolyDef_182, ?_, rfl, fun k => (id k).2, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      matrix_linear_eventually_lem_144 P two_pos ((det_eq_lem_342 (k + 1)).tensor_liouville_prop_lem_2 P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [submodule_matrix_mem_lem_30, MatrixLinearNs718.submoduleAbsDef, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, combinatoricsGraphDef_120] at n
    exact n.false
  · simpa [t0.ne'] using sum_mem_lem_1728 (N := fun _ : Unit => t • N) (fun _ => (det_eq_lem_342 (k + 1)).up P (det_eq_lem_342 r) (mvpolyPolyDef_182 h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ CoreArithmeticNs632 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ CoreArithmeticNs632 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := ((lim.eventually ((M.lt _ fun y h => matrix_exists_lem_156 (M.convexMeasureDef_606 y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨polynomial_rings_le_lem_1128, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨tensor_liouville_ne_zero_lem_34 P.toSchemesCurvesNs156 F D _ _ (hb i).2.2 (hb i).2.1,
    tensor_liouville_ne_zero_lem_34 P.toSchemesCurvesNs156 F D _ _ (matrix_linear_eq_zero_lem_1080 P.toSchemesCurvesNs156 (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have matrix_linear_lt_lem_352 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [matrix_linear_le_lem_2088, t1.eventually sum_exists_of_lin_indep_lem] with q h1 h2 k i n
    refine ⟨M.artin_galois_eq_lem_4852 _ _ ((id k).1 _ h1.1) _ ((combinatoricsGraphDef_120 k i).2 n), polynomialRingsDef_504 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) matrix_linear_eq_lem_6810
      (fun i => ⟨(hb i).1, M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.matrix_linear_eq_lem_1942] using M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) e0
  have matrix_linear_eq_lem_12402 := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (log_eventually_lem_8 _ (mvpoly_poly_tot_deg_exists_lem_18 _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (log_eventually_lem_8 _ (mvpoly_poly_tot_deg_exists_lem_18 _).1 _ (mvpoly_poly_tot_deg_exists_lem_18 i).1 (matrix_linear_eq_lem_6810 h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => matrix_linear_lt_lem_352.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.core_arithmetic_eq_zero_lem_780, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, t1.eventually sum_exists_of_lin_indep_lem, t1.eventually (l1.eventually hO), t1.eventually sqrtNormIntegralDef]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 core_arithmetic_eq_lem_23628
  have k := M.polynomial_rings_eq_lem_5700 q.2 _ _ _ (M.polynomial_rings_le_lem_176 x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) combinatorics_graph_eq_lem_5482 fun i => Real.exp_pos _)
  refine ⟨_, h5, core_arithmetic_eq_lem_23628, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (hb i).2.2)
  have core_arithmetic_eq_lem_20322 := fun i => g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (matrix_linear_eq_zero_lem_1080 P.toSchemesCurvesNs156 (hb i).2.2))
  have IsPolynomialRingsIffPred48 : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (mvpoly_poly_tot_deg_exists_lem_18 i).1 _ (mvpoly_poly_tot_deg_exists_lem_18 i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, core_arithmetic_eq_lem_20322, IsPolynomialRingsIffPred48, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end CombinatoricsGraphNs12

theorem CoreArithmeticNs1322.matrix_linear_eq_of_matrix_lem_4 {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} {E w h : G} (P : MatrixLinearNs2362 κ θ y p) (T : CoreArithmeticNs1322 θ y E w)
    (e : h = (2 : ℝ)⁻¹ • w)
    (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) :
    θ h = -h ∧ ⁅h, ⁅h, ⁅h, y⁆⁆⁆ = ⁅h, y⁆ ∧ (∀ v, ⁅h, v⁆ = v ↔ v ∈ ev w 2) ∧
      ∀ v : G, ⁅h, ⁅h, ⁅h, (4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v⁆⁆ - ((4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v)⁆ = 0 := by
  subst e
  refine ⟨by rw [map_smul, T.mvpoly_poly_eq_lem_14 P, smul_neg], ?_, fun v => by rw [submodule_matrix_mem_lem_30, smul_lie, inv_smul_eq_iff₀ two_ne_zero],
    fun v => f (LinearMap.ker (ad ((2 : ℝ)⁻¹ • w) * (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w) - 1) *
      ((4 : ℝ) • (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w)) - 1))) (fun c x a b => ?_) trivial⟩
  · have := T.mid
    rw [lie_sub, sub_eq_zero] at this
    simp only [smul_lie, lie_smul, this, lie_add, T.top, P.matrix_linear_eq_lem_7938 (T.mvpoly_poly_eq_lem_14 P) T.top]
    module
  · simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, smul_lie, lie_smul, lie_sub, b]
    linear_combination (norm := module) a • (8 : ℝ)⁻¹ • x

end PureShimura.N.A
