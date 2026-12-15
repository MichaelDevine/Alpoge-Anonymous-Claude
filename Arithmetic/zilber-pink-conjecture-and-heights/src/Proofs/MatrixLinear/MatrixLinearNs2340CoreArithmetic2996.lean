import Proofs.MatrixLinear.MatrixLinearNs2340MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2340
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarieties
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie IsMultiplicativeSpectrumPoint artinGaloisDef_132 absDef_314 TensorLiouvilleNs68 ConvexMeasureNs1122 combinatoricsGraphDef_32 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open OptimalSubvarieties (absDef_574 co artin_galois_eq_lem_4852 MatrixLinearNs1276 zmodDef_96 DetStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {Γ : Subgroup (matrixLinearDef_768 n)}

theorem core_arithmetic_prop_lem_2996 (f : MatrixLinearNs2372.PolynomialRingsNs2240) {γ : IsMultiplicativeSpectrumPoint g} {σ : ArtinGaloisNs1088 g} (h : TensorLiouvilleNs68 4 γ.1 1) (m : σ ∈ absDef_314 g) (k : MatrixLinearNs2372.arithmeticAction γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : MatrixLinearNs2372.matrixLinearDef_666 (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : MatrixLinearNs2372.submoduleAbsDef ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.val_fld_574 g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.val_fld_5038 g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, MatrixLinearNs2372.PolynomialRingsNs660], fun A p => by simp [z A p, MatrixLinearNs2372.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : combinatoricsGraphDef_32 γ.1 * J _ ℚ * (combinatoricsGraphDef_32 γ.1)ᵀ = J _ ℚ := ((f.val_fld_4024 g).2.1 γ).1
  rw [c (J _ ℚ), show (combinatoricsGraphDef_32 γ.1)ᵀ = combinatoricsGraphDef_32 γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : combinatoricsGraphDef_32 (γ * γ).1 = combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [matrix_linear_eq_lem_1886, matrix_linear_eq_lem_3598]; simpa using this
  have witt_subspace_eq_lem_2272 : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.val_fld_3264 _ γ.1 v 2 h two_pos (by rw [witt_subspace_eq_lem_2272, one_mulVec])).trans (one_mulVec v).symm))
theorem mvpoly_poly_supp_eq_zero_lem_18 (a : CoreArithmeticStruct268) : OptimalSubvarieties.PolynomialRingsNs58.MatrixLinearNs44 := ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166⟩
theorem polynomial_rings_prop_lem_1586 (a : CoreArithmeticStruct268) {β : IsMultiplicativeSpectrumPoint (g + r)} {T} (p : MatrixLinearNs1276 β) (h : TensorLiouvilleNs68 4 (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1) 1) (m : T ∈ absDef_574 g r) (k : MatrixLinearNs2372.arithmeticAction β.1 T = T) :
    β = 1 := by
  have H := mvpoly_poly_supp_eq_zero_lem_18 a
  obtain ⟨γ, b, c, d⟩ := H.matrix_linear_exists_lem_22 p
  obtain rfl : γ = 1 := core_arithmetic_prop_lem_2996 (σ := OptimalSubvarieties.tau_2 T) a.G.f (H.matrix_linear_exists_lem_938 d ▸ h) m.2 ((H.matrix_eq_lem_1976 d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (OptimalSubvarieties.PolynomialRingsNs58.matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 (combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1) (OptimalSubvarieties.PolynomialRingsNs58.matrixLinearDef_836 b) d.IsMatrixSumEqPred2 v))
  rw [H.polynomial_rings_mem_lem_434 hσ v hs d, OptimalSubvarieties.core_arithmetic_eq_lem_248] at k
  have linear_recurrence_eq_lem_486 := congrArg OptimalSubvarieties.polynomial_rings_eq_lem_2610 k
  have linear_recurrence_eq_lem_500 := congrArg OptimalSubvarieties.matrixLinearDef_1370 k
  rw [H.matrix_linear_eq_lem_10856 hσ _ hs', H.matrix_linear_eq_lem_10856 hσ _ hs, matrix_linear_eq_lem_3598, show MatrixLinearNs2372.toR 1 = 1 from matrix_eq_lem_1778, Matrix.one_mul, add_eq_left] at linear_recurrence_eq_lem_486
  rw [H.matrix_linear_eq_lem_4888 hσ _ hs', H.matrix_linear_eq_lem_4888 hσ _ hs, add_eq_left, OptimalSubvarieties.PolynomialRingsNs58.mvpolyPolyDef_12, linear_recurrence_eq_lem_486, (matrix_linear_eq_zero_lem_1312 _).1, smul_zero, add_zero] at linear_recurrence_eq_lem_500
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show OptimalSubvarieties.PolynomialRingsNs58.matrixLinearDef_836 b = 0 from Matrix.ext fun i j => by simpa [OptimalSubvarieties.submoduleMatrixMatrixDef_2] using congrFun (congrFun linear_recurrence_eq_lem_486 i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [OptimalSubvarieties.submoduleMatrixMatrixDef_2, OptimalSubvarieties.matrixMatrixDef_14] using congrFun (congrFun linear_recurrence_eq_lem_500 i) j, matrix_linear_eq_lem_3598]
  exact ((a.l.val_fld_346 g r).1 ℚ).2.1.trans matrix_linear_eq_lem_3598.symm
theorem matrix_linear_le_lem_1816 (matrixLinearDef_486 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158) {N : ℕ} (h : 0 < M) (d : N ∣ M) : artin_galois_eq_lem_4852 g r M ≤ artin_galois_eq_lem_4852 g r N :=
  let ⟨_, k⟩ := (matrixLinearDef_486 g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem matrix_linear_iff_lem_196 {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    ConvexMeasureNs1122 (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ ConvexMeasureNs1122 x x' ∧ ConvexMeasureNs1122 y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem polynomialRingsDef_2 (a : CoreArithmeticStruct268) {𝒯 h_step_hyp_59978} (b : DetStruct g r M 𝒯) (l : MatrixLinearNs2372.ConvexMeasureCellNs8 g' M h_step_hyp_59978) {s s'} {σ σ' : ArtinGaloisNs1088 g'} (p : s ∈ absDef_574 g r) (p' : s' ∈ absDef_574 g r)
    (q : σ ∈ absDef_314 g') (q' : σ' ∈ absDef_314 g') : ConvexMeasureNs1122 (co M (zmodDef_96 (g := g') (r := 0) s σ)) (co M (zmodDef_96 (g := g') (r := 0) s' σ')) ↔
      ConvexMeasureNs1122 (co M s) (co M s') ∧ ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ') := by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := polynomial_rings_eq_lem_4406 g r M
  have k : ∀ s ∈ absDef_574 g r, ∀ σ ∈ absDef_314 g', co M (zmodDef_96 (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (core_arithmetic_eq_lem_14890.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((mvpoly_poly_eq_lem_1986 σ (core_arithmetic_eq_lem_14890.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.val_fld_3636 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact matrix_linear_iff_lem_196 (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem matrix_linear_iff_lem_896 : Eqv D.IsWittSubspaceLePred2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from matrix_eq_zero_lem_294 (MatrixLinearNs1582.matrix_linear_mem_of_submodule_lem_118.1 o), sum_eq_zero_lem_176, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [sum_eq_zero_lem_176, add_zero, mul_one]⟩⟩

variable (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
def MatrixLinearNs556 (M : ℕ) (Λ : Subgroup (matrixLinearDef_768 B.D.n)) : Subgroup (matrixLinearDef_768 n) where
  carrier := {γ | ∃ β ∈ artin_galois_eq_lem_4852 g r M, ∃ δ ∈ Λ, MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [matrix_linear_eq_lem_1886, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [matrix_linear_eq_lem_3598, show submoduleDef_162 _ = _ from matrix_eq_lem_1670, show submoduleDef_162 _ = _ from matrix_eq_lem_1670]; exact PrimeStruct136 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 β).2 (core_arithmetic_eq_lem_376 δ).2 (core_arithmetic_eq_lem_376 _).1⟩
variable (a : CoreArithmeticStruct268)
include a
theorem IsArtinGaloisLtPred2 (lv : F.CanonicalHeights) {𝒯 Λ s t} (b : DetStruct g r M 𝒯) (p : e.IsComplexAnalyticIffPred M Γ) (i : WittSubspaceNs16 D μ₀ Γ s) (j : PureShimuraBounds.WittSubspaceNs16 B.D.L B.D.y₀ Λ t) :
    WittSubspaceNs16 D μ₀ (MatrixLinearNs556 e M Λ) (s * t) := by
  classical
  have : ∀ t : matrixLinearDef_768 B.D.n, ∃ u : matrixLinearDef_768 n, ∀ γ, ∀ β ∈ artin_galois_eq_lem_4852 g r M, ∀ δ, t⁻¹ * δ ∈ Λ → MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ) → u⁻¹ * γ ∈ MatrixLinearNs556 e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [matrix_linear_eq_lem_1886, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _]
      exact (R.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 _).2 (core_arithmetic_eq_lem_376 _).2 (core_arithmetic_eq_lem_376 _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.polynomial_rings_eq_lem_90 a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ core_arithmetic_le_lem_5742
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 core_arithmetic_le_lem_1694, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem matrix_linear_eq_lem_1916 {𝒯 β} (b : DetStruct g r M 𝒯) (d : 2 ∣ M) (s : β ∈ artin_galois_eq_lem_4852 g r M) : TensorLiouvilleNs68 4 (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1) 1 := fun i j =>
  (b.polynomial_rings_prop_of_mvpoly_poly_lem_702 β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := artinGaloisDef_752 e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem witt_subspace_eq_lem_6 {c : MatrixLinearNs642.CombinatoricsGraphNs30 B.D.L B.D.y₀ g' m} {τ 𝒯} (mvpoly_poly_le_of_submodule_lem : PureShimuraBounds.B.SchemesCurvesNs922 c τ) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (b : DetStruct (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, γ.1.map Int.cast *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (sep : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
      ConvexMeasureNs1122 (co M (sumDef_8 e τ μ)) (co M (sumDef_8 e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    MatrixLinearNs898 D μ₀ Γ (absDef_574 (g + g') (r + 0)) (co M) (OptimalSubvarieties.MatrixLinearNs192.TensorLiouvilleNs24 M) (sumDef_8 e τ) := by
  have polynomial_rings_mem_lem_312 : Set.MapsTo (sumDef_8 e τ) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (absDef_574 _ _) := fun μ h => (matrix_linear_mem_lem_1252 e a mvpoly_poly_le_of_submodule_lem h).1
  have s1 : ∀ W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, IsAbsExistsPred10 (absDef_574 _ _) (co M) (sumDef_8 e τ) W = MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 _ _ M) (sumDef_8 e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (polynomial_rings_mem_lem_312 (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (b.mem β).1 o
      exact ⟨(mvpoly_poly_supp_eq_zero_lem_18 a).mvpoly_poly_val_exists_lem_10 matrix_linear_le_lem_2040 (polynomial_rings_mem_lem_312 (w q)), μ, q, polynomial_rings_le_lem_1078 _ (polynomial_rings_mem_lem_312 (w q))⟩⟩
  have s2 : ∀ W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, IsAbsExistsPred10 (absDef_574 _ _) (co M) (sumDef_8 e τ) (OptimalSubvarieties.IsAbsExistsPred14 (Eqv D.IsWittSubspaceLePred2 Γ) W) = MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 _ _ M) (sumDef_8 e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := matrix_linear_iff_lem_896.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, matrix_linear_iff_lem_896.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨polynomial_rings_mem_lem_312, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := IsAbsExistsPred156 e (U := U) u a mvpoly_poly_le_of_submodule_lem pt q
    exact ⟨_, _, k, matrix_iff_lem_42 _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a mvpoly_poly_le_of_submodule_lem pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨h_step_hyp_27536, T', x, -, y, w⟩ := OptimalSubvarieties.PolynomialRingsNs58.U.PolynomialRingsNs2228.matrix_linear_mem_lem_2820 ⟨mvpoly_poly_supp_eq_zero_lem_18 a, a.G.f.val_fld_574, a.G.f.val_fld_4196, a.G.f.val_fld_6634, a.G.f.val_fld_6048, a.l.val_fld_3830, a.l.val_fld_1450, a.l.val_fld_4914,
      a.l.val_fld_3120, a.l.val_fld_6568, a.b.hB1⟩ b p u t1 (matrix_iff_lem_42 _) z
    obtain ⟨U, u, ne, k⟩ := abs_le_of_sum_lem e a mvpoly_poly_le_of_submodule_lem pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end MixedShimuraBounds.MatrixLinearNs2340
