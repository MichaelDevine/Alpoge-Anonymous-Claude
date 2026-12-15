import Proofs.MatrixLinear.MixedShimuraMatrixDetEq
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.CombinatoricsGraphNs884
open Matrix PureShimura PureShimura.L Module
open MatrixLinearNs2372 (AbelianHeightsNs14 combinatoricsGraphDef_32 PolynomialRingsNs660)
open OptimalSubvarieties (linearRecurrenceDef)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem polynomial_rings_ne_zero_of_matrix_abs_lem {G : ℕ} (𝔭 : MatrixLinearNs2372.Lie G) : ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = submoduleDef_248 b) ↔ ∃ B, ρ x = combinatoricsGraphDef_32 B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : AbelianHeightsNs14 G ℤ →+* AbelianHeightsNs14 G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : MatrixMatrixSumStruct _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have separable_eq_lem_16 : ∀ m : M, ρ (submoduleDef_248 (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (mvpoly_poly_tot_deg_exists_lem_18 _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have mvpolyPolyAbsDef_78 : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((mvpoly_poly_tot_deg_exists_lem_18 x).symm.trans e))
  have polynomial_rings_mem_lem_312 : ∀ x, ρ x ∈ 𝔭 := fun x => mvpoly_poly_tot_deg_exists_lem_18 x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, mvpolyPolyAbsDef_78, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ polynomial_rings_mem_lem_312 x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, mvpolyPolyAbsDef_78 (e.trans (separable_eq_lem_16 ⟨B, show combinatoricsGraphDef_32 B ∈ 𝔭 from e ▸ polynomial_rings_mem_lem_312 x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • submoduleDef_248 (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, separable_eq_lem_16, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ submoduleDef_248) (b.equivFun.apply_symm_apply a).symm).trans (separable_eq_lem_16 _)⟩
  · rw [mvpoly_poly_tot_deg_exists_lem_18, mvpoly_poly_tot_deg_exists_lem_18, mvpoly_poly_tot_deg_exists_lem_18]
    refine sum_eq_of_matrix_lem_116 _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (separable_eq_lem_16 (T (b i) (b j))).symm.trans ((mvpoly_poly_tot_deg_exists_lem_18 _).trans (Finset.sum_congr rfl fun k _ => by simp [L, submoduleDef_248, LinearMap.toMatrix_apply]))
theorem abs_eq_lem_542 (D : PolynomialRingsNs280) (f : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, matrix_linear_eq_zero_lem_210 (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, ← matrix_eq_lem_1636, ← k, h]; simp
theorem finrank_submodule_matrix_exists_lem {n : ℕ} {P : CoreArithmeticNs1920 n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem tendsto_norm_eq_lem_4 {n : ℕ} {A : CoreArithmeticNs1920 n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := finrank_submodule_matrix_exists_lem (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := finrank_submodule_matrix_exists_lem (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem mvpoly_poly_eventually_of_tendsto_lem (m1 : OptimalSubvarieties.IsMatrixLinearIffPred110) (val_fld_5106 : OptimalSubvarieties.IsMatrixLinearIffPred6) (sp : MatrixLinearNs806.IsMatrixLinearExistsPred538) (g r) (𝔲 : OptimalSubvarieties.Sub r) : ∃ (n : ℕ) (D : SchemesCurvesNs262 n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = submoduleDef_248 b) ↔ ∃ B, ρ x = combinatoricsGraphDef_32 B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -OptimalSubvarieties.IsConvexMeasureLtPred g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ OptimalSubvarieties.subsetEqualIndicator g 𝔲 := by
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := val_fld_5106 g r
  obtain ⟨n, L, ρ, mvpolyPolyAbsDef_78, polynomial_rings_eq_lem_3886, it, matrix_linear_le_of_matrix_lem_2⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : linearRecurrenceDef (0 : ℚ) 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have matrix_linear_le_lem_2338 : ∀ (t c : ℚ) a (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S, t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, PolynomialRingsNs660 a → ∃ x, ρ x = linearRecurrenceDef c a 0 0 := fun c a h =>
    (polynomial_rings_eq_lem_3886 _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, PolynomialRingsNs660 a ∧ ρ x = linearRecurrenceDef c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((polynomial_rings_eq_lem_3886 _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have matrix_linear_iff_lem_906 : ∀ {x c a v S}, PolynomialRingsNs660 a → ρ x = linearRecurrenceDef c a v S → ρ (ad L ℚ w *ᵥ x) = linearRecurrenceDef 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [matrix_linear_le_of_matrix_lem_2, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [OptimalSubvarieties.matrixLinearDef_962]
  have matrix_linear_eq_lem_2250 : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => mvpolyPolyAbsDef_78 (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      matrix_linear_iff_lem_906 s0 (matrix_linear_iff_lem_906 s0 (matrix_linear_iff_lem_906 h e)), matrix_linear_iff_lem_906 s0 (matrix_linear_iff_lem_906 h e), matrix_linear_iff_lem_906 h e, li, matrix_linear_le_lem_2338]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have linear_recurrence_eq_lem_476 := abs_eq_lem_542 D ⟨⟨fun z => ψ z ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, mvpolyPolyAbsDef_78 (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [mvpolyPolyAbsDef_78 (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, matrix_linear_le_lem_2338]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [mvpolyPolyAbsDef_78 (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [matrix_linear_le_of_matrix_lem_2, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [OptimalSubvarieties.matrixLinearDef_962]), matrix_eq_lem_1636, matrix_eq_lem_1910,
      mvpolyPolyAbsDef_78 (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [matrix_linear_iff_lem_906 (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (OptimalSubvarieties.subsetEqualIndicator g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => mvpolyPolyAbsDef_78 ?_⟩, ρ, mvpolyPolyAbsDef_78,
    fun A => (hp A).symm.trans (polynomial_rings_eq_lem_3886 A), it, matrix_linear_le_of_matrix_lem_2, by rw [hw, OptimalSubvarieties.IsConvexMeasureLtPred, ← neg_one_smul ℚ (linearRecurrenceDef _ _ _ _), matrix_linear_le_lem_2338]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) matrix_linear_eq_lem_2250
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((matrix_linear_iff_lem_906 h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := matrix_linear_iff_lem_906 h' e'
    have f' := matrix_linear_iff_lem_906 s0 f
    rw [q, mulVec_smul, map_smul, f, matrix_linear_le_lem_2338] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [mvpolyPolyAbsDef_78 (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from linear_recurrence_eq_lem_476 y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, matrix_linear_eq_lem_12614] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => mvpolyPolyAbsDef_78 ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, matrix_linear_le_of_matrix_lem_2, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [OptimalSubvarieties.matrixLinearDef_962, z0]
    · have := congrArg (· *ᵥ s) (tendsto_norm_eq_lem_4 matrix_linear_eq_lem_2250 k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (matrix_linear_eq_lem_9940 𝔲 _).1 p
    exact (matrix_linear_iff_lem_906 s0 e).trans (by rw [map_smul, e, matrix_linear_le_lem_2338]; simp)

end MixedShimura.MatrixLinearNs6.CombinatoricsGraphNs884
