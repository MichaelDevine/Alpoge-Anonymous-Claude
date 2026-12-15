import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset PureShimura.L
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 MatrixStruct80 polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 CoreArithmeticNs466)
open CoreArithmeticNs3740.A MatrixLinearNs1676 MatrixLinearNs1676.MatrixLinearNs2072
open MatrixLinearNs1676.CoreArithmeticNs170 hiding M
variable {D H H' : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a f : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {y : IsPolynomialRingsEqPred490 H.n ℝ} {l α : CoreArithmeticNs1920 D.n ℚ}
theorem core_arithmetic_mem_lem_652 (i : Fin D.n) : core_arithmetic_le_lem_4244 ρ (Pi.single i 1) = ρ i := by simp [core_arithmetic_le_lem_4244]
theorem val_eq_of_mvpoly_poly_lem_16 : PolynomialRingsNs1066 (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [PolynomialRingsNs1066, one_mulVec, core_arithmetic_mem_lem_652]
theorem matrix_linear_eq_lem_6662 (x : IsPolynomialRingsEqPred490 H.n ℚ) : matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (core_arithmetic_le_lem_4244 ρ (φ *ᵥ x)) := (separable_eq_lem_16 _).trans (by
  rw [show core_arithmetic_le_lem_4244 ρ (φ *ᵥ x) = _ from separable_eq_lem_16 (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, submodule_eq_lem_266])
theorem convex_measure_iff_lem_92 {X : CoreArithmeticNs1920 m ℂ} : X ∈ ConvexMeasureCellNs6 ρ a φ ↔ ∀ s ∈ PolynomialRingsNs1066 ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => matrix_linear_eq_lem_6662 (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, sum_mem_of_submodule_lem_6 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem sumDef_204 (x : IsPolynomialRingsEqPred490 H.n ℚ) : core_arithmetic_le_lem_4244 ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ) :=
  sum_mem_of_submodule_lem_6 (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem mvpoly_poly_tot_deg_eq_lem_16 (h : f ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a φ)) (x : IsPolynomialRingsEqPred490 H.n ℚ) : Commute f (core_arithmetic_le_lem_4244 ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (sumDef_204 x) fun s k => (h s k).symm
theorem matrix_linear_exists_lem_1364 (p : Pair D m ρ ψ a z t e) (x : IsPolynomialRingsEqPred490 D.n ℚ) : core_arithmetic_le_lem_4244 ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem polynomial_rings_eq_lem_7266 (d : ArtinGaloisNs2300 ρ ψ a y₀ z t e) (k : MatrixLinearProductsNs ρ ψ z y₀) (u : MatrixLinearNs2122 H D φ c) (hy : submoduleMatrixMatrixDef_2 φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ ConvexMeasureCellNs6 ρ a φ, b * polynomial_rings_eq_of_matrix_lem_166 f = polynomial_rings_eq_of_matrix_lem_166 f * b) (U : CoreArithmeticNs466 ρ ψ a (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, MatrixLinearNs2076 ψ a f (Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ)) (Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a (φ * φ'))) ![LinearMap.range (core_arithmetic_le_lem_4244 ρ),
      LinearMap.range (core_arithmetic_le_lem_4244 ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ y + c))) ∧
    ∀ x, core_arithmetic_le_lem_4244 ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := matrix_linear_eq_lem_6374 p
  have linear_recurrence_eq_lem_486 := matrix_linear_eq_lem_5316 p d.cut.matrix_linear_eq_lem_14106.2.2.2 k hy
  have le : ∀ {H : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => matrix_linear_exists_lem_1364 p _))
  have n1 := submodule_prop_lem p (matrix_linear_eq_lem_2068 d.cut.matrix_linear_eq_lem_14106.1) (y := y₀) (by simpa [matrix_eq_lem_870] using d.cut.matrix_linear_eq_lem_14106.2.2.2) (by simpa [matrix_eq_lem_870] using k)
  have convex_measure_eq_lem_564 : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (PolynomialRingsNs1066 (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.convex_measure_eq_lem_564 b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (val_eq_of_mvpoly_poly_lem_16.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (PolynomialRingsNs1066 (H := D) ρ a 1) := le_antisymm (fun x r => linear_recurrence_mem_of_submodule_lem_8 n1 fun b s => linear_recurrence_eq_of_matrix_lem_16 (Commute.symm r) (convex_measure_eq_lem_564 b s)) le
  have cm : ∀ {H : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a φ) ↔ polynomial_rings_eq_of_matrix_lem_166 b ∈ ConvexMeasureCellNs6 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map matrix_inj_eq_lem_44⟩).trans convex_measure_iff_lem_92.symm
  have supp_coeff_eq_lem_2 : ∀ {b}, f * b * f = b → polynomial_rings_eq_of_matrix_lem_166 f * polynomial_rings_eq_of_matrix_lem_166 b * polynomial_rings_eq_of_matrix_lem_166 f = polynomial_rings_eq_of_matrix_lem_166 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (contDef_18 ρ (submoduleMatrixMatrixDef_2 φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [supp_coeff_eq_lem_2 s, show ∀ v, matrix_linear_eq_lem_5424 ρ (mvpoly_poly_eq_lem_10 v) = Complex.ofRealHom.mapMatrix (contDef_18 ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [matrix_linear_eq_lem_5424, contDef_18, Fintype.linearCombination_apply, Matrix.sum_apply, mvpoly_poly_eq_lem_10, artin_galois_iff_lem_86, polynomial_rings_eq_of_matrix_lem_166], ← show _ = polynomial_rings_eq_of_matrix_lem_166 b from matrix_eq_lem_1210 Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have polynomial_rings_eq_lem_3538 := cm.2 U.ideal_mem_of_mvpoly_poly_lem_26.2.2.1
  refine ⟨⟨Ψ, ⟨sk, matrix_linear_eq_lem_11238 p, d.pair.2, fun b r => ⟨convex_measure_eq_lem_564 b (hS ▸ r), polynomialRingsDef_528 p.cm.2.2.2.1 (convex_measure_eq_lem_564 b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, submodule_prop_lem p u hy linear_recurrence_eq_lem_486, fun b r => ⟨?_,
    (Commute.of_map matrix_inj_eq_lem_44 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.ideal_mem_of_mvpoly_poly_lem_26.1, sk.iff.2 U.ideal_mem_of_mvpoly_poly_lem_26.2.1, polynomial_rings_eq_lem_3538⟩, fun b r s k =>
    sk.polynomialRingsDef_124 ?_ (r s k), fun b r s matrix_linear_eq_lem_4104 => ?_, fun g g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 => ?_⟩, val_eq_of_mvpoly_poly_lem_16 (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.ideal_mem_of_mvpoly_poly_lem_26.2.2.2 (fun i => x i) (by simpa only [matrix_linear_eq_lem_6662, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact matrix_linear_exists_lem_1364 p _
  · rintro _ ⟨x, rfl⟩; exact matrix_linear_exists_lem_1364 p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ sumDef_204 (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [matrix_linear_eq_lem_11238 p, matrix_linear_eq_lem_5936 p _]
  · have := mvpolyPolyIdealDef_138 p linear_recurrence_eq_lem_486 _ (matrix_linear_eq_lem_7920 p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [matrix_linear_eq_lem_2800, ← map_mul, matrix_eq_lem_480] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => matrix_linear_eq_lem_4104 (matrix_inj_eq_lem_44 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hΨ g _ rfl (sk.threeSiteGhzOrWittVar.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (polynomial_rings_eq_of_matrix_lem_166 f, polynomial_rings_eq_of_matrix_lem_166 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (polynomial_rings_eq_of_matrix_lem_166 f, polynomial_rings_eq_of_matrix_lem_166 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (coreArithmeticDef_2204 _ (mul_mem (mul_mem polynomial_rings_eq_lem_3538 r) polynomial_rings_eq_lem_3538) (by simp only [← mul_assoc, U.ideal_mem_of_mvpoly_poly_lem_26.1, mul_assoc _ f f])).eq)
    (submodule_mem_lem_80 (convex_measure_iff_lem_92.1 r))) artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  refine ⟨h1, h2, sk.threeSiteGhzOrWittVar.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (polynomial_rings_eq_of_matrix_lem_166 1 *ᵥ fun i => x i)
    rw [matrix_linear_eq_lem_6662, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, core_arithmetic_mem_lem_652 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := core_arithmetic_eq_lem_23628 fun i => x i
  rw [matrix_linear_eq_lem_6662] at r
  exact ⟨_, sum_mem_of_submodule_lem_6 (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem matrix_linear_eq_lem_13618 (p : Pair D m ρ ψ a z t e) {h : CoreArithmeticNs1920 D.n ℝ} {A : CoreArithmeticNs1920 m ℝ} (u : Lift ρ ψ a h A) :
    matrix_linear_le_lem_12 ψ A * A = 1 ∧ A * matrix_linear_le_lem_12 ψ A = 1 ∧ ∀ v, A * contDef_18 ρ v * matrix_linear_le_lem_12 ψ A = contDef_18 ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((matrix_linear_eq_lem_6374 p).threeSiteGhzOrWittVar.1 u.1)
  ⟨(matrix_linear_eq_lem_6374 p).threeSiteGhzOrWittVar.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem schemes_curves_eq_lem_220 {A A' x y : CoreArithmeticNs1920 m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem matrix_linear_le_lem_170 (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.MatrixLinearNs62 D α) (h : l * α = α * t i) {A : CoreArithmeticNs1920 m ℝ} (u : Lift ρ ψ a (artin_galois_iff_lem_86 α) A)
    (v : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * matrix_linear_le_lem_12 ψ A) (contDef_18 ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, artin_galois_iff_lem_86 α *ᵥ w = v := ⟨_, (prod_exists_lem b).symm.core_arithmetic_mem_lem_6 v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (matrix_linear_eq_lem_13618 p u).2.2, schemes_curves_eq_lem_220 (matrix_linear_eq_lem_13618 p u).1, matrix_linear_eq_lem_120 (show submoduleMatrixMatrixDef_2 l * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * submoduleMatrixMatrixDef_2 (t i) from (matrix_eq_lem_2850 l α).symm.trans (h ▸ matrix_eq_lem_2850 _ _))]
  refine (Function.LeftInverse.injective (prod_exists_lem b).core_arithmetic_mem_lem_6).eq_iff.trans ⟨fun r => (submodule_iff_lem_198 (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (IsMvpolyPolyExistsPred142 _).toSubmodule.comap (contDef_18 ρ))).2 (fun x s => show Commute _ (contDef_18 ρ (matrix_linear_prop_of_prime_lem_26 x)) from core_arithmetic_eq_lem_24018 (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (matrix_linear_iff_lem_1258.2 fun g => (matrix_iff_lem_134 g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    matrix_linear_mem_of_submodule_lem_246 (S := {e i}) (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (matrix_eq_lem_1592 _ x).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((k x).2 (s _ rfl).symm))⟩
theorem ideal_exists_of_mvpoly_poly_lem_10 {g g' L : CoreArithmeticNs1920 D.n ℝ} (h : MatrixLinearNs2814 D.L g) (i : g * g' = 1) (k : MatrixLinearNs2814 D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [matrix_linear_eq_lem_120 (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have linear_recurrence_eq_lem_486 : Lᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * L := by rw [← congrArg (· * L) (k.matrix_linear_mem_lem_2370 j), mul_assoc, j, mul_one]
  have linear_recurrence_eq_lem_500 : g'ᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.core_arithmetic_eq_lem_90 i).matrix_linear_mem_lem_2370 (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine matrix_linear_eq_lem_11028 two_pos (((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * matrix_linear_mem_lem_2370 D.L ℝ - matrix_linear_mem_lem_2370 D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * linear_recurrence_eq_lem_486 - (1 + Lᵀ) * linear_recurrence_eq_lem_500 * (L - 1) - linear_recurrence_eq_lem_486 * g * (L - 1)
theorem MatrixLinearNs2122.tensor_liouville_le_lem_2 (u : MatrixLinearNs2122 H D φ c) {g : CoreArithmeticNs1920 D.n ℝ} (h : MatrixLinearNs2814 D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, submoduleMatrixMatrixDef_2 φ *ᵥ w = g *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : IsPolynomialRingsEqPred490 H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ x + c) = submoduleMatrixMatrixDef_2 φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((submoduleMatrixMatrixDef_2 φ *ᵥ · + c) '' H.X) = (submoduleMatrixMatrixDef_2 φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := matrix_linear_eq_lem_120 (show submoduleMatrixMatrixDef_2 φ * (of w)ᵀ = g * submoduleMatrixMatrixDef_2 φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : MatrixLinearNs2814 H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.matrix_linear_le_of_matrix_lem_2]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (submoduleMatrixMatrixDef_2 φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => MatrixLinearNs826.MatrixLinearNs1796.core_arithmetic_prop_of_tendsto_lem_2 m j p p') fun v r => ⟨g'' *ᵥ v,
    MatrixLinearNs826.MatrixLinearNs1796.core_arithmetic_prop_of_tendsto_lem_2 (m.core_arithmetic_eq_lem_90 j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem matrix_det_eq_zero_lem_2 {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem mvpoly_poly_tot_deg_le_lem_236 {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : IsMatrixMatrixExistsPred24 N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, abelianHeightsDef_526, r1, k⟩ := matrix_linear_iff_lem_1012.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨abelianHeightsDef_526, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem matrixLinearDef_1552 {q : ℕ} (h : ∃ y : CoreArithmeticNs1920 m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem card_iff_lem_18 {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (core_arithmetic_le_lem_4244 ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (core_arithmetic_le_lem_4244 ρ), ← smul_mulVec, ← h]
  simpa only [core_arithmetic_le_lem_4244, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : CoreArithmeticNs1920 m ℝ} (h : CoreArithmeticNs2466 ψ)
include h
theorem polynomial_rings_le_lem_442 (p : PolynomialRingsNs8 ψ J) (e1 : E * E = E) (e2 : matrix_linear_le_lem_12 ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (matrix_linear_le_lem_12 ψ (k * E) * (k * E)).trace ≤ (matrix_linear_le_lem_12 ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : matrix_linear_le_lem_12 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : matrix_linear_le_lem_12 ψ E = E)
include g1 g2 e2
theorem mvpolyPolyDef_420 : g * E = E * g := by
  have := congrArg (matrix_linear_le_lem_12 ψ) (show matrix_linear_le_lem_12 ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.mvpoly_poly_det_exists_lem_2, map_sub, h.mvpoly_poly_eq_lem, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (coreArithmeticDef_2204 : g * (J * E) = J' * E * g) (linear_recurrence_eq_lem_486 : k * E = k) (linear_recurrence_eq_lem_500 : E * k = k) (c' : Commute J' k)
include b coreArithmeticDef_2204 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 c'
theorem IsDerivExistsPred14 : Commute J (matrix_linear_le_lem_12 ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := mvpolyPolyDef_420 h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : matrix_linear_le_lem_12 ψ g * k = E * matrix_linear_le_lem_12 ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, linear_recurrence_eq_lem_500]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + coreArithmeticDef_2204 * matrix_linear_le_lem_12 ψ g * k * g + J' * E * i * k * g + J' * linear_recurrence_eq_lem_500 * g - J' * linear_recurrence_eq_lem_486 * g +
    c'.eq * E * g - k * coreArithmeticDef_2204 + k * g * b.eq + k * s * J + linear_recurrence_eq_lem_486 * g * J - i * k * g * J
theorem matrix_eq_lem_2652 (p : PolynomialRingsNs8 ψ J) (c : Commute J k) {q N : ℕ} (MatrixLinearNs996 : 0 < N) (core_arithmetic_eq_lem_10620 : ∀ x ∈ Λ m, q • matrix_linear_le_lem_12 ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (matrix_linear_le_lem_12 ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have h_mem_hyp_852 : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := matrix_linear_eq_lem_5578 h p c (IsDerivExistsPred14 h g1 g2 e2 b coreArithmeticDef_2204 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.mvpoly_poly_det_exists_lem_2, mul_assoc, trace_mul_comm (matrix_linear_le_lem_12 ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • matrix_linear_le_lem_12 ψ (q • k) * (q • matrix_linear_le_lem_12 ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (core_arithmetic_eq_lem_10620 _ hk) (add_mem (mul_mem (mul_mem (core_arithmetic_eq_lem_10620 _ hu) hk) h_mem_hyp_852) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ MatrixLinearNs996))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (matrix_linear_le_lem_12 ψ) eg, map_add, h.mvpoly_poly_eq_lem, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end PureShimura.CoreArithmeticNs300
