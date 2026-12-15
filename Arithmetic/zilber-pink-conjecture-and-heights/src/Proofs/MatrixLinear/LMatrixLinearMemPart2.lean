import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
variable {n n' : ℕ} {U V : MatrixLinearNs1520 n} {y : IsPolynomialRingsEqPred490 n ℝ}

theorem matrix_linear_mem_of_submodule_lem_112 {R : Type} [Field R] [CharZero R] {y : IsPolynomialRingsEqPred490 n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (IsPolynomialRingsEqPred490 n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem matrix_linear_iff_lem_1258 : y ∈ matrixLinearDef_666 U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := matrix_linear_mem_of_submodule_lem_112
theorem convex_measure_iff_lem_52 {y : IsPolynomialRingsEqPred490 n ℂ} : y ∈ core_arithmetic_le_lem U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := matrix_linear_mem_of_submodule_lem_112
theorem submodule_iff_lem_144 {x : IsPolynomialRingsEqPred490 n ℚ} (h : x ∈ U) : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem matrix_linear_iff_lem_854 {x : IsPolynomialRingsEqPred490 n ℚ} : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (matrix_linear_iff_lem_1258.1 h φ), submodule_iff_lem_144⟩
theorem submodule_iff_lem_198 {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} : matrixLinearDef_666 U ≤ W ↔ ∀ x ∈ U, matrix_linear_prop_of_prime_lem_26 x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem matrix_linear_iff_lem_238 : matrixLinearDef_666 U ≤ matrixLinearDef_666 V ↔ U ≤ V := submodule_iff_lem_198.trans (forall₂_congr fun _ _ => matrix_linear_iff_lem_854)
theorem matrix_linear_mem_lem_2534 : y ∈ matrixLinearDef_666 ⊤ := matrix_linear_iff_lem_1258.2 fun _ => trivial
theorem submodule_eq_lem_226 : matrixLinearDef_666 (U ⊓ V) = matrixLinearDef_666 U ⊓ matrixLinearDef_666 V := Submodule.ext fun _ => by
  simp only [matrix_linear_iff_lem_1258, Submodule.mem_inf, forall_and]
theorem submodule_iff_lem_50 : core_arithmetic_le_lem (U ⊓ V) = core_arithmetic_le_lem U ⊓ core_arithmetic_le_lem V := Submodule.ext fun _ => by
  simp only [convex_measure_iff_lem_52, Submodule.mem_inf, forall_and]
theorem submodule_iff_lem_170 {S : Set (MatrixLinearNs1520 n)} : y ∈ matrixLinearDef_666 (sInf S) ↔ ∀ U ∈ S, y ∈ matrixLinearDef_666 U := by
  simp only [matrix_linear_iff_lem_1258, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem matrix_linear_eq_lem_13676 (x x' : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (x + x') = matrix_linear_prop_of_prime_lem_26 x + matrix_linear_prop_of_prime_lem_26 x' := funext fun _ => Rat.cast_add _ _
theorem matrix_linear_eq_lem_5590 : matrixLinearDef_666 (U ⊔ V) = matrixLinearDef_666 U ⊔ matrixLinearDef_666 V := by
  refine le_antisymm (submodule_iff_lem_198.2 fun x h => ?_) (sup_le (matrix_linear_iff_lem_238.2 le_sup_left) (matrix_linear_iff_lem_238.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact matrix_linear_eq_lem_13676 a b ▸ Submodule.add_mem_sup (submodule_iff_lem_144 ha) (submodule_iff_lem_144 hb)
theorem matrix_eq_lem_1592 (α : Matrix (Fin n') (Fin n) ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : submoduleMatrixMatrixDef_2 α *ᵥ matrix_linear_prop_of_prime_lem_26 x = matrix_linear_prop_of_prime_lem_26 (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem matrix_eq_lem_2850 {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : submoduleMatrixMatrixDef_2 (α * β) = submoduleMatrixMatrixDef_2 α * submoduleMatrixMatrixDef_2 β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_870 : submoduleMatrixMatrixDef_2 (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_iff_lem_134 (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : φ ∘ (submoduleMatrixMatrixDef_2 α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [submoduleMatrixMatrixDef_2, mulVec, dotProduct, ← Rat.smul_def]
theorem submodule_matrix_iff_lem_6 {α : Matrix (Fin n') (Fin n) ℚ} {U' : MatrixLinearNs1520 n'} : y ∈ matrixLinearDef_666 (U'.comap α.mulVecLin) ↔ submoduleMatrixMatrixDef_2 α *ᵥ y ∈ matrixLinearDef_666 U' := by
  simp only [matrix_linear_iff_lem_1258, matrix_iff_lem_134, Submodule.mem_comap, mulVecLin_apply]
theorem submodule_mem_lem_98 (α : Matrix (Fin n') (Fin n) ℚ) : matrixLinearDef_666 (U.map α.mulVecLin) = (matrixLinearDef_666 U).map (submoduleMatrixMatrixDef_2 α).mulVecLin := by
  simp only [matrixLinearDef_666, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, matrix_eq_lem_1592]
theorem finrank_eq_lem_338 : finrank ℝ (matrixLinearDef_666 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : matrixLinearDef_666 U = Submodule.span ℝ (Set.range fun k => matrix_linear_prop_of_prime_lem_26 (b k)) := le_antisymm (submodule_iff_lem_198.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [matrix_linear_prop_of_prime_lem_26, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => submodule_iff_lem_144 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : MatrixMatrixSumStruct n}
theorem matrix_eq_lem_2154 (x : IsPolynomialRingsEqPred490 n ℚ) : ad L ℝ (matrix_linear_prop_of_prime_lem_26 x) = submoduleMatrixMatrixDef_2 (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, submoduleMatrixMatrixDef_2, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
theorem matrix_linear_eq_lem_6016 (x x' : IsPolynomialRingsEqPred490 n ℚ) : ad L ℝ (matrix_linear_prop_of_prime_lem_26 x) *ᵥ matrix_linear_prop_of_prime_lem_26 x' = matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x') := by
  rw [matrix_eq_lem_2154, matrix_eq_lem_1592]
theorem submodule_mem_lem_92 (φ : ℝ →ₗ[ℚ] ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) (x : IsPolynomialRingsEqPred490 n ℚ) : φ ∘ (ad L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [matrix_eq_lem_1910 (φ ∘ y), ← matrix_iff_lem_134, ← matrix_eq_lem_2154, matrix_eq_lem_1910 y]
  exact funext fun i => φ.map_neg _
theorem matrix_linear_mem_of_submodule_lem_232 {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ W) : ∀ x ∈ matrixLinearDef_666 U, ad L ℝ y *ᵥ x ∈ W :=
  (submodule_iff_lem_198 (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem matrix_linear_mem_of_submodule_lem_100 {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ matrixLinearDef_666 U, ∀ x' ∈ matrixLinearDef_666 V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => matrix_linear_mem_of_submodule_lem_232 fun x' b => ?_
  rw [matrix_eq_lem_1910]
  refine neg_mem (matrix_linear_mem_of_submodule_lem_232 (fun z c => ?_) x a)
  rw [matrix_eq_lem_1910, matrix_linear_eq_lem_6016]
  exact neg_mem (h z c x' b)

variable {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_iff_lem_510 (h : D.Sub U) : Lie.Sub D.L (matrixLinearDef_666 U) := matrix_linear_mem_of_submodule_lem_100 fun x a x' b => submodule_iff_lem_144 (h x a x' b)
theorem matrix_linear_iff_lem_1120 {z : IsPolynomialRingsEqPred490 D.n ℚ} : z ∈ D.cen U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [PolynomialRingsNs280.cen]
theorem matrix_linear_iff_lem_1038 : y ∈ matrixLinearDef_666 (D.cen U) ↔ ∀ x ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => matrix_linear_mem_of_submodule_lem_100 (W := ⊥) (fun x a z b => ?_) x a y h, fun h => matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_1120.2 fun x a => ?_⟩
  · rw [matrix_linear_iff_lem_1120.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← matrix_iff_lem_134, ← matrix_eq_lem_2154, h _ (submodule_iff_lem_144 a)]
    exact funext fun _ => φ.map_zero
theorem submodule_mem_lem_366 {S : Set (MatrixLinearNs1520 D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem matrix_linear_eq_lem_13516 (h : y ∈ D.X) : D.ConvexMeasureNs1540 (D.submoduleDef_14 y) y := ⟨h, submodule_mem_lem_366 fun _ => And.left, submodule_iff_lem_170.2 fun _ => And.right⟩
theorem abelian_heights_eq_lem_404 (h : D.ConvexMeasureNs1540 U y) : D.ArtinGaloisNs1668 U y := ⟨h.1, h.2.1, fun _ a => matrix_linear_iff_lem_510 h.2.1 y h.2.2 _ (submodule_iff_lem_144 a)⟩
theorem matrix_linear_mem_lem_2098 (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) : D.ArtinGaloisNs1668 (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => submodule_eq_lem_226.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem matrix_linear_eq_lem_10982 (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_eq_lem_152 (h : D.ArtinGaloisNs1668 U y) : finrank ℝ ↥(matrixLinearDef_666 U ⊓ D.pp y) = 2 * D.finrankDef_12 U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := matrixLinearDef_666 U ⊓ D.pp y) (q := matrixLinearDef_666 U ⊓ D.pp y) fun x a =>
    ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((matrix_linear_eq_lem_10982 h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem artinGaloisDef_50 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨linear_recurrence_eq_lem_486, -, -, -, -, -, linear_recurrence_eq_lem_500⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩ := linear_recurrence_eq_lem_486.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le mvpoly_poly_eq_lem_1986.1, (linear_recurrence_eq_lem_500 b mvpoly_poly_eq_lem_1986).2.2⟩

end PureShimura.L
