import Proofs.MatrixLinear.MatrixLinearNs1090MatrixSumEq
import Proofs.CombinatoricsGraph.MatrixLinearNs44CombinatoricsGraphLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs44
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

variable {D D' : PolynomialRingsNs280} {ι ι' : Type} {Γ : Subgroup (matrixLinearDef_768 D.n)} {Γ' : Subgroup (matrixLinearDef_768 D'.n)} {u : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} {u' : IsPolynomialRingsEqPred490 D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem prodDef_104 (c : SchemesCurvesNs954 D Γ k u) (r : ℕ) : SchemesCurvesNs954 D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ finrankDef_12 D from (c.finrankDef_12 p.1).1) (pow_mem (c.finrankDef_12 p.2).1 r), artin_galois_ne_zero_lem_638 (c.finrankDef_12 p.1).2 (matrix_linear_eq_lem_7852 (c.finrankDef_12 p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (matrix_linear_eq_lem_1584 (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem polynomial_rings_exists_lem_534 {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, SchemesCurvesNs954 D (D.core_arithmetic_eq_of_matrix_lem_476 3) (k + 1) θ := by
  obtain ⟨k, linear_recurrence_eq_lem_476, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 linear_recurrence_eq_lem_476
  exact ⟨k, fun i => ⟨B.artin_galois_prop_lem_1672 i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : ConvexMeasureNs1330)
include v
theorem polynomial_rings_prop_lem_1982 {E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) {Δ} (g : IsMatrixLinearIffPred64 e Γ Γ' Δ) (c : SchemesCurvesNs954 D Γ k u) (c' : SchemesCurvesNs954 D' Γ' k u') :
    SchemesCurvesNs954 E Δ k (artin_galois_exists_lem_240 e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ finrankDef_12 E from polynomial_rings_mem_lem_274 h v.ch (c.finrankDef_12 p.1).1) (polynomial_rings_mem_lem_628 h v.ch (c'.finrankDef_12 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z <;>
    obtain ⟨a, b⟩ := (core_arithmetic_iff_lem_788 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [core_arithmetic_iff_lem_100, polynomial_rings_eq_lem_5854, IsAbsPropPred2, mvpoly_poly_supp_eq_lem_38, core_arithmetic_eq_lem_17064 h v.ch a b]
    exact (congrArg₂ _ ((c.finrankDef_12 p.1).2 α i x a) ((c'.finrankDef_12 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((polynomial_rings_eq_lem_5854 u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := core_arithmetic_iff_lem_196 e z'
    obtain ⟨a', b'⟩ := (core_arithmetic_iff_lem_788 h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [polynomial_rings_eq_lem_5854, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (matrix_linear_eq_lem_1584 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (matrix_linear_eq_lem_1584 (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (core_arithmetic_iff_lem_100 _ _ _ _).symm⟩
theorem den (convexMeasureDef_320 : IsMatrixExistsPred116) {E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs1724 (E.submoduleDef_14 (arithmeticAction γ (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)))) Y → ∀ a, submoduleDef_248 a ∈ D.submoduleDef_14 x → ∃ b, (N : ℚ) • φ *ᵥ submoduleDef_248 a = submoduleDef_248 b := by
  obtain ⟨l, convexMeasureDef_320⟩ := convexMeasureDef_320 D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (core_arithmetic_iff_lem_788 h _ _).2 ⟨i, p.2 x i⟩
  rw [matrix_linear_eq_lem_4008 v (matrix_linear_iff_lem_886 v.lv (polynomial_rings_eq_lem_90 v.lv o)) (y := tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (matrix_linear_exists_lem_814 h v γ).1 o
  have linear_recurrence_eq_lem_486 : E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)) ≤ LinearMap.range ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := matrix_linear_le_lem_1848 ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (tendstoDef_18 e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (core_arithmetic_eq_lem_24304 h _ _ _ _).symm⟩, L.matrix_linear_iff_lem_1258.2 fun ψ => ⟨_, (congrArg (tendstoDef_18 e _) (L.matrix_iff_lem_134 ψ φ x).symm).trans (matrix_linear_iff_lem_416 ψ).symm⟩⟩
  have linear_recurrence_eq_lem_500 : ∀ a b, submoduleDef_162 (mvpoly_poly_eq_lem_28 e α β) *ᵥ tendstoDef_18 e a b = tendstoDef_18 e (submoduleDef_162 α *ᵥ a) (submoduleDef_162 β *ᵥ b) := fun a b => by rw [submoduleDef_162, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl
  have linear_recurrence_eq_lem_320 : ∀ {n} (γ : matrixLinearDef_768 n) a, submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.matrix_linear_eq_lem_8980 γ).2).trans (one_mulVec a))
  have linear_recurrence_eq_lem_844 : ∀ b, card_abs_prod_le_lem e 0 b ∈ (E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x))).map (submoduleDef_162 (mvpoly_poly_eq_lem_28 e α β)).mulVecLin → b = 0 := fun b ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ => by
    obtain ⟨a, rfl⟩ := linear_recurrence_eq_lem_486 abelianHeightsDef_260
    obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 ((linear_recurrence_eq_lem_500 a (φ *ᵥ a)).symm.trans complexAnalyticDef_38)
    rw [← y2, ← linear_recurrence_eq_lem_320 α a, core_arithmetic_le_lem_1694, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := convexMeasureDef_320 _ _ t fun b w _ => linear_recurrence_eq_lem_844 b w
  obtain ⟨y, core_arithmetic_le_lem_1694⟩ := artin_galois_iff_lem_76.1 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 h (L.matrix_linear_eq_lem_13516 z)) w)
  obtain ⟨a', y2⟩ := linear_recurrence_eq_lem_486 core_arithmetic_le_lem_1694
  obtain ⟨rfl, rfl⟩ : a' = submoduleDef_248 a ∧ φ *ᵥ a' = y := (core_arithmetic_iff_lem_662 _ _ _ _).1 y2
  obtain ⟨f, h_val_hyp_172⟩ := polynomial_rings_not_lem_24 (α.1 *ᵥ a) (submoduleDef_162 β *ᵥ φ *ᵥ submoduleDef_248 a) ⟨_, core_arithmetic_le_lem_1694, (linear_recurrence_eq_lem_500 _ _).trans (congrArg (tendstoDef_18 e · _) (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ a).symm)⟩
    fun b w => by simp [linear_recurrence_eq_lem_844 b w, matrixLinearDef_2]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← linear_recurrence_eq_lem_320 β (φ *ᵥ _), ← mulVec_smul, h_val_hyp_172]
  exact (congrArg _ (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ f).symm).trans (funext fun _ => by simp [submoduleDef_248])
theorem polynomial_rings_ne_zero_of_matrix_abs_lem (hk : IsMatrixLinearExistsPred430) (pc : TensorLiouvilleNs122) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (ms : IsCoreArithmeticLePred84) (convexMeasureDef_320 : IsMatrixExistsPred116) {S : WittSubspaceNs1120} (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) : IsArtinGaloisExistsPred476 S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := polynomial_rings_exists_lem_534 ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := polynomial_rings_exists_lem_534 B'
  obtain ⟨T, t1, t2⟩ := abelian_heights_eq_lem_8 ((v.primeDef_258 ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := galois_mem_lem_4 v norm_sum_eq_lem_28 (artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 E).1 3 three_pos)) (polynomial_rings_prop_lem_1982 v h (matrix_linear_exists_lem_814 h v) (prodDef_104 c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ prodDef_104 c' k)) ms artinGaloisDef_132
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v convexMeasureDef_320 h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : submoduleMatrixMatrixDef_2 α *ᵥ y ∈ PolynomialRingsNs280.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((core_arithmetic_iff_lem_788 h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := x1 _ z
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (matrixLinearDef_1564 (S.C D)) (matrixLinearDef_1564 (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 abelianHeightsDef_260
    obtain ⟨w', complexAnalyticDef_128, complexAnalyticDef_66⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ abelianHeightsDef_260
    obtain ⟨-, -, wittMvpolyPolyDef_84, matrix_linear_eq_lem_2250, -⟩ := (S.C D).wf _ _ _ _ u1
    have mvpolyPolyDef_574 : CoreArithmeticNs3900 w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ abelianHeightsDef_260).2.2.2.1
    have h_step_hyp_52058 : CoreArithmeticNs3900 w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ complexAnalyticDef_128).2.2.2.1
    have val_eq_of_prime_lem_22 : ∀ {α : CoreArithmeticNs1920 D.n ℚ}, D.MatrixLinearNs62 ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => val_mem_lem_76 i.1
    rw [matrix_iff_lem_62 matrix_linear_eq_lem_2250 mvpolyPolyDef_574] at polynomial_rings_eq_lem_4406
    have cc := (((CoreArithmeticNs3900.const A).mul matrix_linear_eq_lem_2250).mul (.const A')).mul h_step_hyp_52058
    have q : artinGaloisDef_8 (fun N => A * u N * A' * w' N) = injDef_100 (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : artinGaloisDef_8 u = injDef_100 β⁻¹ * (artinGaloisDef_8 w * injDef_100 α) := by rw [polynomial_rings_eq_lem_4406, ← mul_assoc, ← matrix_linear_eq_of_matrix_lem_1010, nonsing_inv_mul _ (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986), matrix_eq_lem_186, one_mul]
      rw [matrix_eq_lem_62, matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, core_arithmetic_eq_of_matrix_lem_304, matrixMatrixDef_106, matrixMatrixDef_106, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (injDef_100 α) (injDef_100 α⁻¹), ← matrix_linear_eq_of_matrix_lem_1010, mul_nonsing_inv _ (val_eq_of_prime_lem_22 i), matrix_eq_lem_186, one_mul, ← matrix_eq_lem_62,
        matrix_inj_eq_lem_12 fun N p => matrix_eq_lem_2002 (complexAnalyticDef_66 N p), core_arithmetic_eq_lem_19852, mul_one, matrix_linear_eq_of_matrix_lem_1010, Nat.cast_pow, sq]
    obtain ⟨Z, matrix_linear_mem_lem_1776⟩ := matrix_linear_exists_of_coprime_lem_2 cc q
    choose G matrix_linear_ne_zero_lem_38 using core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((matrix_zmod_iff_lem_18 cc (.const Z)).2 (q.trans (matrix_linear_mem_lem_1776 ▸ (core_arithmetic_eq_of_matrix_lem_304 Z).symm)) _ (pow_pos d0 2))) (matrix_dvd_lem_12 core_arithmetic_eq_lem_20322 artin_galois_eq_lem_6518)
    have matrix_linear_mem_lem_616 : matrixMatrixDef_106 (of G) = α * β⁻¹ := (matrix_linear_eq_of_ideal_lem (pow_pos d0 2)).1 (matrix_linear_mem_lem_1776 ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (matrix_linear_ne_zero_lem_38 i l).symm)
    have polynomialRingsDef_754 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (of G)) *ᵥ submoduleMatrixMatrixDef_2 β *ᵥ y = submoduleMatrixMatrixDef_2 α *ᵥ y := by
      rw [mulVec_mulVec, ← matrix_eq_lem_2850, matrix_linear_mem_lem_616, nonsing_inv_mul_cancel_right _ _ (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986)]
    obtain ⟨γ, g1, g2⟩ := (matrix_linear_eq_lem_7010 v.lv ⟨_, L', J, j⟩).1 (of G) (show LinearRecurrenceNs94 L' (matrixMatrixDef_106 (of G)) from matrix_linear_mem_lem_616 ▸ ⟨((isUnit_iff_isUnit_det _).2 (val_eq_of_prime_lem_22 i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986))), fun x => by
        have := mvpoly_poly_eq_lem_1986.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (val_eq_of_prime_lem_22 mvpoly_poly_eq_lem_1986)]⟩) _ (mvpoly_poly_eq_lem_1986.2.2.2 y m) (polynomialRingsDef_754.symm ▸ z)
    obtain ⟨t, core_arithmetic_le_lem_1694, δ, y2, h_val_hyp_172⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 wittMvpolyPolyDef_84)).2.2
    obtain ⟨s', s2, witt_subspace_eq_lem_2272⟩ := matrix_linear_eq_lem_12252 (core_arithmetic_le_lem_5742 _ _ _ abelianHeightsDef_260 complexAnalyticDef_38).2.2 (matrix_linear_eq_lem_3008 ((B'.sep _ (polynomial_rings_mem_lem_578 v.lv (t1 t core_arithmetic_le_lem_1694) z) _ (mvpoly_poly_eq_lem_1986.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← core_arithmetic_eq_lem_24950, ← h_val_hyp_172]
      exact (AbelianHeightsNs16.matrix_linear_eq_lem_4446 γ _).symm.trans (congrArg _ ((congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) _).symm.trans (by rw [submoduleDef_162, g2]; exact polynomialRingsDef_754)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ core_arithmetic_le_lem_1694, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have witt_subspace_eq_lem_3180 : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have witt_subspace_le_lem_560 : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y) i) := congrFun witt_subspace_eq_lem_2272
    simp only [polynomial_rings_eq_lem_5854, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, witt_subspace_le_lem_560]
    conv_lhs => rw [witt_subspace_eq_lem_3180 p.1.1, witt_subspace_eq_lem_3180 p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end PureShimura.MatrixLinearNs1090
