import Proofs.MatrixLinear.QMatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2616Iff26
import Proofs.ArtinGalois.ArtinGaloisNs2926CoprimeEq22

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.Q
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324)
open PureShimura.MatrixLinearNs806 (matrixMatrixDef_106 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564)
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear mvpoly_poly_eq_lem_4)
open PolynomialRingsNs1434 (submoduleMatrixDef MatrixLinearNs2076)
variable {D : PolynomialRingsNs280} {p M : ℕ} {γ : matrixLinearDef_768 D.n} {δ β : CoreArithmeticNs1920 D.n ℚ}
theorem combinatorics_graph_eq_lem_1996 {ℱ : ℕ → ℕ} (S : WittSubspaceNs1120) (cn : PureShimuraBounds.M.IsCardExistsPred16 ℱ) : PureShimuraBounds.M.IsMatrixLinearMemPred92 ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 combinatoricsGraphDef_40
  have is := z₀.is
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (cn D c 𝔱 M R combinatoricsGraphDef_40 z₀.convex_measure_le_lem_54) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (artin_galois_iff_lem_124 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact matrix_linear_mem_lem_268 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (artin_galois_iff_lem_124 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem combinatorics_graph_prop_lem_54 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S)
    (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (mk : PureShimuraBounds.M.IsCoprimeIffPred ℱ S) (rec : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (mvpoly_poly_tot_deg_exists_lem_44 : PureShimuraBounds.M.IsCoprimeEqPred ℱ S) : PureShimuraBounds.M.IsMatrixLinearEqPred1208 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  rintro D c 𝔱 _ T o m R combinatoricsGraphDef_40 z₀ rfl
  obtain ⟨M0, LinearRecurrenceNs110, is, -⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨x₀, rfl, xs⟩ := (abs_lt_lem_418 D _ 3 T o m R z₀).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 combinatoricsGraphDef_40.2.2.1
  have r := xs.linear_recurrence_le_lem
  obtain ⟨E, ev⟩ := matrix_linear_exists_lem_506 diffOnDiffProdDef tensor_liouville_eq_lem e2 MatrixLinearSizeNs en abs_lt_lem_418 matrixLinearDef_900 mk z₀
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (rec D (S.C D) _ 𝔱 R rfl combinatoricsGraphDef_40).1.2 (mvpoly_poly_tot_deg_exists_lem_44 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀))
    (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_160 ev) (matrix_linear_eq_lem_3750 diffOnDiffProdDef matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z₀.up xs (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ev, fx⟩ δ x y i ty polynomialRingsDef_452 matrix_linear_mem_lem_1776 pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.matrixLinearDef_900 N j k
  have F' : IsCoeffExistsPred14 v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ polynomialRingsDef_452 matrix_linear_mem_lem_1776
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← polynomialRingsDef_452] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (artin_galois_prop_of_prime_coprime_lem ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (measurableDef_2 N j A k l)
  obtain ⟨γ, d, d'⟩ := (artin_galois_iff_lem_124 is).1 b.1
  obtain ⟨γ', f, f'⟩ := (artin_galois_iff_lem_124 is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp k)) (pow_pos hp.pos j)
  have matrix_linear_mem_lem_1776 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, tensorLiouvilleDef_56, n₂, c⟩ := (matrixLinearDef_1564 (S.C D)).tot _ σ _ _ u₀ matrix_linear_mem_lem_1776 (Dvd.intro _ rfl) n₀ _ (artin_galois_iff_lem_260 (g • y))
  obtain ⟨β, q, rfl, c'⟩ := core_arithmetic_exists_lem_518 n₂ (artin_galois_eq_lem_326 d' y ▸ core_arithmetic_eq_lem_21866 n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (artin_galois_mem_lem_1330 ev.P ev.i l) _ x₂ tensorLiouvilleDef_56 n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (MatrixLinearNs1644.val_lt_lem_84 (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := artin_galois_exists_lem_82 is q
  have e : matrixMatrixDef_106 β.1 * o.mat δ * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, matrix_eq_lem_1324, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.abs_lt_lem_418 N j A k l (measurableDef_2 N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.polynomialRingsDef_124] using core_arithmetic_mem_lem_84 L r cg⟩
  rw [artin_galois_eq_lem_326 r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512, e] at sp
  have complex_analytic_eq_lem_432 := matrix_linear_eq_lem_14044 ev.P ev.i γ d (matrix_linear_eq_lem_13402 ev.P ev.i (matrix_linear_mem_lem_992 ev.P ev.i β.1 rc) (matrix_eq_lem_1324 β.1 _ ▸ matrix_linear_eq_lem_7030 ev.P ev.i (matrix_eq_lem_450
    (core_arithmetic_dvd_lem_168 (c' _ z0) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (core_arithmetic_dvd_lem_168 (core_arithmetic_ne_zero_lem_468 n₂ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl)) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)
      (matrix_eq_lem_450 (core_arithmetic_ne_zero_lem_468 n₀ _ _ matrix_linear_mem_lem_1776 (Dvd.intro_left _ rfl))))))))))
  rw [← matrix_eq_lem_1324, Units.inv_mul_cancel_right, e] at complex_analytic_eq_lem_432
  exact ⟨_, mul_mem q f, by rwa [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512], (artin_galois_iff_of_prime_lem ev.P ev.i hp (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp k)) (core_arithmetic_ne_zero_lem_468 n)).1 complex_analytic_eq_lem_432⟩
theorem combinatorics_graph_prop_lem_154 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (matrixLinearDef_1292 : IsFinrankEqPred26) (n1 : WittSubspaceWeightNs10) (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (hb : PureShimuraBounds.M.IsMatrixLinearMemPred92 ℱ S) (IsNormAbsLtPred : PureShimuraBounds.M.IsAbsExistsPred366 ℱ S) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S)
    (abs_ne_zero_lem_140 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) : PureShimuraBounds.M.IsPrimeLePred38 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r combinatoricsGraphDef_40 rec IsMvpolyPolyCoeffEventuallyPred _ den
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have := combinatoricsGraphDef_40.1.2.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨Δ, -, nat_deg_eq_fld_2, -⟩ := (matrixLinearDef_900 D C M T o m R z₀).1 r M ⊤
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 den (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (hb D C M T o m R z₀ c 𝔱 combinatoricsGraphDef_40) (IsNormAbsLtPred D C M T o m R z₀ c 𝔱 combinatoricsGraphDef_40 rec))) (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710
    (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_eq_lem_2064 al z₀.eq combinatoricsGraphDef_40.1) (abs_ne_zero_lem_140 D C M T o m R z₀)) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (abs_lt_lem_418 D C M T o m R z₀).2 (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n IsMvpolyPolyCoeffEventuallyPred.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, IsNormAbsLtPred⟩, ⟨IsMvpolyPolyCardExistsPred10, abs_ne_zero_lem_140⟩, abs_lt_lem_418, al⟩ δ x I τ ty polynomialRingsDef_452 IsMvpolyPolyCoeffNeZeroPred matrix_linear_le_lem_368
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, polynomialRingsDef_452, submodule_le_lem_102 matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.prod_ne_zero_lem_6 (δ • x)
  obtain ⟨Φ, b⟩ := (matrixLinearDef_1292 T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (MatrixLinearNs1644.schemes_curves_eq_lem_1672 s _ i).symm, ← e]
    exact div_mem (IsMvpolyPolyCoeffNeZeroPred i) (mem_algebraicClosure_iff.2 (by simpa only [artin_galois_eq_lem_146, inv_inv] using MatrixLinearNs1644.artin_galois_eq_lem_9266 IsMvpolyPolyCoeffNeZeroPred (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_linear_le_lem_368 IsMvpolyPolyCoeffNeZeroPred (den Δ x nat_deg_eq_fld_2 polynomialRingsDef_452 matrix_linear_le_lem_368.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_deg_eq_fld_2 η).1 l).1
  have q := prime_coprime_exists_lem hp (core_arithmetic_lt_lem_556 al j)
  have k := abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 _ q (.inl (core_arithmetic_lt_lem_556 al j))
  obtain ⟨η', h', a⟩ := IsNormAbsLtPred δ η x _ ty polynomialRingsDef_452 IsMvpolyPolyCoeffNeZeroPred q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_linear_le_lem_368.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem combinatorics_graph_prop_lem_1048 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (mvpolyPolyAbsDef_78 : AbsStruct34) (ub : UniformBounds) (fg : IsCoreArithmeticExistsPred24) (polynomial_rings_eq_lem_7266 : IsPrimeIffPred28) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (hb : PureShimuraBounds.M.IsMatrixLinearMemPred92 ℱ S) (st : PureShimuraBounds.M.MatrixLinearStruct122 ℱ S)
    (matrix_linear_le_lem_842 : PureShimuraBounds.M.IsMatrixLinearEqPred1208 ℱ S) (IsMvpolyPolyCardExistsPred10 : PureShimuraBounds.M.IsPrimeLePred38 ℱ S) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (fx : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (abs_ne_zero_lem_140 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (rec : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (deriv_norm_integral_le_lem_2 : PureShimuraBounds.M.IsMatrixLinearEqPred458 ℱ S) :
    PureShimuraBounds.M.TensorLiouvilleNs176 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  rintro D c 𝔱 _ T o m R combinatoricsGraphDef_40 z₀ rfl
  obtain ⟨M0, LinearRecurrenceNs110, is, -, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ PureShimuraBounds.M.CombinatoricsGraphNs270 m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (abs_lt_lem_418 D _ 3 T o m R z₀).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 combinatoricsGraphDef_40.2.2.1
    obtain ⟨i, n⟩ := m.prod_ne_zero_lem_6 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (polynomial_rings_exists_lem_664 _ x).trans a, .convexMeasureDef_16 fun l => (MatrixLinearNs1644.schemes_curves_eq_lem_1672 _ x l).symm ▸
      diffOnDiffProdDef.linear_recurrence_eq_lem_954 (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (b.polynomial_rings_exists_lem_10 i)) (b.polynomial_rings_exists_lem_10 l), (MatrixLinearNs1644.schemes_curves_eq_lem_1672 _ x i).trans (inv_mul_cancel₀ n)⟩
  have IsMvpolyPolyCoeffNeZeroPred := xs.linear_recurrence_le_lem
  obtain ⟨r, -, IsMvpolyPolyCoeffEventuallyPred, -, matrix_linear_iff_lem_120, den⟩ := fx.ex (deriv_norm_integral_le_lem_2 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀) (ℱ R)
  have := diffOnDiffProdDef.mono matrix_linear_iff_lem_120
  obtain ⟨Δ, -, nat_deg_eq_fld_2, -⟩ := (matrixLinearDef_900 D _ 3 T o m R z₀).1 r 3 ⊤
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 den (IsMvpolyPolyCardExistsPred10 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r combinatoricsGraphDef_40.up (rec D _ _ 𝔱 R rfl combinatoricsGraphDef_40).up IsMvpolyPolyCoeffEventuallyPred (by omega) den.up))
    (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (hb D _ 3 T o m R z₀ _ 𝔱 combinatoricsGraphDef_40) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (st D (S.C D) _ 𝔱 R rfl combinatoricsGraphDef_40) (matrix_linear_le_lem_842 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀ rfl)))) (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710
    (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_eq_lem_2064 al rfl combinatoricsGraphDef_40.1) (abs_ne_zero_lem_140 D _ 3 T o m R z₀)) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (abs_lt_lem_418 D _ 3 T o m R z₀).2 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef (ℱ (ℱ R)) D.n IsMvpolyPolyCoeffEventuallyPred.pos))
      (PureShimuraBounds.M.prime_eq_lem_202 xs.IsConvexMeasureExistsPred2)))))) ?_
  rintro p v hp ⟨⟨⟨den, matrix_linear_le_of_matrix_lem_2⟩, hb, st, matrix_linear_le_lem_842⟩, ⟨IsMvpolyPolyCardExistsPred10, abs_ne_zero_lem_140⟩, abs_lt_lem_418, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_linear_le_lem_368⟩ := (mvpolyPolyAbsDef_78 T m v.V p abs_lt_lem_418.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := matrix_linear_le_of_matrix_lem_2 δ x I τ ty rfl IsMvpolyPolyCoeffNeZeroPred matrix_linear_le_lem_368
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => matrix_linear_le_lem_842 δ x y i ty rfl z c.1
    (fg T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p abs_lt_lem_418.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (abs_lt_lem_418.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_deg_eq_fld_2 rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_deg_eq_fld_2 η).1 l).1
    have := (((abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 _ (prime_coprime_exists_lem hp (core_arithmetic_lt_lem_556 al j)) (.inl (core_arithmetic_lt_lem_556 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).tensor_liouville_prop_lem_2 u
    exact mvpoly_poly_val_lt_lem_4 (m.artin_galois_mem_lem_456 this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := (abs_lt_lem_418.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← polynomial_rings_exists_lem_664 t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356 ((f2 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356).1 un)
  obtain ⟨γ, q, e⟩ := (artin_galois_iff_lem_124 is).1 a
  replace polynomial_rings_eq_lem_7266 := fun y' => polynomial_rings_eq_lem_7266 D _ 3 T o m M0 LinearRecurrenceNs110 is rfl p v _ y' hp polynomial_rings_eq_of_mvpoly_poly_lem_1356
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (polynomial_rings_eq_lem_7266 _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (artin_galois_iff_lem_124 is).1 (d β l ((polynomial_rings_eq_lem_7266 _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end PureShimura.MatrixLinearNs2616
namespace PureShimura.MatrixLinearNs2616
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.Q PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open PureShimura.MatrixLinearNs806 hiding k
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open LT.A (inj_ne_zero_lem_10 inj_eq_lem_266 artin_galois_eq_lem_5694)
variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {δ : CoreArithmeticNs1920 D.n ℚ}
theorem val_iff_lem_234 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) {R} (B : PureShimuraBounds.ContainsSpecialLinear R) {a : ℂ} (h₀ : PureShimuraBounds.PolynomialRingsNs410 R a) : PureShimuraBounds.M.IsAbsLtPred38 (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 B
  have h := PureShimuraBounds.M.bij_iff_lem h₀
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_mem_lem_848 h₀) (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun b : {b : ℂ // PureShimuraBounds.PolynomialRingsNs410 R b} => PureShimuraBounds.M.matrix_linear_mem_lem_848 (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (diffOnDiffProdDef.matrix_linear_le_lem_990 b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := val_lt_of_mvpoly_poly_lem_10 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (mvpoly_poly_val_iff_lem_6 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (mvpoly_poly_val_iff_lem_6 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := combinatorics_graph_iff_lem_6.2 ((combinatorics_graph_iff_lem_6.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((combinatorics_graph_iff_lem_6.1 this).resolve_right fun z => z (k ⟨σ a, (PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 R a h₀).2.2.2.1 σ⟩))
theorem combinatorics_graph_iff_lem_146 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) {R} (B : PureShimuraBounds.ContainsSpecialLinear R) : PureShimuraBounds.M.ComplexAnalyticNs18 (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ PureShimuraBounds.M.CardStruct150 R, σ a = a :=
  PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_eq_lem_5428 R) (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun a : {a : ℂ // PureShimuraBounds.PolynomialRingsNs410 R a} => val_iff_lem_234 diffOnDiffProdDef B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    PureShimuraBounds.M.combinatorics_graph_mem_lem_44 fun a t => (h ⟨a, t⟩).2 σ k (s _ (PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_20 t) (h ⟨a, t⟩).1)) (max_le (diffOnDiffProdDef.polynomial_rings_eq_lem R) le_rfl)
theorem combinatorics_graph_eq_lem_936 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (fn : IsZetaLseriesExistsPred2) (mkPlacedTensor : IsMatrixLinearEqPred1402) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (cn : PureShimuraBounds.M.IsCardExistsPred16 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) : PureShimuraBounds.M.MatrixLinearStruct122 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D C c 𝔱 R e₀ combinatoricsGraphDef_40
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  have fx := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.at e₀ combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8 (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 combinatoricsGraphDef_40.2.2.1
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (cn D c 𝔱 3 R combinatoricsGraphDef_40 PureShimuraBounds.M.norm_abs_le_lem_8) (combinatorics_graph_iff_lem_146 diffOnDiffProdDef (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, matrix_linear_le_lem_842⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (matrix_linear_mem_lem_268 (matrix_linear_mem_lem_268 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (matrix_linear_le_lem_842 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
  have m₁ := core_arithmetic_eq_lem_21866 n a
  have m₂ := core_arithmetic_eq_lem_21866 n'' (inv_mem a')
  rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, ← mul_assoc, (matrix_linear_mem_lem_2120 γ').1, one_mul, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura.ConvexMeasureNs1604.matrix_linear_eq_lem_120 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (matrix_linear_eq_lem_9576 mkPlacedTensor matrix_linear_mem_of_mvpoly_poly_lem_134 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using matrix_dvd_lem_12 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := core_arithmetic_exists_lem_518 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := core_arithmetic_exists_lem_518 n₃ m₂
  replace e₁ := matrix_inj_eq_lem_12 e₁
  replace e₂ := matrix_inj_eq_lem_12 e₂
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 n₂) (core_arithmetic_ne_zero_lem_468 n₃)] at l
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 n) (core_arithmetic_ne_zero_lem_468 n'')] at li
  simp only [matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, inj_tot_deg_eq_lem ?_⟩
  rw [← mul_one (injDef_100 β), ← w'.i, ← mul_assoc, ← li, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, ← mul_assoc (artinGaloisDef_8 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (artinGaloisDef_8 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (injDef_100 (matrixMatrixDef_106 γ⁻¹.1)), ← matrix_linear_eq_of_matrix_lem_1010, (matrix_linear_mem_lem_2120 γ).1, matrix_eq_lem_186,
    one_mul, w'.i, mul_one]
end PureShimura.MatrixLinearNs2616
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
open MatrixLinearNs806 (CoreArithmeticNs3900 artinGaloisDef_8 injDef_100 matrix_eq_lem_62 core_arithmetic_eq_of_matrix_lem_304 matrix_inj_eq_lem_12 core_arithmetic_eq_lem_19852 matrix_linear_exists_of_coprime_lem_2 matrix_zmod_iff_lem_18 matrix_iff_lem_62 matrix_linear_eq_of_matrix_lem_1010 matrix_eq_lem_186 inj_tot_deg_eq_lem)
theorem artin_galois_exists_of_det_lem_4 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (fn : IsZetaLseriesExistsPred2) (ex : PolynomialRingsNs1434.IsPrimeValExistsPred12) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (cn : PureShimuraBounds.M.IsCardExistsPred16 ℱ) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) (nm : PureShimuraBounds.M.combinatoricsGraphDef_78 ℱ S) :
    PureShimuraBounds.M.IsAbsExistsPred366 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := fun D C M T o m R z₀ c 𝔱 combinatoricsGraphDef_40 r => by
  obtain ⟨M0, LinearRecurrenceNs110, is, _, -⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have b := combinatoricsGraphDef_40.2.1
  have k := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.at z₀.eq combinatoricsGraphDef_40.1 z₀.convex_measure_le_lem_54 (matrix_linear_iff_lem_120 D c 𝔱 b).1 combinatoricsGraphDef_40.2.2.1
  have fx : PureShimuraBounds.M.ComplexAnalyticNs18 (ℱ (ℱ R)) fun p v => ∀ σ, IsCoeffExistsPred14 v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ PureShimuraBounds.M.CardStruct150 (ℱ R), σ a = a :=
    PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (ℱ R)) (PureShimuraBounds.M.prime_eq_lem_224 (matrix_linear_le_lem_842.abs_exists_lem (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_20 (nm D C R z₀.eq combinatoricsGraphDef_40.1 M z₀.convex_measure_le_lem_54).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 fx (PureShimuraBounds.M.combinatorics_graph_lt_lem_456 M)) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 r.1.2 (cn D c 𝔱 M R combinatoricsGraphDef_40 z₀.convex_measure_le_lem_54)))
    fun p v hp ⟨⟨fx, matrix_linear_mem_of_mvpoly_poly_lem_134⟩, rc, hh⟩ δ η x d ty e mvpoly_poly_tot_deg_exists_lem_18 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 LinearRecurrenceNs110 (fx σ s).1
  obtain ⟨z, w, submodule_eq_lem_196, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := artin_galois_eq_lem_8370 fn h mu submodule_eq_lem_196
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' matrix_linear_mem_of_mvpoly_poly_lem_134 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_122 (artin_galois_eq_lem_3206 q (complex_analytic_iff_lem_66.1 h').2.2.2.2.1.choose_spec (complex_analytic_iff_lem_66.1 h).2.2.2.2.2.choose_spec)
    (artin_galois_prop_lem_334 h h' (core_arithmetic_ne_zero_lem_468 mu) (core_arithmetic_ne_zero_lem_468 submodule_eq_lem_196) l M0)) (coprime_eq_lem_22 g)
  obtain ⟨t, ht⟩ := prodDef_104 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ submodule_eq_lem_196 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, combinatorics_graph_exists_lem_32]
    exact ⟨artin_galois_prop_of_prime_coprime_lem_2 hp v co h' (core_arithmetic_eq_lem_25606 h) (hh _ ty).1.1 q, matrix_eq_lem_350 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one]⟩
  · have := m.artin_galois_eq_lem_9266 mvpoly_poly_tot_deg_exists_lem_18 (T.ρ η⁻¹ (m.z i))
    rwa [← T.matrix_linear_eq_lem_3452 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
