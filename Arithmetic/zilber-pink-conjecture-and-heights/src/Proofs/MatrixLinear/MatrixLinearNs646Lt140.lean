import Proofs.MatrixLinear.MatrixLinearNs646PrimeEq202
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs646
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs832.Q (matrix_linear_iff_lem_1012 core_arithmetic_ne_zero_lem_468 card_prod_zmod_mem_lem card_sum_le_lem_134 core_arithmetic_eq_lem_6782 core_arithmetic_exists_lem_942 matrix_linear_ne_zero_lem_240)
open PureShimura.LT.A (B artin_galois_eq_lem_5694 IsAbsPropPred2 coreArithmeticDef_2886 matrix_eq_lem_372)
open PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 (submodule_le_lem_38)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974 matrix_inj_eq_lem_4 core_arithmetic_exists_lem_184 CoreArithmeticNs3214 matrixLinearDef_1564 core_arithmetic_eq_lem_21510 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 core_arithmetic_dvd_lem_190)
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear coeff_deg_sum_mem_lem IsSumEqZeroPred4 IsArtinGaloisExistsPred334 ArtinGaloisNs1938)
open PureShimura.Top.MatrixLinearNs2288 (matrix_linear_eq_of_inj_lem_58 matrix_linear_eq_zero_of_inj_lem_4 inj_eq_zero_lem_12 submodule_matrix_iff_lem_26 matrix_linear_eq_lem_5110)

variable {N M p : ℕ} {D D' : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {x : T.X}
theorem val_lt_lem_140 {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    PolynomialRingsNs402 fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, linear_recurrence_eq_lem_96, e⟩ := id h
  refine matrix_linear_eq_lem_9710 (matrix_linear_mem_lem_848 h) (matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_5476 fun a : f.rootSet ℂ => matrix_linear_mem_lem_848 ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((TensorLiouvilleNs16.T.combinatorics_graph_iff_lem_6 v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨linear_recurrence_eq_lem_96, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem tower (matrixDetMatrixDef_20 : IsMatrixExistsPred248) (C : D.LinearRecurrenceNs6) : ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := matrixDetMatrixDef_20 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.core_arithmetic_exists_lem_268 h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem artin_galois_eq_lem_9266 {k : CoreArithmeticNs2402} (r : m.WittSubspaceNs42 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (TensorLiouvilleNs16.T.polynomial_rings_prop_lem_1192 fun O h => m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) O
    (m.core_arithmetic_le_lem_2526 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.artin_galois_mem_lem_254 f))
theorem matrix_linear_eq_of_zmod_lem_140 (h : m.ArtinGaloisNs1088 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.deg_lt_fld_2.1.ne (by simpa using m.deg_lt_fld_2.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem polynomial_rings_exists_lem_664 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.ArtinGaloisNs1088 V x)
include is h
theorem witt_subspace_prop_lem_668 : ∃ x', m.ArtinGaloisNs1088 V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := matrix_linear_eq_of_zmod_lem_140 h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.matrix_linear_mem_lem_1776 l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.deg_eq_lem c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, polynomial_rings_exists_lem_664 _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, prodDef_104, -⟩ := is.prodDef_104
  obtain ⟨s, prodDef_104⟩ := prodDef_104 x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.matrix_linear_mem_lem_1776 l _ x).trans (by simp [div_eq_inv_mul]), prodDef_104, prodDef_104,
    mul_div_mul_left _ _ fun z => by simp [prodDef_104, z] at u, ← Finset.prod_div_distrib, matrix_linear_ne_zero_lem_240]
  exact prod_mem fun _ _ => r _ _
theorem matrix_linear_exists_lem_692 (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := matrix_linear_eq_of_zmod_lem_140 h
  obtain ⟨_, ε, prodDef_104, -⟩ := is.prodDef_104
  obtain ⟨s, prodDef_104⟩ := prodDef_104 x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [prodDef_104, prodDef_104, mul_div_mul_left _ _ fun z => by simp [prodDef_104, z] at u, matrix_linear_ne_zero_lem_240] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) {α z} (l : Top.SchemesCurvesNs922 D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) σ y u u' M, C.SchemesCurvesNs244 σ y y u → C'.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) u' → 0 < M →
      MatrixLinearNs774 (M * d) (u' (M * d)) 1 → MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨⟨U, matrix_linear_eq_of_matrix_lem_1332, ce, convexMeasureDef_126⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 matrix_linear_eq_of_matrix_lem_1332.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := core_arithmetic_exists_lem_184 (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, submoduleDef_248 a ∈ U → submoduleDef_248 A = α *ᵥ submoduleDef_248 a → B *ᵥ A = (d : ℤ) • a := fun a A u e => matrix_inj_eq_lem_4 (by
    rw [matrix_linear_eq_of_matrix_lem_974, hB, smul_mulVec, e, submodule_eq_lem_434, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w abelianHeightsDef_260 e using fun i => Submodule.mem_sup.1 (matrix_linear_eq_of_matrix_lem_1332.sup_eq_top.ge (Submodule.mem_top (x := submoduleDef_248 (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => MatrixLinearNs806.core_arithmetic_exists_lem_586 (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have MatrixLinearNs996 := mul_pos M0 (mul_pos d0 n1)
  refine core_arithmetic_dvd_lem_168 (core_arithmetic_ne_zero_lem_468 m M _ MatrixLinearNs996 (Dvd.intro _ rfl)) fun i j => ?_
  have core_arithmetic_ne_zero_lem_572 : submoduleDef_248 (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have combinatorics_graph_le_lem_1364 : submoduleDef_248 (A j) = α *ᵥ submoduleDef_248 (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_linear_mem_lem_14 core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 (pc D D' C C') (lin_indep_eq_lem_48 l (convexMeasureDef_126 y (C.wf _ _ _ _ m).1).1) m m' MatrixLinearNs996 core_arithmetic_ne_zero_lem_572 combinatorics_graph_le_lem_1364
  have linear_recurrence_eq_lem_486 := (((C.wf _ _ _ _ m).2.2.2.2 _ MatrixLinearNs996 ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show submoduleDef_248 (_ - a j) = submoduleDef_248 _ - submoduleDef_248 (a j) from funext fun _ => Int.cast_sub _ _, submodule_eq_lem_434, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (abelianHeightsDef_260 j))) i)
  have linear_recurrence_eq_lem_500 : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := witt_subspace_ne_zero_lem_262 B (fun s => by
    simpa using dvd_sub (polynomial_rings_exists_lem_690 s) (core_arithmetic_dvd_lem_190 c (A j) s)) i
  rw [mulVec_sub, q _ _ core_arithmetic_ne_zero_lem_572 combinatorics_graph_le_lem_1364, q _ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add linear_recurrence_eq_lem_486 (polynomial_rings_eq_lem_3516 i)).mul_left d) linear_recurrence_eq_lem_500)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert linear_recurrence_eq_lem_320 using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem schemes_curves_finite_of_mvpoly_poly_lem : IsArtinGaloisEqPred552 := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 matrixDetMatrixDef_20 core_arithmetic_exists_lem_408 prod_mem_of_submodule_lem_12 scheme_eq_lem_284 coreArithmeticDef_570 abs_lt_lem_418 lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, absMeasurableDef⟩ := triv core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc sp l
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 (S.C D')
  obtain ⟨T₁, o₁, m₁, h_eq_hyp_6804⟩ := tower matrixDetMatrixDef_20 (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804 α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have matrix_linear_mem_lem_1776 := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, MatrixLinearNs996, h⟩ := matrix_linear_eq_of_prime_lem_28 (R' := fun p v => ∀ M ∈ IsSumEqZeroPred4 D'.n p, ArtinGaloisNs1938 v (S.C D) M 0) (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (val_lt_lem_140 z0) (val_lt_lem_140 matrix_linear_mem_lem_1776))
    (matrix_linear_eq_lem_9710 (abs_lt_lem_418 D' _ 3 T o m three_pos dvd_rfl is).2 (abs_lt_lem_418 D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804).2)) (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710
      (matrix_linear_eq_lem_9710 (prime_eq_lem_202 (core_arithmetic_exists_lem_408 T' m' can)) (prime_eq_lem_202 (prod_mem_of_submodule_lem_12 T T' m m' L).1)) (prime_eq_lem_202 (scheme_eq_lem_284 T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (matrix_linear_eq_lem_9710 (un S al D' c 𝔱 b).1 (prime_eq_lem_202 (card_prod_zmod_mem_lem D'.n d0)))))
    fun p v hp ⟨⟨⟨linear_recurrence_eq_lem_96, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, scheme_eq_lem_284⟩, un, ad⟩ M AlgClosureLoc2 k σ y u IsMvpolyPolyCoeffNeZeroPred polynomial_rings_eq_lem_5384 polynomial_rings_eq_lem_4404 mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (IsMatrixLinearLePred76 v.V).coreArithmeticDef_730 (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [matrix_eq_lem_2004, matrix_dvd_lem_16, matrix_mem_lem_142]; exact sub_mem (intCast_mem _ _) (matrix_linear_lt_lem_400 _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 polynomial_rings_eq_lem_4404
      obtain ⟨x', mvpoly_poly_eq_zero_lem_82, q, r⟩ := witt_subspace_prop_lem_668 h_eq_hyp_6804 pt
      rw [polynomial_rings_exists_lem_664] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.finrankDef_12.1, (e.act w).2.2]
      have tensorPower := ((coreArithmeticDef_570 T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 mvpoly_poly_eq_zero_lem_82
      have rk : m'.WittSubspaceNs42 k w := fun i => ev i ▸ r k.toSubfield IsMvpolyPolyCoeffNeZeroPred _
      have fx := scheme_eq_lem_284 w k σ tensorPower rk polynomial_rings_eq_lem_5384 fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (core_arithmetic_eq_lem_6782 three_pos dvd_rfl
        (linear_recurrence_eq_lem_96.2 σ (polynomial_rings_eq_lem_5384 _ linear_recurrence_eq_lem_96.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w tensorPower
      have complexAnalyticDef_58 : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.matrix_linear_mem_lem_1776 i s _).trans (by rw [(L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)).2, s1])
      have polynomial_rings_eq_of_mvpoly_poly_lem_1356 : o.pr (s • L.l w) = submoduleMatrixMatrixDef_2 α *ᵥ o₁.pr x + z := by rw [polynomial_rings_exists_lem_664, pl, q]
      obtain ⟨u', mk', -⟩ := core_arithmetic_exists_lem_942 three_pos dvd_rfl (f1.2 σ (polynomial_rings_eq_lem_5384 _ f1.1 (matrix_linear_mem_lem_1776.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (matrix_linear_exists_lem_692 is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          complexAnalyticDef_58 i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact absMeasurableDef _ _ σ _ u u' M mk (polynomial_rings_eq_of_mvpoly_poly_lem_1356 ▸ mk') AlgClosureLoc2.1 (un _ (card_sum_le_lem_134 AlgClosureLoc2 ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (matrix_linear_exists_lem_692 is s2 (algebraicClosure k ℂ).toSubfield fun i => complexAnalyticDef_58 i ▸ mem_algebraicClosure_iff.2 (artin_galois_eq_lem_9266 rk _))
        (fun x r a => polynomial_rings_eq_lem_5384 x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, MatrixLinearNs996, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end PureShimura.MatrixLinearNs832.MatrixLinearNs646
