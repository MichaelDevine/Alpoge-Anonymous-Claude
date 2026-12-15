module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNat
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart5
public import Proofs.ArtinGalois.CurveReductionSmul

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) {J : ℝ} (he : X.CoreArithmeticNs26 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure IsPrimeExistsPred196 (c : s.σ.Γ) (e' : Fin (abelianHeightsDef_646 s.σ.g d) → (X.place l hl).val_fld_3638)
    (G : (X.place l hl).matrixLinearDef_232[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  prop_fld_254 : ∀ j i, (X.place l hl).reduction.submoduleDef_212
    (algebraMap X.F X.convex_measure_eq_lem_122 (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  matrix_linear_prop_of_finrank_lem_4 : (X.place l hl).reduction.IsFrame (algebraMap X.K X.L (C.artinGaloisDef_1550 c))
    fun j : Fin s.σ.coreArithmeticDef_362 => algebraMap X.K X.L (C.artinGaloisDef_428 c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.ArtinGaloisNs92 (algebraMap X.K X.L (C.artinGaloisDef_1550 c))
  val_fld_4328 : algebraMap X.K X.L (C.artinGaloisDef_428 c) ∈ (X.place l hl).reduction.W
  val_fld_3214 : (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (C.artinGaloisDef_1550 c)) = artinGaloisDef_278 (artinGaloisDef_1340 e' (la c))
  val_fld_4078 : (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (C.artinGaloisDef_428 c)) = artinGaloisDef_1564 (artinGaloisDef_1340 e' (la c))
  val_fld_516 : (X.place l hl).reduction.artinGaloisDef_2 (algebraMap X.K X.L (C.matrixDef_20 c)) = 1

include he

theorem core_arithmetic_eq_of_log_prime_lem (c : s.σ.Γ) {e' : Fin (abelianHeightsDef_646 s.σ.g d) → (X.place l hl).val_fld_3638}
    {G : (X.place l hl).matrixLinearDef_232[X][Y]}
    (matrix_linear_eq_zero_lem_1192 : ∀ a, e' a = (X.place l hl).reduction.combinatoricsGraphDef_30
      (algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4)))
    (hG : ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef (X.place l hl).matrixLinearDef_232
      ((X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (X.place l hl).coord))) (artinGaloisDef_1340 e' (la c)) G) :
    C.IsPrimeExistsPred196 hl c e' G := by
  classical
  obtain rfl : e' = _ := funext matrix_linear_eq_zero_lem_1192
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_hyp_58940 := (X.place l hl).good.core_arithmetic_prop_lem_38
  obtain ⟨sp, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_58940.artin_galois_exists_lem_100
  have hD : matrixLinearDef_196 X.F X.x (X.place l hl).coord ≠ 0 := MatrixLinearNs112.ArtinGaloisNs92.matrix_linear_ne_zero_lem_466 hx hz
  have h_step_hyp_7254 : ∀ a, e a ∈ X.SchemesCurvesStruct118 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_mem_hyp_3708 : ∀ a, e a ∈ X.submodule_eq_lem_8 l hl 4 := fun a => by
    rw [← he.prop_fld_2080 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_step_hyp_45142 : ∀ a, algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.ArtinGaloisNs3080 X.F X.x (X.place l hl).coord 4 (e a) from h_mem_hyp_3708 a).mem
  have h_step_hyp_2412 : ∀ i, artinGaloisDef_1340 e (la c) i ∈ X.SchemesCurvesStruct118 4 := fun i => by
    simp only [artinGaloisDef_1340, submoduleSumDef]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_step_hyp_7254 a) _
  set w : Fin 3 → X.K := fun i => artinGaloisDef_1340 e (la c) i / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4 with hw
  have h_step_hyp_25876 : ∀ i, algebraMap X.K X.L (w i) =
      submoduleSumDef (fun a => algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, artinGaloisDef_1340, submoduleSumDef, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_step_hyp_13802 : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_step_hyp_25876]; exact (MatrixLinearNs112.artin_galois_mem_lem_1318 h_step_hyp_45142 _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      matrixDef_200 (((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (MatrixLinearNs112.artin_galois_iff_lem_844 (k := X.convex_measure_eq_lem_122) (L := X.L) hx
      (MatrixLinearNs112.ArtinGaloisNs92.artin_galois_ne_zero_lem_836 X.F hz) (n := 4)).2 (h_step_hyp_2412 i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (w i))) =
      artinGaloisDef_1340 (fun a => (X.place l hl).reduction.combinatoricsGraphDef_30
        (algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [h_step_hyp_25876, (MatrixLinearNs112.artin_galois_mem_lem_1318 h_step_hyp_45142 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • submoduleSuppDef (X.place l hl).matrixLinearDef_232
        ((X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8582 h_step_hyp_58940 hz]
  have hc : ArtinGaloisNs2528 ((((4 : ℕ) : ℤ) • submoduleSuppDef X.convex_measure_eq_lem_122 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, h_step_hyp_40776, hfr, h_step_hyp_4652, hprim, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_submodule_exists_lem_6.coeff_mem_lem_32 X.F hsL h_step_hyp_13802 hc
  obtain ⟨-, -, hxr, hyr, -⟩ := mvpoly_poly_submodule_exists_lem_6.finrank_eq_lem_172 hsL h_step_hyp_13802 hc.toIsChart
  have hx1 : w 1 / w 0 = C.artinGaloisDef_1550 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.artinGaloisDef_428 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : artinGaloisDef_278 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.artinGaloisDef_1550 c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : artinGaloisDef_1564 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.artinGaloisDef_428 c) := by
    rw [← hy1, map_div₀]; rfl
  have h_eq_hyp_5890 := hG₀.CombinatoricsGraphNs350
  rw [hxL, hyL] at h_eq_hyp_5890
  have h_eq_hyp_8050 := (show ArtinGaloisNs2528 _ _ _ from C.schemes_curves_mem_lem_198 c).CombinatoricsGraphNs350
  rw [show artinGaloisDef_278 (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la c) i)) = algebraMap X.K X.L (C.artinGaloisDef_1550 c) from
      (map_div₀ _ _ _).symm,
    show artinGaloisDef_1564 (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e (la c) i)) = algebraMap X.K X.L (C.artinGaloisDef_428 c) from
      (map_div₀ _ _ _).symm] at h_eq_hyp_8050
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective) (h_eq_hyp_5890.convex_measure_mem_lem_14 h_eq_hyp_8050)
  have IsPolyCoeffNatDegLePred6 : (C.G c).natDegree = s.σ.coreArithmeticDef_362 := (C.schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le
  rw [IsPolyCoeffNatDegLePred6, hx1, hy1] at hfr
  rw [hx1, hy1] at core_arithmetic_eq_lem_15176
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (h_step_hyp_40776 j i).1, fun j i => (h_step_hyp_40776 j i).2, hfr, hx1 ▸ hprim, hy1 ▸ h_step_hyp_4652, hxr, hyr, core_arithmetic_eq_lem_15176⟩

private theorem artin_galois_exists_lem_234 :
    ∃ (e' : Fin (abelianHeightsDef_646 s.σ.g d) → (X.place l hl).val_fld_3638) (G : (X.place l hl).matrixLinearDef_232[X][Y]),
      C.IsPrimeExistsPred196 hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, matrix_linear_eq_zero_lem_1192, hG, -, -⟩ := C.coreArithmeticDef_826 l hl
  exact ⟨e', G, C.core_arithmetic_eq_of_log_prime_lem he hl _ matrix_linear_eq_zero_lem_1192 hG⟩

theorem artin_galois_prop_lem_800 : (C.matrixDef_10 (.inl (C.pair l).1)).ArtinGaloisNs1820 l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.artinGaloisDef_428 (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.artin_galois_exists_lem_234 he hl
  have matrix_linear_eq_lem_8968 : ArtinGaloisNs1122 (C.artinGaloisDef_1550 (C.pair l).1) (C.artinGaloisDef_428 (C.pair l).1) (C.G (C.pair l).1) :=
    (C.schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658
  have IsPolyCoeffNatDegLePred6 : (C.G (C.pair l).1).natDegree = s.σ.coreArithmeticDef_362 := (C.schemes_curves_mem_lem_198 _).coeff_nat_deg_eq_lem s.σ.two_le
  have hfd : (C.matrixDef_10 (.inl (C.pair l).1)).degree_2 = s.σ.coreArithmeticDef_362 := matrix_linear_eq_lem_8968.natDegree_eq.symm.trans IsPolyCoeffNatDegLePred6
  refine ⟨matrix_linear_eq_lem_8968, fun a ha => ?_, hr.isPrimitive.mem, hr.val_fld_4328, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.coreArithmeticDef_362 :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.matrix_linear_prop_of_finrank_lem_4.coeff_iff_of_deg_lem_2 hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, MatrixLinearNs112.val_iff_lem_396, map_inv₀]
    change ((X.place l hl).reduction.artinGaloisDef_2 (algebraMap X.K X.L (C.matrixDef_20 (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.val_fld_516, inv_one]

omit he in
private theorem artin_galois_prop_lem_2496 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.LinearRecurrenceNs y) (P : F[X][Y]) : η.LinearRecurrenceNs (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem artin_galois_mem_lem_388 :
    C.IsAbsLtPred36 (.inl (C.pair l).1) ∈ (C.matrixDef_10 (.inl (C.pair l).1)).valPrimeDef l := by
  obtain ⟨e', G, hr⟩ := C.artin_galois_exists_lem_234 he hl
  have hg := C.artin_galois_prop_lem_800 he hl
  refine hg.ideal_prime_norm_iff_lem (IsIntegral.pow (artin_galois_prop_lem_2496 (Frame.artin_galois_eq_lem_2256 hg.artin_galois_mem_lem_1272)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, MatrixLinearNs112.val_iff_lem_396]
  exact hr.val_fld_516.le

theorem artin_galois_eq_lem_9740 (hT : CoreArithmeticStruct80) (k : ℕ) : (C.mvpolyPolyDef_368 hT).core_arithmetic_mem_lem_4 (X.SchemesCurvesStruct118 k) k l = X.submodule_eq_lem_8 l hl k := by
  obtain ⟨e', G, hr⟩ := C.artin_galois_exists_lem_234 he hl
  have hc : (C.mvpolyPolyDef_368 hT).prime_spectrum_fld_2 l = {.inl (C.pair l).1} := by simp [mvpolyPolyDef_368, hl]
  have hd := (C.witt_subspace_ne_zero_lem_286 (.inl (C.pair l).1)).2
  have ha : matrixLinearDef_196 X.F (C.artinGaloisDef_1550 (C.pair l).1) X.x = (matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have core_arithmetic_eq_lem_15176 : (X.place l hl).reduction.artinGaloisDef_2
      (algebraMap X.K X.L (C.matrixDef_20 (C.pair l).1 ^ (s.σ.coreArithmeticDef_362 * k))) = 1 := by
    rw [map_pow, map_pow, hr.val_fld_516, one_pow]
  ext u
  have hμ : (C.matrixDef_10 (.inl (C.pair l).1)).triv k u =
      u / matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 (C.pair l).1) ^ k * C.matrixDef_20 (C.pair l).1 ^ (s.σ.coreArithmeticDef_362 * k) := by
    change u * (C.IsAbsLtPred36 (.inl (C.pair l).1) * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 (C.pair l).1) X.x) ^ k = _
    rw [ha, IsAbsLtPred36, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [MatrixLinearNs2866.artin_galois_iff_lem_588 hc (C.artin_galois_prop_lem_800 he hl) (C.witt_subspace_prop_lem_730 hT k)]
  change u ∈ X.SchemesCurvesStruct118 k ∧ algebraMap X.K X.L ((C.matrixDef_10 (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.ArtinGaloisNs3080 X.F X.x (X.place l hl).coord k u
  rw [MatrixLinearNs112.artin_galois_iff_lem_118 X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, MatrixLinearNs112.val_iff_lem_396, map_mul, map_mul, core_arithmetic_eq_lem_15176, mul_one,
    ← MatrixLinearNs112.val_iff_lem_396]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
