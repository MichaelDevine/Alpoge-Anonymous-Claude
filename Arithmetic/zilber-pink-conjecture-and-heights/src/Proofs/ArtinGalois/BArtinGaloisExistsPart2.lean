import Proofs.MatrixLinear.NTor
import Proofs.ArtinGalois.ArtinGaloisNs678FinrankExistsGalois

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Filter Topology
variable {S : WittSubspaceNs1120}
theorem artin_galois_exists_of_prime_lem_12 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (val_fld_3346 : F.PolynomialRingsNs1912) (IsMatrixLinearLePred76 : SubmoduleMatrixTendstoStruct) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (witt_subspace_eq_lem_2366 : IsSeparableLePred2)
    (h_step_hyp_30586 : Ext S → IsPrimeLePred96 S) (x : Ext S) (rk : IsPrimeMemPred6 S) {D U₀} (s : Top.ArtinGaloisNs1640 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y) {c c' ζ} (_ : c' ≤ submoduleAbsDef_18) (abs_exists_lem_148 : PureShimuraBounds.CoreArithmeticNs3352.IsArtinGaloisExistsPred84 S D r₀ c c' ζ) (tac_step_4 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_462 S D c)
    (id : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2230 D c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, abs_exists_lem_148⟩ := abs_exists_lem_148
  obtain ⟨c₁, _, tac_step_4⟩ := tac_step_4
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, tac_step_4⟩ := tac_step_4 y k η hi hh
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 polynomial_rings_eq_lem_3516 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_le_lem_986 core_arithmetic_le_lem_5742 r1 ((Real.log_le_self (by positivity)).trans (linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -, ce, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (R := R) (by omega) mk).1 m) (by omega)
    (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2 _ hz) (tac_step_4 p w (mt (·.mul_right _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2)) (polynomial_rings_exists_lem_690 ▸ mk)
  obtain ⟨θ, e1, e2, matrix_linear_eq_lem_9940, ⟨N, n1, j, polynomial_rings_not_lem_24⟩, N', convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := ce x.ar.1
  obtain ⟨linear_recurrence_eq_lem_96, -, d1, d2, ⟨_, -, d3⟩, -⟩ := abs_exists_lem_148.frob
  have abelianHeightsDef_16 : submoduleMatrixMatrixDef_2 δ *ᵥ z = z := submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (d2 a h))) abs_exists_lem_148.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z abs_exists_lem_148.tor.1.1 θ N N' (p ^ j) matrix_linear_eq_lem_9940.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (artin_galois_mem_lem_616 (Rat.castHom ℝ) e1) ((artin_galois_eq_lem_9362 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) abelianHeightsDef_16)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_hyp_59162 D).1 𝔱 δ (Submodule.ext fun b =>
      matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  have t := core_arithmetic_le_lem_4662 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W', -, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o matrixLinearDef_900 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast card_ne_zero_lem_44 (abs_le_lem_986 p2 (abs_le_lem_986 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast convexMeasureDef_106))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := t l o
  have u := abelianHeightsDef_260.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_hyp_7124, rfl⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 (mul_pos c0 linear_recurrence_eq_lem_96)
    rw [← matrix_sum_eq_lem_132, matrix_linear_eq_zero_lem_1314]
    refine linear_recurrence_exists_lem_62 ?_ _ (artin_galois_mem_lem_616 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l _)).2 a h_step_hyp_7124).1 q))
    rintro _ rfl
    refine ⟨polynomial_rings_eq_of_matrix_lem_166 δ ^ f, pow_mem (artin_galois_mem_lem_616 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← matrix_le_of_prime_lem v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map complexAnalyticDef_128 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => witt_subspace_eq_lem_2366 D U y _ (artin_galois_eq_lem_5126 D U y ex.1).1 (submodule_abs_iff_lem_2.2 (Submodule.span_mono (Set.image_mono (linear_recurrence_le_lem_22 val_fld_3346 ex.1 ex.2.1))
    (submodule_abs_iff_lem_2.1 (submodule_iff_lem_76.2 (abs_mem_lem_300 (core_arithmetic_prop_of_tendsto_lem_2 (polynomial_rings_eq_lem_24 R mk) (x.abs_exists_lem_148.2.2.2.2.1 D σ y γ _ mk (matrix_linear_eq_lem_13516 hi.1)) v.κ) (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).2 a matrixLinearDef_900).1)))))) (separable_prop_of_poly_lem_4 (sep.map (f := Rat.castHom ℂ)) ((poly_eq_lem_54 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (linear_recurrence_le_lem_18 IsMatrixLinearLePred76 log h_step_hyp_59162 v e (fun τ => h_step_hyp_30586 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) matrixLinearDef_900 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := linear_recurrence_exists_lem_62 (W := W.map v.κ) (𝒜 := mvpoly_poly_exists_of_ideal_prime_lem D (polynomial_rings_eq_of_matrix_lem_166 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (matrix_mem_lem_218 v.κ complexAnalyticDef_38 ω h).symm⟩]) π m
    have := (MatrixLinearNs2280.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 abelianHeightsDef_260.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 linear_recurrence_eq_lem_96) o
  rw [← pow_mul] at h
  rw [← linear_recurrence_eq_lem_260 i mvpoly_poly_eq_lem_1152 log (show σ ∈ K R (3 ^ 2) from top.1) e o', linear_recurrence_eq_lem_868 i h_step_hyp_59162 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388 e, ← linear_recurrence_eq_lem_868 v.κ h_step_hyp_59162 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 e]
  obtain ⟨a', q, q0, h_step_hyp_7124, e'⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 o'
  refine linear_recurrence_le_lem_56 D.mem (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ (Algebra.adjoin_le ?_ (prime_mem_lem_6 log h h_step_hyp_7124))) (artin_galois_eq_lem_9362 _ (matrixLinearDef_800 R l _).1.2)
    ((matrixLinearDef_800 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrix_linear_eq_zero_lem_1314]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.ArtinGaloisNs896.B
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
variable {S : WittSubspaceNs1120}
theorem artin_galois_exists_of_prime_lem_14 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (coreArithmeticDef_610 : IsArtinGaloisEqPred928) (polynomial_rings_eq_lem_3886 : IsPrimeNormEqZeroPred) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (ty : IsLinearRecurrenceLePred2) {D U₀}
    (gen : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2610 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ submoduleAbsDef_18) (r2 : 2 < r₀) (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y)
    {c c' mm} (_ : c' ≤ submoduleAbsDef_18) (abs_exists_lem_148 : PureShimuraBounds.CoreArithmeticNs3352.IsAbsEqZeroPred6 S D r₀ c c' mm) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_116 S D U₀ mm c r₀ := by
  obtain ⟨-, abs_exists_lem_148⟩ := abs_exists_lem_148
  obtain ⟨b, _, mvpolyPolySuppDef_90⟩ := gen
  obtain ⟨w⟩ := (polynomialRingsDef_452 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.IsSumPrimeExistsPred2.1).1
  obtain ⟨g1, ⟨N, n1, polynomial_rings_not_lem_24⟩, -⟩ := mvpolyPolySuppDef_90 y U t B g m
  have n0 := polynomial_rings_not_lem_24.1
  obtain ⟨r, k₁, _, abelianHeightsDef_526, primeDef_224, matrix_linear_le_lem_842, IsHasSumEqPred, h⟩ := abs_exists_lem_148 y k η _ t ((B + 1) * N) (matrix_linear_mem_of_mvpoly_poly_lem_134 y i.1 hy) i o g1 (combinatorics_graph_exists_lem_358 (by positivity) (B + 1) (by simp) fun a =>
    (polynomial_rings_not_lem_24.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [submoduleDef_248], h⟩) fun j => (g.core_arithmetic_eq_lem_13896.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have val_fld_3528 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have core_arithmetic_le_lem_5742 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    card_ne_zero_lem_44 (le_of_eq_of_le (by push_cast; ring) (abs_le_lem_986 (core_arithmetic_le_lem_5742 p q) (submoduleAbsDef_2 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (linear_recurrence_le_lem_46 (core_arithmetic_le_lem_5742 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (card_ne_zero_lem_44 (submoduleAbsDef_2 (a := B + 2) (by simp only [X]; linarith)) b))
        (submoduleAbsDef_2 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := core_arithmetic_le_lem_5742 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, log_le_lem_130 x0 abelianHeightsDef_526 (by omega) (primeDef_224.trans h0) (log_le_lem_174 x0 _), inferInstance,
    matrix_linear_le_lem_842.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_step_hyp_24102 k₁).2 q O σ p fun e => n ((IsHasSumEqPred q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn core_arithmetic_eq_lem_18448 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (matrixLinearDef_800 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ linear_recurrence_iff_lem_16.1 σ.2 a (l j)) (e ▸ hγ)
    ((prime_iff_lem_24 (by omega) hγ).1 cn) (polynomial_rings_eq_lem_3886 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (artin_galois_iff_lem_840 w.κ).1 (matrixDef_8 coreArithmeticDef_610 artin_galois_eq_lem_5126 g m ((core_arithmetic_eq_lem_18448.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.IsSumPrimeExistsPred2.1)
        ((artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 hA p)) ((artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 hA q)) (artin_galois_iff_lem_570 w.κ (submoduleDef_248 t) ▸ (artin_galois_iff_lem_840 _).2 p') (artin_galois_iff_lem_570 w.κ (submoduleDef_248 t) ▸ (artin_galois_iff_lem_840 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨artin_galois_lt_lem_104 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (core_arithmetic_le_lem_5742 p p.cast_nonneg)) (by omega))⟩
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 matrix_le_lem_102 norm_le_lem_690)
theorem artin_galois_exists_lem_138 {D : PolynomialRingsNs280} {c : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1724 D c) : ∀ {C : D.LinearRecurrenceNs6} {y V t p} {v : ArtinGaloisNs2550 p} {E x w 𝔱 δ₀}, N.IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ coreArithmeticDef_62 D V ⊔ D.cen V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ MatrixLinearNs862 D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
namespace PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Finset
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (core_arithmetic_eq_lem_218)
open PolynomialRingsNs606 (ArtinGaloisNs2372 matrixDef_514 matrix_linear_eq_lem_11738 coreArithmeticDef_62)
open CoreArithmeticNs2568 (CoreArithmeticInjNs2 MatrixLinearNs1452 PolynomialRingsNs2040 convexMeasureDef_662 submoduleZmodDef_2)
open CoreArithmeticNs2568.Ab (MatrixLinearNs1216)
open A (norm_iff_lem_82 norm_le_lem_68 norm_le_lem_690 matrix_le_lem_102 core_arithmetic_mem_lem_4 det_norm_iff_lem)
open ArtinGaloisNs678 (sum_eq_lem_1310 norm_le_lem_902 norm_le_lem_736 tensor_liouville_eq_lem_620)
theorem artin_galois_eq_lem_6192 {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem artin_galois_eventually_lem_102 {n : ℕ} {A : CoreArithmeticNs1920 n ℚ} {b : IsPolynomialRingsEqPred490 n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem artin_galois_exists_of_det_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (IsNormAbsLtPred : IsDetNormExistsPred) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (S : WittSubspaceNs1120) (polynomialRingsDef_692 : PolynomialRingsNs606.IsSubmodulePrimeCoprimeExistsPred) (ty : PolynomialRingsNs606.IsLinearRecurrenceLePred2) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18)
    (hk : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ submoduleAbsDef_18) (ta : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1724 D c) {mm : ℕ} (artin_galois_eq_lem_1714 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2144 D mm c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_162 S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ core_arithmetic_eq_lem_9548 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ArtinGaloisNs678.artin_galois_exists_lem_138 ta h.core_arithmetic_eq_lem_15082
  have nm := (ArtinGaloisNs678.N.witt_subspace_eq_of_fin_place_val_lem st G h.core_arithmetic_eq_lem_15082).2 _ ((ta.ker _).1.2 (matrix_linear_eq_zero_lem_986 _))
  obtain ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e', δ, mk, h_step_hyp_27198, ⟨mp, matrix_linear_le_lem_368⟩, mvpoly_poly_ideal_mem_lem_34⟩ := h
  rw [core_arithmetic_eq_lem_9548] at mk
  obtain ⟨d₂, d2, d3, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 𝔱 x _ z f d₁ h_step_hyp_27198.tor.1 ta mp
  obtain ⟨N₁, n1, deriv_norm_integral_le_lem_2⟩ := G.IsSumPrimeExistsPred2.2
  obtain ⟨tg, ce, -⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  have coreArithmeticDef_1960 : ∀ M, ConvexMeasureSitesNs p M → submoduleZmodDef_2 (w M) ∈ MatrixLinearNs1216 D := fun M q => ((card_abs_eq_lem_4 D 3).2 _ (((card_abs_eq_lem_4 D 3).1 _).1 (h_step_hyp_27198.core_arithmetic_ne_zero_lem_468 M q).1).1).2.2
  have h1 : ∀ M, ConvexMeasureSitesNs p M → ∀ a ∈ coreArithmeticDef_62 D U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ coreArithmeticDef_62 D U := fun M q => by
    rw [← ((mvpolyPolySuppDef_90 D).choose_spec y U t B G (ty D U y G.IsSumPrimeExistsPred2.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (mvpoly_poly_ideal_mem_lem_34.2.2.1 M q).2 a i, _, (mvpoly_poly_ideal_mem_lem_34.2.2.1 M q).2 b j, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (coreArithmeticDef_1960 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (MatrixLinearNs1452 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ MatrixLinearNs1216 D ∧ g.1 *ᵥ submoduleDef_248 t = submoduleDef_248 t :=
    ⟨⟨⟨{g | g ∈ MatrixLinearNs1216 D ∧ g.1 *ᵥ submoduleDef_248 t = submoduleDef_248 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set CoreArithmeticInjNs2, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, PolynomialRingsNs402 p w W ∧
    ¬ PolynomialRingsNs756 (2 * D.n) (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : PolynomialRingsNs2040 D.n l, (MatrixLinearNs1492 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * convexMeasureDef_662 l α ∈ MatrixLinearNs770 D.n l ∧
        ∀ l' : CoreArithmeticInjNs2, l' ≠ l → convexMeasureDef_662 l' α ∈ MatrixLinearNs770 D.n l' ∧ ‖(convexMeasureDef_662 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ MatrixLinearNs1216 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ CoreArithmeticNs3878 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • matrixMatrixDef_106 A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 z)} ∧ ¬ ‖(u⁻¹ * convexMeasureDef_662 l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, ConvexMeasureSitesNs p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((convexMeasureDef_662 l (submoduleZmodDef_2 (w N)))⁻¹.1 * core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N)) * (convexMeasureDef_662 l (submoduleZmodDef_2 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 matrixDef_390 => by
    obtain ⟨nd, W, abelianHeightsDef_260, matrix_linear_iff_lem_120⟩ := (hB l).1 m
    obtain ⟨W', h_step_hyp_36454, complexAnalyticDef_38, -, -, complexAnalyticDef_128⟩ := abs_exists_lem_148 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ core_arithmetic_ne_zero_lem_70 mk h_step_hyp_27198 l (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2
    obtain rfl := matrix_linear_eq_of_matrix_lem_356 abelianHeightsDef_260 h_step_hyp_36454 v.hp.1 core_arithmetic_ne_zero_lem_70 (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2
    have complexAnalyticDef_66 := ArtinGaloisNs678.matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).2 _ fun M q => ArtinGaloisNs678.matrix_linear_mem_lem_340 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, sj, core_arithmetic_eq_lem_5898⟩ := artin_galois_eq_lem_1714 l M nd.1.1.1.2 M0 matrixDef_390
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 witt_subspace_eq_lem_3180.2.1.isUnit
    have val_mem_lem_44 := IsCoreArithmeticLePred110.1 (show convexMeasureDef_662 l (s ^ mm) ∈ MatrixLinearNs770 D.n l by
      rw [map_pow]; exact pow_mem (core_arithmetic_mem_lem_640 witt_subspace_eq_lem_3180 (l.2.coprime_iff_not_dvd.1 (witt_subspace_eq_lem_2272.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := ArtinGaloisNs678.idealSumDef (l := l) tg.1.2.1 deriv_norm_integral_le_lem_2 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := IsNormAbsLtPred _ D.L l ⟨_, D.mem⟩ (by have := (matrix_linear_mem_of_mvpoly_poly_lem_134 l m).1; omega) (by
        rw [← ideal_matrix_prime_exists_lem (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (convexMeasureDef_662 l (s ^ mm)).1 (ArtinGaloisNs678.core_arithmetic_eq_lem_19620 ta nd.1.1.1.1) pj (ArtinGaloisNs678.artin_galois_exists_lem_312 nm) (ArtinGaloisNs678.matrix_mem_lem_130 (ArtinGaloisNs678.matrix_mem_lem_130 (ArtinGaloisNs678.coprime_exists_lem_14 complexAnalyticDef_38) r1) complexAnalyticDef_38)
      (det_norm_iff_lem.2 ⟨matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (MatrixLinearNs1216 D).pow_mem (x := s) s1 mm).1, val_mem_lem_44.1, _, (convexMeasureDef_662 l (s ^ mm)).mul_inv, val_mem_lem_44.2⟩)
      (ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ ArtinGaloisNs678.core_arithmetic_le_lem_6452 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ matrix_linear_eq_lem_11738 b = matrix_linear_eq_lem_11738 b by rw [← mulVec_mulVec, ← mulVec_mulVec, complexAnalyticDef_128 b a, mulVec_mulVec, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).2, one_mulVec],
          (ArtinGaloisNs678.matrix_linear_eq_lem_4550 _ b).trans (congrArg matrix_linear_eq_lem_11738 (artin_galois_eventually_lem_102 (s2 b a) mm))⟩) (ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ core_arithmetic_eq_lem_5898) fun a => matrix_linear_iff_lem_120 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict complexAnalyticDef_66) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 complexAnalyticDef_38.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨complexAnalyticDef_66 _ mvpoly_poly_eq_lem_1986.1, _, ArtinGaloisNs678.matrix_linear_exists_lem_362 (l := l) ta ▸ mvpoly_poly_eq_lem_1986.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38).1 _).trans (polynomial_rings_eq_lem_4406.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := matrix_linear_ne_zero_lem_38.isUnit_exp
    simp only [← hu, ← coe_units_inv, norm_iff_lem_82 zero_le_one, norm_iff_lem_82 (pow_nonneg l.1.cast_nonneg D.n)] at matrix_linear_mem_lem_616
    refine ⟨u, ⟨⟨matrix_linear_mem_lem_616.1, matrix_linear_mem_lem_616.2.1⟩, fun M M0 matrixDef_390 => ?_⟩, ⟨s, s1, q, A, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, sj, matrix_linear_mem_lem_616.2.2.2⟩, fun N lv val_iff_lem_160 => ?_⟩
    · have convexMeasureDef_642 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, polynomial_rings_le_lem_1128, -, polynomial_rings_le_lem_1056⟩ := polynomialRingsDef_692 D _ y l M Z tg M0 matrixDef_390 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 _ (inv_pos.2 convexMeasureDef_642)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : CoreArithmeticInjNs2, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, polynomial_rings_le_lem_1128 _ (ce ▸ G.core_arithmetic_eq_lem_13896.1.1)⟩, sum_ne_zero_of_abs_lem ?_, fun l' a => ⟨core_arithmetic_mem_lem_640 a2 (nd l' a j), euclid_norm_eq_lem_8 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le matrix_linear_mem_lem_616.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ convexMeasureDef_642).1 (by rw [mul_one]; exact (matrix_norm_iff_lem (inv_pos.2 convexMeasureDef_642)).2 polynomial_rings_le_lem_1056))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = convexMeasureDef_662 l (submoduleZmodDef_2 (w N)) := ⟨_, rfl⟩
      have matrix_linear_le_lem_2040 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨sum_eq_lem_1310 _, sum_eq_lem_1310 _, (norm_iff_lem_82 (norm_nonneg _)).1 (abelianHeightsDef_260 N lv)⟩
      rw [← o, show ω⁻¹.1 * core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_le_lem_690 matrix_linear_mem_lem_616.2.2.1 (prime_norm_le_lem_22 ⟨matrix_linear_mem_lem_616.1, matrix_linear_mem_lem_616.2.1⟩ (((matrixLinearDef_216 matrix_linear_le_lem_2040.2.1 _).trans (matrix_le_lem_102 ((norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38).1 _).trans ((norm_sum_eq_lem_28 (norm_le_lem_736 r1).1 _).trans
        ((norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38).2 _).trans matrix_linear_le_lem_2040.2.2))) (norm_le_lem_690 ((matrixLinearDef_216 (norm_le_lem_736 r1).1 _).trans matrix_linear_le_lem_2040.2.2) ((norm_sum_eq_lem_28 matrix_linear_le_lem_2040.1 _).trans
          ((norm_iff_lem_82 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_lem_902 val_iff_lem_160).trans_eq (mul_one _).symm)))
  have card_le_of_mvpoly_poly_lem_20 : ∀ T : Finset CoreArithmeticInjNs2, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (matrix_linear_mem_of_mvpoly_poly_lem_134 l (hT m)).1; omega)).mul_left (core_arithmetic_eq_of_prime_lem_4 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : ConvexMeasureSitesNs p N := hN ▸ ArtinGaloisNs678.norm_abs_le_lem_8 v.hp.1 core_arithmetic_ne_zero_lem_70 (v.hp.1.coprime_iff_not_dvd.1 (core_arithmetic_eq_of_prime_lem_4 (l := ⟨p, v.hp.1⟩) (fun a => (matrix_linear_mem_of_mvpoly_poly_lem_134 _ (hT a)).2 rfl) _).symm)
    have h_step_hyp_16296 : ConvexMeasureSitesNs p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have cont_eq_lem_108 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : CoreArithmeticInjNs2 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := core_arithmetic_exists_of_log_surj_lem 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (MatrixLinearNs1452 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ MatrixLinearNs1216 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ CoreArithmeticNs3878 d s.1 :=
      ⟨⟨⟨{s | s ∈ MatrixLinearNs1216 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ CoreArithmeticNs3878 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', matrix_linear_eq_lem_7024 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [matrixMatrixDef_106], by simp [matrixMatrixDef_106]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (MatrixLinearNs1452 D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, rfl⟩
        exact ⟨a * b, mul_mem a1 mvpoly_poly_eq_lem_1986, mul_mem a2 polynomial_rings_eq_lem_4406, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute polynomial_rings_eq_lem_4406
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have mvpolyPolySumDef_62 := ideal_mem_of_mvpoly_poly_lem 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, sj, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_eq_lem_20322 l m
      have val_iff_lem_160 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : CoreArithmeticInjNs2 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have matrix_linear_prop_of_prime_lem_26 : ∀ a ∈ T, q.Coprime a := fun a b => witt_subspace_eq_lem_2272.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (val_iff_lem_160 a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (witt_subspace_eq_lem_2272.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (matrix_linear_prop_of_prime_lem_26 a b).pow_right _), witt_subspace_eq_lem_3180⟩, sj, rfl⟩, core_arithmetic_eq_lem_5898, fun a b c => by
          rw [map_pow, ← artin_galois_eq_lem_6192]; exact pow_mem (core_arithmetic_mem_of_norm_lem_2 (u1 a b).1 (val_iff_lem_160 a b c) (euclid_norm_eq_lem_8 witt_subspace_le_lem_560 (a.2.coprime_iff_not_dvd.1 (matrix_linear_prop_of_prime_lem_26 a b).symm))) mm⟩
    clear core_arithmetic_eq_lem_20322 hB abs_exists_lem_148 artin_galois_eq_lem_1714 ta mvpolyPolySuppDef_90 st IsNormAbsLtPred
    obtain ⟨ω, o⟩ : ∃ ω, ω = submoduleZmodDef_2 (w (N ^ 2)) := ⟨_, rfl⟩
    have matrix_linear_le_lem_2040 : ∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l ω ∈ MatrixLinearNs770 D.n l := fun l => o ▸ IsCoreArithmeticLePred110.2 ⟨sum_eq_lem_1310 _, sum_eq_lem_1310 _⟩
    have coreArithmeticDef_2204 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨coreArithmeticDef_1960 _ h_step_hyp_16296, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg submoduleDef_248 (mvpoly_poly_ideal_mem_lem_34.2.2.1 _ h_step_hyp_16296).1)⟩)) g1)
    have artin_galois_eq_lem_10278 : ∀ l : CoreArithmeticInjNs2, ‖(N : ℚ_[l])‖ * ‖(convexMeasureDef_662 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(convexMeasureDef_662 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_lem_902 (cont_eq_lem_108 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (coreArithmeticDef_26 (inv_mem (matrix_linear_le_lem_2040 l)) (norm_le_lem_256 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_lem_256 (matrix_linear_le_lem_2040 l) (coreArithmeticDef_26 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (IsCoreArithmeticLePred110.1 (mul_mem (matrix_linear_le_lem_2040 l) ((g2 l).2 m))).imp (mul_le_one₀ (CoreArithmeticNs2568.CombinatoricsGraphNs184.witt_subspace_le_of_fin_place_lem_78 N) (norm_nonneg _)) (mul_le_one₀ (CoreArithmeticNs2568.CombinatoricsGraphNs184.witt_subspace_le_of_fin_place_lem_78 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := matrix_exists_of_norm_lem fun l => (norm_eq_lem_214 N (ω * g).1).trans_le (artin_galois_eq_lem_10278 l).1
    obtain ⟨A₂, e2⟩ := matrix_exists_of_norm_lem fun l => (norm_eq_lem_214 N (ω * g)⁻¹.1).trans_le (artin_galois_eq_lem_10278 l).2
    obtain ⟨A₃, matrix_linear_eq_lem_9940⟩ := matrix_exists_of_norm_lem (X := (ω * g)⁻¹.1 * matrixMatrixDef_106 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [norm_le_lem_516, map_mul]
      by_cases m : l ∈ T
      · have := (norm_sum_eq_lem_28 (IsCoreArithmeticLePred110.1 ((g2 l).1 m)).1 _).trans ((matrixLinearDef_216 (IsCoreArithmeticLePred110.1 ((g2 l).1 m)).2 _).trans (wittMvpolyPolyDef_84 l m _ h_step_hyp_16296 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (cont_eq_lem_108 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := IsCoreArithmeticLePred110.1 (mul_mem (matrix_linear_le_lem_2040 l) ((g2 l).2 m))
        exact (norm_sum_eq_lem_28 this.1 _).trans ((matrixLinearDef_216 this.2 _).trans (sum_eq_lem_1310 _))
    have := matrix_linear_le_lem_368 N _ lv coreArithmeticDef_2204.1 coreArithmeticDef_2204.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [matrix_linear_eq_lem_9940, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (CoreArithmeticNs1920 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * core_arithmetic_eq_lem_218 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := mvpolyPolySumDef_62 J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, sum_eq_lem_1098⟩ := (hT' s).1 s1
    obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, d, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := (hS s₀).1 s1
    have matrix_linear_eq_lem_662 : s₀.1 ^ mm * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (submoduleZmodDef_2 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [sum_eq_lem_1098, ← o, mul_assoc, inv_mul_cancel_left])
    have matrix_linear_eq_lem_8308 : ∀ l, (u l)⁻¹.1 * core_arithmetic_eq_lem_218 (s * g).1 = ((u l)⁻¹ * convexMeasureDef_662 l s * u l * ((u l)⁻¹ * convexMeasureDef_662 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * convexMeasureDef_662 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_lem_256 ((g2 l).1 (mem_powerset.1 m a)) (matrix_linear_eq_lem_8308 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [matrix_linear_eq_lem_662]; simp [matrixMatrixDef_106]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (norm_le_lem_1184 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (norm_sum_eq_lem_28 (sum_eq_lem_1310 A) _).trans (IsCoreArithmeticLePred110.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← matrix_linear_eq_lem_8308, mul_assoc, show core_arithmetic_eq_lem_218 _ * core_arithmetic_eq_lem_218 _ = _ from (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _).symm, ← matrix_linear_eq_lem_662, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, ArtinGaloisNs678.fin_place_ideal_val_le_lem_4 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (cont_eq_lem_108 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (card_le_of_mvpoly_poly_lem_20 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.artin_galois_exists_lem_598.1 d2) deriv_norm_integral_le_lem_2.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (card_le_of_mvpoly_poly_lem_20 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.artin_galois_exists_lem_598.2.1.trans core_arithmetic_le_lem_1694) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end PureShimura.ArtinGaloisNs896.CoreArithmeticNs1426
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
theorem artin_galois_exists_lem_358 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (ch : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.primeDef_12 c) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (polynomial_rings_eventually_lem_80 : IsDiscrPrimeExistsPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (diff_matrix_det_eq_lem : IsArtinGaloisExistsPred580) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (matrix_linear_eq_lem_9946 : IsDiffLePred)
    (sl : IsMvpolyPolyExistsPred266) (witt_subspace_eq_lem_654 : IsFinrankNormExistsPred) (S : WittSubspaceNs1120) (ty : IsLinearRecurrenceLePred2) {f₀ : ℕ} (_ : f₀ ≤ submoduleAbsDef_18) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18) {mm : ℕ} (abelian_heights_le_lem_94 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_162 S D mm c)
    (tr : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1724 D c) : ∃ c ≤ PureShimuraBounds.A 20 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_114 S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, abelian_heights_le_lem_94⟩ := abelian_heights_le_lem_94
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := matrix_exists_lem_36 D.n
  obtain ⟨h_step_hyp_20200, h₅, core_arithmetic_eq_lem_10620⟩ := CoreArithmeticNs2568.PolynomialRingsNs402.combinatorics_graph_eq_lem_5680 ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ PureShimuraBounds.A 1 submoduleAbsDef_18 := h₄.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  replace h₅ : h_step_hyp_20200 ≤ PureShimuraBounds.A 6 submoduleAbsDef_18 := h₅.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_step_hyp_20200 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h matrixLinearDef_580 => ?_⟩
  have artin_galois_iff_lem_86 := (ty D U y G.IsSumPrimeExistsPred2.1).1
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  obtain ⟨matrix_linear_le_lem_2338, -, cm, -⟩ := witt_subspace_eq_lem_2272 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := artin_galois_exists_lem_138 tr h.core_arithmetic_eq_lem_15082
  obtain ⟨-, matrix_deriv_coeff_eq_lem, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.IsSumPrimeExistsPred2.1.1 F T le
  obtain ⟨fd, fr, IsMvpolyPolyCoeffNeZeroPred, st'⟩ := polynomialRingsDef_528 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := sum_exists_of_lin_indep_lem F₁
  have polynomial_rings_eq_lem_3844 := core_arithmetic_eq_lem_10620 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.matrix_linear_eq_of_mvpoly_poly_lem_274.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.2 _ (IsMvpolyPolyCoeffNeZeroPred σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, cont_sum_eq_lem_2, IsCoreArithmeticLtPred24, abelian_heights_le_lem_94⟩ := abelian_heights_le_lem_94 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.core_arithmetic_eq_lem_15082
  obtain ⟨h_step_hyp_2390, nb, deriv_norm_integral_le_lem_2⟩ := G.IsSumPrimeExistsPred2.2
  obtain ⟨⟨Ω, core_arithmetic_eq_lem_3926, matrix_linear_le_lem_2040, polynomial_rings_iff_lem_290⟩, -⟩ := wf D.L e _ (det_ne_zero_lem_14 D.mem) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_step_hyp_2390 := ⟨_, rfl⟩
  have core_arithmetic_ne_zero_lem_70 := h.1
  have abelianHeightsDef_526 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.artin_galois_exists_lem_598.1; have := deriv_norm_integral_le_lem_2.1; rw [hr]; positivity
  have linear_recurrence_eq_lem_476 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => matrixLinearDef_580 _ (matrix_linear_le_lem_2040 ω.2)
  choose l u _ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 using fun ω : Ω => ch (IsPolynomialRingsEqPred380 F₁ ⊓ IsPolynomialRingsEqPred380 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (ArtinGaloisNs896.B.linear_recurrence_le_lem_58 le_sup_left) (ArtinGaloisNs896.B.linear_recurrence_le_lem_58 le_sup_right)⟩ (fun ρ m => ⟨linear_recurrence_iff_lem_16.2 fun a i => (congrArg (τ ω)
      (linear_recurrence_iff_lem_16.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (IsPolynomialRingsEqPred380 K).mul_mem ((IsPolynomialRingsEqPred380 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_step_hyp_24102 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_step_hyp_24102 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have val_iff_lem_160 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' val_fld_846 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := artin_galois_exists_lem_138 tr h'
    obtain ⟨-, ca', -, complexAnalyticDef_42, -⟩ := sl D U y e val_fld_846 _ z' f' d' G.IsSumPrimeExistsPred2.1.1 F T' le'
    have lv := norm_abs_le_lem_8 v.hp.1 core_arithmetic_ne_zero_lem_70 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have matrixLinearDef_832 := norm_abs_le_lem_8 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin diff_matrix_det_eq_lem (a := polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) (a' := (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem polynomial_rings_iff_lem_290 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := sum_exists_of_lin_indep_lem (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩, -⟩ := polynomial_rings_eventually_lem_80 _ (u ω) (F₁ ⊔ K)
    have h_step_hyp_46078 : ∀ {A : AlgClosureLoc10}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ IsPolynomialRingsEqPred380 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (complex_analytic_eq_lem_432 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (linear_recurrence_iff_lem_16.1 j a m))
    exact ArtinGaloisNs678.N.matrix_linear_eq_lem_192 mvpoly_poly_eq_lem_1152 abs_exists_lem_148 mvpolyPolySuppDef_90 st matrix_linear_eq_lem_9946 witt_subspace_eq_lem_654 R G artin_galois_iff_lem_86 F s s' h h' T T' matrix_deriv_coeff_eq_lem ca' complexAnalyticDef_42 deriv_norm_integral_le_lem_2 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (val_iff_lem_160 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (val_iff_lem_160 ω) cn
      (fun W => abelian_heights_le_lem_94 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (sqrtNormIntegralDef ω)) lv matrixLinearDef_832 supp_coeff_eq_lem_16
      (linear_recurrence_iff_lem_16.2 fun a m => (h_step_hyp_46078 le_sup_right (core_arithmetic_le_lem_1308 ω).2 a m).trans (linear_recurrence_iff_lem_16.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_step_hyp_46078 le_sup_left (core_arithmetic_le_lem_1308 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have convexMeasureDef_642 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_eq_hyp_8362 := Real.log_nonneg q0
    have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ B := B.cast_nonneg
    have core_arithmetic_le_lem_1694 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (polynomial_rings_eq_lem_3844.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.artin_galois_exists_lem_598.2.1.trans ‹_›)) (cont_sum_eq_lem_2.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_val_hyp_172 := Real.log_le_log (Nat.cast_pos.2 abelianHeightsDef_526) (Nat.cast_le.2 y2)
    have IsWittSubspaceLtPred50 := Real.log_le_log (by positivity) (Nat.cast_le.2 (IsCoreArithmeticLtPred24.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_val_hyp_172 IsWittSubspaceLtPred50
    have h_eventually_hyp_96 : ((IsPolynomialRingsEqPred380 F₁ ⊓ IsPolynomialRingsEqPred380 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_step_hyp_24102 F₁).1.trans_le fr) ((h_step_hyp_24102 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at core_arithmetic_le_lem_2090
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have core_arithmetic_le_lem_5742 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using core_arithmetic_eq_lem_3926)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((core_arithmetic_le_lem_2090 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (ArtinGaloisNs896.B.linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _) (by linarith))) _)) _
    push_cast at IsWittSubspaceLtPred50 h_val_hyp_172 core_arithmetic_le_lem_1694 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
open CoreArithmeticNs2568 (PolynomialRingsNs1866 PolynomialRingsNs8 CoreArithmeticNs3798)
open CoreArithmeticNs2568 (PolynomialRingsNs1866 PolynomialRingsNs8 CoreArithmeticNs3798)
open CoreArithmeticNs2568.ArtinGaloisNs2456 (inj combinatorics_graph_eq_lem_5482 mvpoly_poly_card_ne_zero_lem_12)
open PolynomialRingsNs606.R (matrix_linear_mem_lem_1614 matrix_linear_exists_of_matrix_lem_32)
theorem artin_galois_prop_lem_2744 {S : WittSubspaceNs1120} (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_8278 : ContClosedLogStruct) (val : IsFinrankLogAbsExistsPred) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (log : IsPolynomialRingsEqPred1598) (wf : MatrixLinearNs126) (ta : combinatoricsGraphDef_604) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (artin_galois_eq_lem_5126 : IsAbsMemPred40)
    (gen : PolynomialRingsNs1888) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (abs_ne_zero_lem_140 : CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S) (ty : IsLinearRecurrenceLePred2) (D' D : PolynomialRingsNs280) (mm : ℕ) : PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1948 S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex absDef_436 ev ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, f, δ₁, mk, abs_exists_lem_148, -, -, artin_galois_le_lem_2234, convexMeasureDef_372, -⟩ matrixLinearDef_580 core_arithmetic_eq_lem_18448 m0 H M MvpolyPolyCardStruct14
  rw [ev] at mk
  rw [pow_one]
  have h_mem_hyp_1832 := gp.IsSumPrimeExistsPred2.1.1
  obtain ⟨matrix_linear_le_lem_2338, ae, ce, -, polynomial_rings_exists_lem_684, ge⟩ := (artin_galois_eq_lem_5126 D U y h_mem_hyp_1832).2.2 e absDef_436.fac.1
  obtain ⟨_, mvpolyPolySuppDef_90⟩ := gen D
  obtain ⟨g1, -, g2, coreArithmeticDef_2204⟩ := mvpolyPolySuppDef_90 y U t B gp (ty D U y gp.IsSumPrimeExistsPred2.1).1
  have matrix_linear_le_lem_368 : D.cen 𝔱 = 𝔱 := Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm
  obtain ⟨N, coreArithmeticDef_1968, deriv_norm_integral_le_lem_2⟩ := abs_exists_lem_148.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N abs_exists_lem_148.tor.1 matrix_linear_le_lem_368 abs_exists_lem_148.reg.1 deriv_norm_integral_le_lem_2 abs_exists_lem_148.tor.2.2
  obtain ⟨⟨ArtinGaloisNs2632⟩, matrix_linear_le_lem_378, -⟩ := prod_mem_of_submodule_lem_12 D U y e 𝔱 _ _ _ _ h_mem_hyp_1832 absDef_436.fac.1 T (artin_galois_le_lem_2234.trans (sup_le_sup_left inf_le_left _))
  clear mvpolyPolySuppDef_90 tt T
  have mvpolyPolyIdealDef_138 := mvpoly_poly_card_ne_zero_lem_12 absDef_436 h_mem_hyp_1832.1.2.1 (matrix_linear_mem_lem_1614 val_fld_3346 h_mem_hyp_1832) (matrix_linear_mem_lem_1614 val_fld_3346 ex.1)
  have hw : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (matrixMatrixDef_106 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have mvpolyPolyDef_574 : ∀ M, ConvexMeasureSitesNs p M → Commute (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1)) e := fun M u => ge _ (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, core_arithmetic_eq_lem_20322, rfl⟩
      exact Submodule.subset_span ⟨_, (convexMeasureDef_372 M u).2 a u1, _, (convexMeasureDef_372 M u).2 b core_arithmetic_eq_lem_20322, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (hw _ (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : CoreArithmeticNs226 l), l ≠ p → ∃ W : CoreArithmeticNs1920 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, ConvexMeasureSitesNs p M → MatrixLinearNs2280 u.toVal (u.ν M) (W - polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}, π * π = π →
        ∃ π' : CoreArithmeticNs1920 D'.n ℂ, MatrixLinearNs2280 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := core_arithmetic_le_lem_4662 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ core_arithmetic_ne_zero_lem_70 mk abs_exists_lem_148 l lp
    have matrixLinearDef_900 := log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := matrix_exists_lem_152 matrixLinearDef_900.1 (log _ _ l _ ⟨_, D'.mem⟩ (matrixLinearDef_800 R' l σ)).1 m0
    obtain ⟨id, polynomial_rings_eq_lem_3886⟩ := core_arithmetic_eq_lem_18448.2 l u A' lp a2
    replace polynomial_rings_eq_lem_3886 := polynomial_rings_eq_lem_3886 U' ex
    have cm := artin_galois_prop_lem_906 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 core_arithmetic_ne_zero_lem_70.ne).mul_left ((cp l lp).pow_left j)⟩) mvpolyPolyDef_574
    have hm := artin_galois_eq_lem_9362 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, matrix_linear_prop_lem_2132 D.L (D.submoduleDef_14 y) ≤ matrix_linear_prop_lem_2132 D.L V → u.κ ∘ A ∈ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem V) := fun h => submodule_abs_iff_lem_2.2 (Submodule.span_mono (Set.image_mono h)
      (submodule_abs_iff_lem_2.1 (submodule_iff_lem_76.2 (matrix_sum_eq_lem_132 u.κ A ▸ abs_mem_lem_300 (core_arithmetic_prop_of_tendsto_lem_2 (polynomial_rings_eq_lem_24 R mk) (abs_ne_zero_lem_140 D _ y γ _ mk (matrix_linear_eq_lem_13516 h_mem_hyp_1832.1.1)) u.κ) (artin_galois_mem_lem_616 u.κ (matrixLinearDef_900.2 A a1).1)))))
    have mvpoly_poly_eq_lem_1986 : ∀ a ∈ core_arithmetic_le_lem U, ad D'.L ℂ (u.κ ∘ A') *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (submodule_le_lem_38 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin).eqLocus ((polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (injDef_100 β) (matrix_linear_eq_lem_11738 a) fun j => (congrArg (_ *ᵥ ·) (CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24, matrix_sum_eq_lem_132, artin_galois_iff_lem_570, show (injDef_100 β).map u.κ = polynomial_rings_eq_of_matrix_lem_166 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have polynomial_rings_eq_lem_4406 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := polynomial_rings_exists_lem_684.ge ⟨z, rfl⟩
      have polynomial_rings_not_lem_24 := ce _ (n0 (linear_recurrence_le_lem_22 val_fld_3346 h_mem_hyp_1832 gp.IsSumPrimeExistsPred2.1.2.1))
      rw [← combinatorics_graph_eq_lem_5482 absDef_436.psi.1 q, absDef_436.psi.2 a h, mulVec_mulVec, ((artin_galois_eq_lem_5126 D' U' y' ex.1).2.2 e' absDef_436.fac.2).2.2.1 _ polynomial_rings_eq_lem_3886.1, ← mulVec_mulVec, mvpoly_poly_eq_lem_1986 a h,
        ← absDef_436.psi.2 _ (submodule_iff_lem_76.1 (n0 (artin_galois_le_lem_2714 val_fld_3346 h_mem_hyp_1832 gp.IsSumPrimeExistsPred2.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact combinatorics_graph_eq_lem_5482 absDef_436.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← polynomial_rings_not_lem_24, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (core_arithmetic_eq_lem_8278 _ _ D.L D'.L _ ArtinGaloisNs2632 e e' (ψ * W.map u.κ) (polynomial_rings_eq_of_matrix_lem_166 δ) _ (det_ne_zero_lem_14 D.mem)
      ⟨matrix_linear_le_lem_2338, mvpolyPolyIdealDef_138.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (submodule_iff_lem_76.2 (matrix_linear_mem_lem_540 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, artin_galois_le_lem_2234 u, b, le_sup_left (a := coreArithmeticDef_62 D U) v, rfl⟩)) s hs)), (submodule_le_lem_38 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (submodule_matrix_mem_lem_24 δ a).trans (congrArg _ ((abs_exists_lem_148.tor.2.2 a).1 h))) hs, polynomial_rings_eq_lem_3886.2.2 _ (absDef_436.fac.2.2.2.prop.2.1 (mvpolyPolyIdealDef_138.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (artin_galois_eq_lem_9362 (Rat.castHom ℂ) abs_exists_lem_148.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← matrix_le_of_prime_lem u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, absDef_436.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), mvpolyPolyIdealDef_138.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, mvpolyPolyIdealDef_138.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine polynomial_rings_eq_lem_4406 _ ((mulVec_mulVec _ _ _).trans (artin_galois_iff_lem_156 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← artin_galois_iff_lem_570 u.κ, ← CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24]
    exact (artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 a1 (fx a h))
  obtain ⟨N₁, n1, matrix_linear_mem_lem_1776⟩ := finrank_submodule_matrix_exists_lem abs_exists_lem_148.sep.1
  obtain ⟨N₂, polynomial_rings_not_lem_24, _, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_of_matrix_lem_32 val_fld_3346 h_mem_hyp_1832 ex.1 absDef_436 1
  rw [one_pow, mul_one] at matrix_linear_ne_zero_lem_38
  obtain ⟨X, N₃, hX, convexMeasureDef_106, matrix_linear_mem_lem_616⟩ := matrix_eq_lem_292 (inj mvpolyPolyIdealDef_138) (fun i j => polynomial_rings_dvd_lem_62 polynomial_rings_not_lem_24 (matrix_linear_ne_zero_lem_38 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, core_arithmetic_le_lem_5014⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have matrixDef_390 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_log_card_le_hyp_20 : ConvexMeasureSitesNs p (M * M₁) := ⟨mul_pos MvpolyPolyCardStruct14.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), MvpolyPolyCardStruct14.2.1.mul_right _, MvpolyPolyCardStruct14.2.2.mul_left matrixDef_390⟩
  obtain ⟨hg, cg, st, convexMeasureDef_372, lc⟩ := And.intro (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ h_log_card_le_hyp_20).1 (And.intro (mvpolyPolyDef_574 _ h_log_card_le_hyp_20) (And.intro (abs_exists_lem_148.step _ h_log_card_le_hyp_20) (And.intro (convexMeasureDef_372 _ h_log_card_le_hyp_20).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_log_card_le_hyp_20))))))
  clear loc mvpolyPolyDef_574
  generalize w (M * M₁) = g at *
  have e1 : matrixMatrixDef_106 g.1 * matrixMatrixDef_106 g⁻¹.1 = 1 := (matrix_linear_eq_lem_8980 g).1
  have mm : ∀ A B : CoreArithmeticNs1920 D.n ℚ, polynomial_rings_eq_of_matrix_lem_166 (A * B) = polynomial_rings_eq_of_matrix_lem_166 A * polynomial_rings_eq_of_matrix_lem_166 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have matrix_linear_eq_lem_9940 : polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have complexAnalyticDef_138 := IsUnit.of_mul_eq_one _ matrix_linear_eq_lem_9940
  obtain ⟨mp, t1, t2, matrix_linear_le_lem_2088⟩ := finrank_iff_lem_6 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨abs_exists_lem_148.tor.1, matrix_linear_le_lem_368, abs_exists_lem_148.tor.2.2⟩ deriv_norm_integral_le_lem_2 rfl rfl
  have schemesCurvesDef_666 : 𝔱.map (matrixMatrixDef_106 g.1).mulVecLin ≤ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t := Submodule.map_le_iff_le_comap.2 fun a h => convexMeasureDef_372 a (artin_galois_le_lem_2234 h)
  rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨sum_mem_lem_286 (sum_mem_lem_286 (hw _ hg) abs_exists_lem_148.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ matrix_linear_le_lem_2088 ▸ abs_exists_lem_148.sep⟩,
    coreArithmeticDef_2204 _ ⟨t1.1.1, g1.1.2.1, matrix_linear_iff_lem_238.2 schemesCurvesDef_666 t1.1.2.2⟩, schemesCurvesDef_666⟩, ⟨d, by omega, core_arithmetic_eq_lem_18448.1, j, fun π hπ e2 a norm_abs_le_lem_50 i => ?_⟩,
    complex_analytic_eq_zero_of_mvpoly_poly_lem_12 wf matrix_linear_le_lem_2338 matrix_linear_le_lem_378 matrixLinearDef_580 (hw _ hg).1 complexAnalyticDef_138 cg, submodule_le_of_witt_mvpoly_lem st.2 (by omega) (dvd_mul_right _ _), submodule_le_of_witt_mvpoly_lem st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := linear_recurrence_exists_lem_62 (W := polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1)) (𝒜 := Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 matrix_linear_eq_lem_9940, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := complexAnalyticDef_138.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have mvpolyPolyDef_1280 := artin_galois_prop_of_matrix_lem_36 (artin_galois_mem_lem_908 g⁻¹.1) (artin_galois_prop_of_matrix_lem_36 (N := 1) matrix_linear_mem_lem_616 (by rwa [Nat.cast_one, one_smul]))
  have core_arithmetic_eq_of_matrix_lem_184 := hn ▸ artin_galois_prop_of_matrix_lem_36 matrix_linear_ne_zero_lem_38 (artin_galois_prop_of_matrix_lem_36 (artin_galois_mem_lem_908 g.1) (artin_galois_prop_of_matrix_lem_36 (matrix_linear_mem_lem_1776 π₀ h0 e0) mvpolyPolyDef_1280)) i
  have linear_recurrence_eq_lem_476 : polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) *ᵥ polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, matrix_linear_eq_lem_9940, one_mulVec, mulVec_mulVec, hX]
  generalize polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) = G at mvpolyPolyDef_1280 core_arithmetic_eq_of_matrix_lem_184 linear_recurrence_eq_lem_476 sc complexAnalyticDef_138 cg lc
  have linear_recurrence_eq_lem_486 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (polynomialRingsDef_452 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u core_arithmetic_ne_zero_lem_70.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, absDef_436.psi.1])
    have r : e * π * e = e * π := complexAnalyticDef_138.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact combinatorics_graph_eq_lem_5482 absDef_436.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, linear_recurrence_eq_lem_476, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', mvpoly_poly_mem_lem_158⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (polynomial_rings_dvd_lem_62 n0 core_arithmetic_eq_of_matrix_lem_184)) fun l _ u lp => by
    obtain ⟨W, -, -, norm_sum_eq_lem_28, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, core_arithmetic_le_lem_5014, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (fin_place_ideal_val_le_lem_4 u.toVal _) (u.ν.nonneg _)
    refine norm_le_lem_740 q ((one_le_inv₀ s0).2 (fin_place_ideal_val_le_lem_4 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => artin_galois_eq_lem_1892 polynomialRingsDef_452 _ (matrix_linear_ne_zero_lem_38 i) ⟨_, hn⟩ n0)
      (fun i => artin_galois_eq_lem_1892 polynomialRingsDef_452 _ (matrix_linear_mem_lem_1776 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) norm_sum_eq_lem_28 a1 (artin_galois_eq_lem_1892 polynomialRingsDef_452 _ mvpolyPolyDef_1280 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (polynomialRingsDef_452 3).2.1 _ _ (by rw [linear_recurrence_eq_lem_476, mulVec_mulVec, absDef_436.psi.1]; exact norm_abs_le_lem_50 i)) i
    field_simp
    exact s1
  rw [linear_recurrence_eq_lem_486]
  simp only [Pi.smul_apply, smul_eq_mul] at core_arithmetic_eq_of_matrix_lem_184 mvpoly_poly_mem_lem_158 ⊢
  refine artin_galois_eq_of_coprime_lem_6 (matrixDef_390.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul core_arithmetic_eq_of_matrix_lem_184 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) core_arithmetic_le_lem_5014
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul mvpoly_poly_mem_lem_158 using 1
    push_cast
    ring
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
