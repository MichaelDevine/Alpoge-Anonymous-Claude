import Proofs.MatrixLinear.MatrixLinearNs1124MatrixDetMem
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixLinearExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_5322 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_74 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_5820 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_2522 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix NumberField PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (matrix_linear_mem_lem_1022)
open E.MatrixLinearNs1048 (submodule_matrix_mem_lem_6 mvpoly_poly_eq_lem_914)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 CoreArithmeticNs4008)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
variable {D' D E : PolynomialRingsNs280} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* CoreArithmeticNs1920 D'.n ℚ} {ρ : K →+* CoreArithmeticNs1920 D.n ℚ}
  {ω : K →+* CoreArithmeticNs1920 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : CoreArithmeticNs1920 D'.n ℚ} {g : CoreArithmeticNs1920 E.n ℚ}
theorem matrix_linear_eq_lem_3378 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => ∀ (D' E : PolynomialRingsNs280) ι X W y, ConvexMeasureSitesNs2 n W D' → ConvexMeasureSitesNs2 n W E → IsMatrixPrimeNormExistsPred4 D' E ι 1 X → PureShimura.W.IsMultiplicativeSpectrumPoint D' W y →
    PureShimura.W.IsMultiplicativeSpectrumPoint E (W ^ c) (coreArithmeticDef_224 ι y) := by
  obtain ⟨c, p⟩ := matrix_linear_exists_lem_1390 w z n
  obtain ⟨d, q⟩ := matrix_linear_eq_zero_lem_1444 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := p D' W y (matrixMatrixDef_106 1) o' s (core_arithmetic_mem_lem_410 (M := 3) (one_mem _)).1 (matrix_linear_eq_lem_4126 (mvpoly_poly_mem_lem_126 _) (one_le_two.trans o.2.2.2))
    (by simp [coreArithmeticDef_224, matrixMatrixDef_106])
  obtain ⟨A, rfl⟩ := core_arithmetic_eq_of_coprime_norm_lem b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 A)).mulVecLin).ge (mem_map_of_mem witt_subspace_eq_lem_2272))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (submodule_abs_exists_lem_46 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← matrix_linear_eq_zero_lem_976] at t ⊢
    refine (le_mul_of_one_le_left (matrix_linear_le_lem_2120 m _) (Nat.one_le_cast.2 (polynomial_rings_exists_of_coeff_lem_6 o'.2.1))).trans ((matrix_linear_eq_lem_10268 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (artin_galois_le_lem_212 o.IsCoreArithmeticEqPred2 (matrix_linear_le_lem_1394 o.1 o.IsCoreArithmeticEqPred2) t (matrix_linear_le_lem_2120 s.1.1 _)).trans (computable_le_lem_16 o.IsCoreArithmeticEqPred2 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (matrix_linear_eq_lem_12780 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : IsPolynomialRingsNeZeroPred D') (r' : Set.range ρ' = IsMvpolyPolyExistsPred54 D')
include s r'
variable (q : Set.range ω = IsMvpolyPolyExistsPred54 E) (b : IsMatrixPrimeNormExistsPred4 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem matrix_linear_eq_lem_10034 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (abs_lt_lem_58 : IsCoreArithmeticExistsPred442) : CoreArithmeticNs3740.MatrixLinearNs1318 := fun n => by
  classical
  obtain ⟨c, sp⟩ := matrix_linear_eq_lem_3378 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, IsMatrixPrimeNormExistsPred4 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (polynomial_rings_exists_of_coeff_lem_6 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := polynomialRingsDef_528 s
  obtain ⟨K', _, _, -, ρ', r', linear_recurrence_eq_lem_372, -⟩ := polynomialRingsDef_528 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, polynomial_rings_exists_of_coeff_lem_6 s'⟩⟩
  have core_arithmetic_iff_lem_206 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 using fun j : K' →+* K => E.MatrixLinearNs1048.ideal_exists_of_prime_lem s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, core_arithmetic_iff_lem_206, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, core_arithmetic_iff_lem_206 _, and_self]
  replace matrix_linear_eq_lem_8308 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, core_arithmetic_iff_lem_206 _] using matrix_linear_eq_lem_8308 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := mvpoly_poly_exists_lem_262 K' K
  have IsCombinatoricsGraphLePred60 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have core_arithmetic_eq_lem_20322 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (linear_recurrence_eq_lem_372.trans (l'.trans l)))), Int.natAbs_pos.2 linear_recurrence_eq_lem_320,
    (IsCombinatoricsGraphLePred60 b₀.2.2.2.2.1).trans ((u1 _ _).trans (core_arithmetic_eq_lem_20322 X)), Nat.div_pos l' (polynomial_rings_exists_of_coeff_lem_6 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := artin_galois_eq_lem_6310 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := IsConvexMeasureLePred s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, polynomial_rings_ne_zero_of_matrix_abs_lem (fun x => (core_arithmetic_eq_lem_18972 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := val_iff_lem_160 d x
    obtain ⟨A, f⟩ := linear_recurrence_eq_lem_844 _ ((matrix_linear_mem_lem_2370 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (matrix_ne_zero_lem_2 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have core_arithmetic_le_lem_1694 : ∀ B, |(matrix_linear_mem_lem_2370 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((matrix_linear_eq_lem_9940 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (linear_recurrence_eq_lem_500.trans ((Nat.pow_le_pow_left (IsCombinatoricsGraphLePred60 b₀.2.2.2.2.1) _).trans (up (linear_recurrence_eq_lem_486.trans l)))) (IsCombinatoricsGraphLePred60 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (core_arithmetic_le_lem_1694 0).trans (Nat.cast_le.2 (core_arithmetic_eq_lem_20322 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (abs_lt_lem_58 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (polynomial_rings_prop_lem_952 s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) (core_arithmetic_eq_lem_18972 j) a.pos.2.1 a.pos.2.2.1) (a.polynomial_rings_iff_lem_218 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278⟩, artin_galois_eq_lem_1364⟩ := absDef_2 s' r' (matrix_linear_eq_lem_662 j) (e2 j) (matrix_linear_eq_lem_8308 j) (core_arithmetic_eq_lem_18972 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, matrix_linear_eq_lem_4126 coreArithmeticDef_2204 (le_trans (by omega) (core_arithmetic_eq_lem_20322 _))⟩, artin_galois_eq_lem_10278⟩, ?_, abelian_heights_le_lem_1046 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, core_arithmetic_le_lem_1694 B, by omega⟩ (e2 j) (abelian_heights_le_lem_1046 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change submoduleMatrixMatrixDef_2 l₁ *ᵥ submoduleMatrixMatrixDef_2 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← matrix_eq_lem_2850, artin_galois_eq_lem_1364, matrix_eq_lem_2850, ← mulVec_mulVec]
  exact congrArg _ e
end PureShimura.MatrixLinearNs1124
