import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisExists
import Proofs.ArtinGalois.ArtinGaloisNs476CoreArithmetic2588
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs1416
open UniformBounds
section
open IntermediateField Submodule Set Filter Module MvPowerSeries UniformBounds.ArtinGaloisNs2750
def IsFinrankSubmoduleExistsPred4 (n₀ c : ℕ) : Prop := MatrixLinearStruct36 fun k K _ _ _ => ArtinGaloisNs k K → CoreArithmeticNs184 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → IsSubmoduleAbsExistsPred18 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ CoreArithmeticNs184 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem artin_galois_eq_lem_2998 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sumDef_528 : UniformBounds.IsSumIffPred26) (core_arithmetic_eq_lem_25148 : UniformBounds.IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : UniformBounds.ArtinDedekindLSeries) (ord : UniformBounds.IsContNormAbsExistsPred) (abelian_heights_eq_lem_3072 : UniformBounds.IsArtinGaloisExistsPred130) (matrix_linear_eq_lem_3946 : UniformBounds.MatrixZmodStruct14) (cn : UniformBounds.IsIdealNcardEventuallyPred) (n₀ : ℕ) : IsFinrankSubmoduleExistsPred4 n₀ (2 ^ n₀ * (3 * n₀ * (2 * matrixLinearDef_800 n₀))) := by
  intro k K _ _ _ _ f polynomial_rings_eq_lem_2166 n hn mvpolyPolyIdealDef_142 U B b i fU schemesCurvesDef_832 matrix_linear_le_lem_1332 matrix_linear_eq_of_cont_lem_18 matrix_linear_eq_lem_4104 i0 hb
  obtain ⟨n', t, ht, e⟩ := artin_galois_exists_lem_380 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans mvpolyPolyIdealDef_142)
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (sumDef_528.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_step_hyp_2702⟩ := (ord k K polynomial_rings_eq_lem_2166 _ t D τ U ty fU).1 b hb
  obtain ⟨β, coreArithmeticDef_504, h_ne_zero_hyp_1158⟩ := B.exists_mem_ne_zero_of_ne_bot matrix_linear_le_lem_1332
  have wittSubspaceDef_592 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_ne_hyp_412 : U ^ i * B ≠ ⊥ := mul_ne_zero wittSubspaceDef_592 matrix_linear_le_lem_1332
  have polynomial_rings_eq_lem_1896 := (fU.pow i).mul schemesCurvesDef_832
  obtain ⟨j, ideal_zmod_eventually_lem, a, ha, cp, hs⟩ := (ord k K polynomial_rings_eq_lem_2166 _ t D τ _ ty polynomial_rings_eq_lem_1896).2.2 (b * i) (Nat.mul_pos matrix_linear_eq_lem_4104 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, artin_galois_mem_lem_518 (submodule_deg_abs_le_lem ms i) (artin_galois_mem_lem_1060 coreArithmeticDef_504),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_ne_zero_hyp_1158 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_step_hyp_2702 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 i0) ideal_zmod_eventually_lem).trans_le ha)
  obtain ⟨F, h_step_hyp_52440, diffOnDiffProdDef, hF⟩ := abelian_heights_eq_lem_3072 k K polynomial_rings_eq_lem_2166 _ t D τ _ ty (polynomial_rings_eq_lem_1896.pow j) a a0 hs
  have IsArtinGaloisExistsPred252 : ArtinGaloisNs k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top f))
  obtain ⟨q, t', ht', e'⟩ := artin_galois_exists_lem_380 IsArtinGaloisExistsPred252
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_hyp_52440 (bot_unique fun x m => polynomial_rings_eq_lem_2166 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (matrixLinearDef_1116 k F IsArtinGaloisExistsPred252 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (sumDef_528.1 k F IsArtinGaloisExistsPred252 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans mvpolyPolyIdealDef_142).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, artin_galois_eq_lem_2998, l⟩ := low core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 matrix_linear_eq_lem_3946 cn f polynomial_rings_eq_lem_2166 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (polynomial_rings_eq_lem_1896.pow j) (pow_ne_zero j h_ne_hyp_412)
    (artin_galois_eq_lem_7992 h_ne_hyp_412 (artin_galois_eq_lem_8836 wittSubspaceDef_592 matrix_linear_eq_of_cont_lem_18) ideal_zmod_eventually_lem) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_hyp_52440, diffOnDiffProdDef, j * j', Nat.mul_pos ideal_zmod_eventually_lem p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * matrixLinearDef_800 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter Module UniformBounds.ArtinGaloisNs476
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
theorem artin_galois_exists_lem_102 (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) {n c : ℕ} (hc : IsFinrankSubmoduleExistsPred4 n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), ArtinGaloisNs1316 z D → GeneralType k K → CoreArithmeticNs184 F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → MatrixLinearNs2108 F D μ → MatrixLinearNs2444 F D d μ →
      ∃ E : IntermediateField F K, CoreArithmeticNs184 E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ MatrixLinearNs2108 E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ deriv_norm_integral_le_lem_2 e ⟨w, polynomial_rings_lt_lem_158, N, MatrixLinearNs996, h_mem_hyp_2182, B⟩ ⟨m, b, matrix_linear_eq_lem_4104, coreArithmeticDef_2492, L⟩
  have := submoduleDef_248 k F
  have R := matrix_linear_eq_lem_10882 k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (CombinatoricsGraphNs470 D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, PolynomialRingsNs1206, IsPolynomialRingsExistsPred178, j, ideal_zmod_eventually_lem, M, B', l⟩ := hc F K (ArtinGaloisNs.top F f.fg) g d deriv_norm_integral_le_lem_2 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (abs_exists_lem_222 ge subset_span) matrix_linear_eq_lem_4104 i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 i0) ideal_zmod_eventually_lem
    omega)
  refine ⟨E, IsPolynomialRingsExistsPred178, drop g E PolynomialRingsNs1206 e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((matrix_linear_mem_lem_244 k F K (CombinatoricsGraphNs470 D w) N).2 B).1 M (M * N) le_rfl
    have q := ((matrix_linear_mem_lem_244 F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((matrix_linear_mem_lem_244 k F K (CombinatoricsGraphNs470 D (M * w)) (M * N)).2 (matrix_linear_subset_lem_60 p (matrix_linear_le_lem_2440 _ _))).2.2 E (CombinatoricsGraphNs470 D (N * (j * (i * m + i))))
      (matrix_linear_subset_lem_60 q (submodule_abs_le_lem_18 (submodule_abs_le_lem_18 ((mul_le_mul' (submodule_abs_le_lem_18 le_rfl i) le_rfl).trans (submodule_le_lem_268 _ _)) j) N))
    exact matrix_linear_subset_lem_60 r ((R _).2.1 _)
theorem convex_measure_eq_of_norm_lem_8 (sub : UniformBounds.IsMatrixLinearEqPred912) (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (tow : UniformBounds.IsSurjExistsPred2) {n m c a : ℕ} (hc : IsFinrankSubmoduleExistsPred4 n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra ArtinGaloisStruct462 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), ArtinGaloisNs ArtinGaloisStruct462 k → ArtinGaloisNs1316 z D → CoreArithmeticNs184 k K → GeneralType k K →
    CoreArithmeticNs184 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, MatrixLinearNs2108 F D μ → MatrixLinearNs2444 F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ ConvexMeasureSitesNs k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f mvpoly_poly_eq_zero_of_prime_val_lem gt g d core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 e μ core_arithmetic_ne_zero_lem_264 B L
    obtain ⟨E, IsPolynomialRingsExistsPred178, ⟨d', mvpoly_poly_det_exists_lem_2, e'⟩, B'⟩ := artin_galois_exists_lem_102 matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 hc k F K σ z D f gt g d μ deriv_norm_integral_le_lem_2 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : MatrixLinearNs2108 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases core_arithmetic_prop_lem_2588 sub matrix_linear_mem_lem_244 tow q f mvpoly_poly_eq_zero_of_prime_val_lem gt IsPolynomialRingsExistsPred178 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, convexMeasureDef_642, t, r⟩ := hC k E K σ z D q f mvpoly_poly_eq_zero_of_prime_val_lem gt IsPolynomialRingsExistsPred178 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le core_arithmetic_ne_zero_lem_264 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, convexMeasureDef_642, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem IsAbelianHeightsLePred24 (cp : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * ArtinGaloisNs2750.matrixLinearDef_800 n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have tensorPower := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec ArtinGaloisNs2750.matrixLinearDef_800 := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (tensorPower _ _ (.const 3) .id)))
    (tensorPower _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (tensorPower _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (tensorPower _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem artin_galois_prop_lem_924 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sumDef_528 : UniformBounds.IsSumIffPred26) (core_arithmetic_eq_lem_25148 : UniformBounds.IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : UniformBounds.ArtinDedekindLSeries) (ord : UniformBounds.IsContNormAbsExistsPred) (abelian_heights_eq_lem_3072 : UniformBounds.IsArtinGaloisExistsPred130) (matrix_linear_eq_lem_3946 : UniformBounds.MatrixZmodStruct14) (cn : UniformBounds.IsIdealNcardEventuallyPred) (sub : UniformBounds.IsMatrixLinearEqPred912) (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8)
    (tow : UniformBounds.IsSurjExistsPred2) (cp : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : UniformPoints2.IsFinrankComputableExistsPred2 := by
  obtain ⟨a, pa, ha⟩ := IsAbelianHeightsLePred24 cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ core_arithmetic_eq_lem_20068 g gt cd μ core_arithmetic_ne_zero_lem_264 w b matrix_linear_eq_lem_4104 l r
  obtain ⟨i, i0, ne, -⟩ := (matrix_linear_eq_lem_10882 k K fg σ z D f 0).2.2.2.2.2 gt
  exact convex_measure_eq_of_norm_lem_8 sub matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 tow (artin_galois_eq_lem_2998 matrixLinearDef_1116 sumDef_528 core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 ord abelian_heights_eq_lem_3072 matrix_linear_eq_lem_3946 cn n) (ha n) m0 h (n + 1) k k K σ z D core_arithmetic_eq_lem_20068 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ core_arithmetic_ne_zero_lem_264 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ core_arithmetic_ne_zero_lem_264, (matrix_linear_mem_lem_244 k k K _ i).1 ne⟩
    ⟨w, b, matrix_linear_eq_lem_4104, l, by rwa [artinGaloisDef_56, span_eq]⟩
end UniformPoints2.ArtinGaloisNs1416
