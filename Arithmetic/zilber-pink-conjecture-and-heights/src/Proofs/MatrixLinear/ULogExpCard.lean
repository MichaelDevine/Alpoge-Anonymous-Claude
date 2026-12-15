import Proofs.MatrixLinear.UConvexMeasureLt
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.RMatrixExists190
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
theorem log_exp_card_exists_lem_4 (w : MatrixLinearNs2198) (ι : Type) [Fintype ι] : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card ι)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card ι)).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).core_arithmetic_eq_lem_240 fun c₀ w C => (w (C + 7)).core_arithmetic_eq_lem_240 fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have matrix_linear_eq_lem_9940 : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem matrix_linear_exists_lem_742 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (w : MatrixLinearNs2198) : MatrixLinearNs1356 := fun n => by
  choose c complexAnalyticDef_134 c0 mk using fun m => (R.matrix_exists_lem_190 matrix_linear_exists_lem_470 sqrtNormIntegralDef m).ex
  obtain ⟨k, hk, matrixLinearDef_962⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (k m)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ h_eq_hyp_5898 hw using fun m => (log_exp_card_exists_lem_4 w (Fin m)).ex
  have matrix_linear_le_lem_2338 : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have mvpoly_poly_eq_lem_1986 : ∀ m, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card (Fin (c₀ m)))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 10) := fun m => inferInstance
  have polynomial_rings_eq_lem_4406 : ∀ m s, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (e m s)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 10) := fun m s =>
    have h1 : PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card (Fin m))).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (10 * C))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 1) :=
      inferInstance
    PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.convexMeasureDef_16 (x := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.core_arithmetic_mem_lem_1114 (T := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (e m)) (fun _ h => h s)
      (x := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.coreArithmeticDef_56 (x := be m) (y := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.coreArithmeticDef_56 (x := h1) (y := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.self))))
  have bs : ∀ m, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (∑ s, e m s)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 11) := fun m =>
    have : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs1988 Finset.univ (e m)) _ :=
      PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.prop_fld_1548 (x := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.coreArithmeticDef_56 (x := mvpoly_poly_eq_lem_1986 m) (y := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.self)) (y := fun s => PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.coreArithmeticDef_56 (x := polynomial_rings_eq_lem_4406 m s) (y := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.self))
    PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.convexMeasureDef_16 (x := PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314.core_arithmetic_prop_lem_8 (s := Finset.univ) (f := e m))
  obtain ⟨IsSumProdLePred2, hE, card_ne_zero_lem_14⟩ : ∃ IsSumProdLePred2 : ℕ → ℕ, (∀ m, IsSumProdLePred2 m = ∑ s, e m s) ∧
    ∀ m, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (IsSumProdLePred2 m)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 11) := ⟨_, fun _ => rfl, bs⟩
  have abs_lt_lem_418 : ∀ m, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 ((k m + m + 1) * (10 * IsSumProdLePred2 m))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * IsSumProdLePred2 m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (matrix_linear_le_lem_2338 c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ computable_le_lem_16 Y a
  have core_arithmetic_eq_lem_20322 := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := matrix_linear_eq_of_matrix_lem_928 (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := matrix_linear_le_lem_368 m
  have d1 : |matrixDef_2 D| ≤ u := le_trans (by rw [matrixDef_2]; exact_mod_cast d.trans (by omega)) core_arithmetic_eq_lem_20322
  obtain ⟨F, E⟩ := N.A.matrix_linear_prop_lem_1860 C0 u1.le p up lo rfl a0 h2 (fun i j => matrix_linear_eq_lem_2812 (matrix_linear_exists_lem_448 (matrix_linear_exists_lem_610 i) (matrix_linear_exists_lem_610 j)))
    (fun i j => matrix_linear_mem_lem_2428 (matrix_linear_exists_lem_610 i) (matrix_linear_exists_lem_610 j)) (fun i => matrix_linear_eq_lem_2812 (matrix_linear_mem_lem_484 _)) matrix_linear_eq_lem_6460 matrix_linear_ne_zero_lem_652 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.deriv_sum_eq_of_coeff_lem C0 F E (N.A.tensor_liouville_ne_zero_lem_34 C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have prod_eq_of_matrix_sum_lem : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : MatrixLinearNs466 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (combinatoricsGraphDef_40 P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.matrix_linear_exists_lem_1522 C0 F E _ _ (tensor_liouville_mem_lem_48 i)
    convert sub_mem (N.A.matrix_linear_prop_lem_716 C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := core_arithmetic_eq_lem_20322.trans (le_self_pow₀ u1.le (by omega))
  have B : MatrixLinearNs1958 D (wittSubspaceDef_836 D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(card_prod_eq_lem_8 D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (card_prod_eq_lem_8 D).abs_exists_lem_168 h, (card_prod_eq_lem_8 D).inv]
    refine (N.A.sum_le_lem_1426 C0 u1.le p up lo S (by positivity) h1 ?_ ((card_prod_eq_lem_8 D).norm_le_of_matrix_abs_lem_2 h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (norm_le_lem_1184 le_rfl Y).trans (pu _ (by omega))⟩
  rw [← prod_eq_of_matrix_sum_lem] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, wittSubspaceDef_836 D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.IsConvexMeasureLePred100 le_rfl, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 B.1)).2 (matrix_linear_eq_lem_2150 g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((card_prod_eq_lem_8 D).inv h y).symm⟩, P, a ∘ some, ψ, (matrix_linear_iff_of_submodule_lem_6 (submodule_eq_lem_358 a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (matrix_linear_le_lem_2338 (fun m => (k m + m + 1) * (10 * IsSumProdLePred2 m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [submodule_eq_lem_358, ← matrix_linear_mem_lem_56, matrix_linear_eq_zero_lem_976]
    exact ⟨B.2.2 i, S.det_eq_lem_342 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.abelian_heights_eq_lem_3072 i j
theorem matrix_linear_eq_lem_3136 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : IsMatrixLinearEqPred1634 := fun _ => matrix_linear_exists_lem_742 matrix_linear_exists_lem_470 sqrtNormIntegralDef
end PureShimura.CoreArithmeticNs3740.U
