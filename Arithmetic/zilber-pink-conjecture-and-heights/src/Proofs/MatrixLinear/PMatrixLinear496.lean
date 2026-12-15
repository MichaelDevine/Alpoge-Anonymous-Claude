import Proofs.MatrixLinear.PPolynomialRingsNs2228

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.P
open MatrixLinearNs2372 OptimalSubvarieties Matrix Complex MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred absDef_560 CardStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] CoreArithmeticNs1418.E
variable {g r M R : ℕ}

theorem matrixLinearDef_496 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {p : ArtinGaloisNs1088 (g + r)} (hp : p ∈ absDef_574 g r) {n N : ℕ}
    (h : D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p) n) (hn : n ≤ N) : ∃ 𝔥, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 (0 : ArtinGaloisNs1088 (0 + 0)) p) ∧ MatrixLinearNs466 𝔥 N ∧
      ∀ T ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 (0 : ArtinGaloisNs1088 (0 + 0)) T) → T ∈ D.coreArithmeticDef_62 p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : ArtinGaloisNs1088 (g + r) → ArtinGaloisNs1088 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_step_hyp_41076 : Lie (g' + r'),
        (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 h_step_hyp_41076 (β T) ↔ OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) ∧ ∀ N, MatrixLinearNs466 𝔥 N → MatrixLinearNs466 h_step_hyp_41076 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = convex_measure_eq_lem_4402 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [convex_measure_eq_lem_4402]
  obtain ⟨𝔥, T₀, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h
  obtain ⟨γ, mvpoly_poly_eq_lem_1986, T, polynomial_rings_eq_lem_4406, rfl⟩ := polynomial_rings_exists_lem_148.le (artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ hp))
  obtain ⟨𝔨, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨polynomial_rings_exists_lem_690, -, core_arithmetic_le_lem_4402⟩ := matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_3516
  obtain ⟨-, val_fld_2500, val_fld_2352, -⟩ := core_arithmetic_le_lem_4402 T polynomial_rings_eq_lem_4406.1
  obtain ⟨h_step_hyp_41076, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (zmodDef_96 0) (fun T i j => by simp [e, zmodDef_96]) 𝔨
  replace val_fld_2500 := val_fld_2500 (polynomial_rings_le_lem_1128.artin_galois_iff_lem_678.1 polynomial_rings_eq_lem_4406)
  refine ⟨h_step_hyp_41076, (c1 _).2 val_fld_2500, c2 _ (convex_measure_eventually_lem_94 (polynomial_rings_exists_lem_690 _ polynomial_rings_le_lem_1056) hn), fun T' _ h => ?_⟩
  obtain ⟨T', matrix_linear_eq_lem_12938, rfl⟩ := val_fld_2352.ge (val_fld_2500.artin_galois_iff_lem_678.2 ((c1 _).1 h))
  exact polynomial_rings_exists_lem_148.ge ⟨γ, mvpoly_poly_eq_lem_1986, T', polynomial_rings_le_lem_1128.closed_eq_lem_28 (polynomial_rings_le_lem_1128.artin_galois_iff_lem_678.1 polynomial_rings_eq_lem_4406) ▸ matrix_linear_eq_lem_12938, rfl⟩

theorem matrix_linear_le_lem_1994 (l : coreArithmeticDef_1042) {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (al : D.WittSubspaceNs1056) {p : ArtinGaloisNs1088 (g + r)} (hp : p ∈ absDef_574 g r) :
    D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.val_fld_3830 g r).2.1
  have c := finrank_submodule_le_lem_6 (show tensorLiouvilleDef_70 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.val_fld_3830 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := TensorLiouvilleNs16.finrank_eq_lem_24 l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (MatrixLinearNs996 : 0 ≤ N) (IsPolynomialRingsExistsPred146 : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg MatrixLinearNs996 _
  have matrix_linear_mem_lem_1776 : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) IsPolynomialRingsExistsPred146 c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow MatrixLinearNs996 (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (matrix_linear_mem_lem_1776.trans hY) (sq_nonneg C)]

theorem matrix_linear_eq_lem_8336 (H : PolynomialRingsNs2228) : IsWittSubspaceEqPred660 := by
  intro tac_step_4 iso core_arithmetic_eq_lem_14142 core_arithmetic_eq_lem_18220 abelian_heights_prop_of_finrank_lem_2 artin_galois_eq_lem_3910 matrix_linear_prop_lem_2304 h_step_hyp_10048 g M lv r 𝔲 D R submoduleDef_50 μ hμ 𝒢 h𝒢 a d t ar p hp h_eq_hyp_9032 IsAbsExistsPred342
  classical
  have cl : ∀ s, MatrixLinearNs1690 g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact matrix_linear_eq_lem_192 H tac_step_4 iso core_arithmetic_eq_lem_14142 artin_galois_eq_lem_3910 matrix_linear_prop_lem_2304 h_step_hyp_10048 lv ih
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, IsMatrixLinearExistsPred124⟩ := card_le_lem_282 lv submoduleDef_50.1
  have polynomial_rings_dvd_lem := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := artin_galois_le_lem_1020 H.h0 ar
  obtain ⟨matrix_linear_mem_lem_1776, -⟩ := matrix_linear_exists_of_poly_lem H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = hasDerivDef_8 M by rw [hasDerivDef_8]; push_cast; rfl] at matrix_linear_mem_lem_1776
  obtain ⟨k, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := a1.elim matrix_linear_mem_lem_1776
  have := MatrixLinearNs1842.artin_galois_prop_lem_2656 k h_eq_hyp_9032
  have fin := (MatrixLinearNs1842.finrank_ncard_le_lem k _ (MatrixLinearNs1842.artin_galois_le_lem_1782 k (IsMvpolyPolyCoeffNeZeroPred (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (MatrixLinearNs1842.CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : PolynomialRingsNs64 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (MatrixLinearNs1842.mvpoly_poly_tot_deg_iff_lem_8
    (fun L c => (H.G.f.val_fld_3218 L c).1) k h_eq_hyp_9032 hn.ge).trans (Nat.mul_le_mul_left n linear_recurrence_eq_lem_486), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (linear_recurrence_eq_lem_500 (.inl i)), MatrixLinearNs1842.artin_galois_le_lem_1782 k _ i]⟩
  have hb := cl _ 𝔲 D R submoduleDef_50 μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg IsAbsExistsPred342 (matrix_linear_le_lem_1994 H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 (600 * ((g + r) ^ 2 + 1)) R
  have artinGaloisDef_738 : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 45 lR)).trans_eq hU.symm
  have MatrixLinearNs646 := artinGaloisDef_738 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 45 R)
  have h_step_hyp_25160 := matrix_linear_mem_of_mvpoly_poly_lem_134.mono MatrixLinearNs646
  have core_arithmetic_eq_lem_20322 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_hyp_25160
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (artinGaloisDef_738 (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (Le.mono (j := 3) (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 IsMatrixLinearExistsPred124) Le.abelian_heights_le_lem_14))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_5534 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have MatrixLinearNs1718 : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have WittSubspaceNs1126 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have ComplexAnalyticNs164 : Y ≤ n * (U * (d + t + 2)) := by
    have mvpoly_poly_eq_lem_1986 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (show 0 ≤ t + 2 by linarith)]
  have artinGaloisDef_132 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ absDef_574 g r, (IsMvpolyPolyCoeffNeZeroPred (D.θ p') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p') N := fun σ p' m e => by
    have w := tensorPower h_step_hyp_25160 WittSubspaceNs1126 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 45 _).trans_eq hU.symm)
    have abelianHeightsDef_260 := tensorPower (y := Y) (e := 1) h_step_hyp_25160 WittSubspaceNs1126 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) h_step_hyp_25160)
    obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_prop_of_finrank_lem_2 g M polynomial_rings_dvd_lem r 𝔲 D R submoduleDef_50 p' m _ _ (artin_galois_eq_of_card_lem_6 H.h0 (U := U)
      ((dg.map σ).convexMeasureDef_16 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (artin_galois_le_lem_342 H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact artinGaloisDef_738 (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (Le.mono (j := 1) (Le.mul (Le.coreArithmeticDef_56 submoduleDef_50.2.1) (Le.coreArithmeticDef_56 submoduleDef_50.2.1)))))))
    refine ⟨N, mvpoly_poly_eq_lem_1986.trans ?_, polynomial_rings_eq_lem_4406⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (abelian_heights_le_lem_14 h_step_hyp_25160 WittSubspaceNs1126 ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (artinGaloisDef_738 le_rfl))
    generalize (U * Y) ^ U = W at abelianHeightsDef_260 ⊢
    have complexAnalyticDef_38 : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_20322 (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ MatrixLinearNs1842.CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (D.θ p)), ∃ p', IsMvpolyPolyCoeffNeZeroPred (D.θ p') = ξ ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 p') = D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) ∧
      p' ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a ∧ ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.CoreArithmeticNs2664 (D.coreArithmeticDef_62 p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (hasDerivDef_8 M) = hasDerivDef_8 M := x _ (linear_recurrence_eq_lem_500 (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.galois_mem_lem_4 σ s2 p hp.1
    obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := matrix_linear_mem_of_mvpoly_poly_lem_146 H.G al h𝒢 (fun i => x _ (linear_recurrence_eq_lem_500 (.inl i))) s2 c hp IsAbsExistsPred342
    exact ⟨p', prop_fld_1064, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, artinGaloisDef_132 σ p' core_arithmetic_eq_lem_9840.1 prop_fld_1064⟩
  choose! f f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_step_hyp_25160.E 1)) (lt_of_lt_of_le (by norm_num) h_step_hyp_25160)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    CoreArithmeticNs1418.matrix_linear_eq_lem_192 h_step_hyp_25160 (Le.mono (j := 2) (Le.mul Le.abelian_heights_le_lem_14 (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 U)))))
  have sumDef_200 : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := core_arithmetic_eq_lem_18220 g M polynomial_rings_dvd_lem r 𝔲 D _ (submodule_le_lem_28 submoduleDef_50 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 MatrixLinearNs646)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (artin_galois_prop_of_mvpoly_poly_lem_344 _ _ h𝒢 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 MatrixLinearNs646) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := ArtinGaloisNs1088 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.matrixLinearDef_510 (D.coreArithmeticDef_62 p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := linear_recurrence_eq_lem_360 ξ x
        exact ⟨linear_recurrence_eq_lem_228 ξ x, f2 ξ x, matrixLinearDef_496 H.G H.l D (linear_recurrence_eq_lem_228 ξ x).1 polynomial_rings_eq_lem_4406 (Nat.le_floor mvpoly_poly_eq_lem_1986)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨val_fld_48, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((artin_galois_eq_lem_1958 e).symm.trans
          (f1 val_fld_48 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x val_fld_48 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 val_fld_48 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact linear_recurrence_eq_lem_836 ξ (fin.mem_toFinset.1 x) j
  have IsSubmoduleMatrixMatrixIffPred := solve c0 h_le_hyp_5534 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key ComplexAnalyticNs164
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artinGaloisDef_132 (RingEquiv.refl ℂ) p hp.1 rfl
  have h_eq_hyp_6112 := h_step_hyp_25160.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [CoreArithmeticNs1418.abs_le_lem_1444]
    exact_mod_cast CoreArithmeticNs1418.matrix_linear_eq_lem_192 h_step_hyp_25160 (Le.mono (j := 1) (Le.mul (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 32 U))))
  have matrix_linear_eq_lem_12938 : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (ComplexAnalyticNs164.trans (mul_le_mul_of_nonneg_right IsSubmoduleMatrixMatrixIffPred (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (matrix_linear_le_lem_884 h_eq_hyp_6112 PolynomialRingsNs1210 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), polynomial_rings_eq_lem_4406⟩
  · refine ((mvpoly_poly_eq_lem_1986.trans (pow_le_pow_left₀ (by linarith) matrix_linear_eq_lem_12938 _)).trans ((pow_mul _ _ _).ge.trans
      (tensorPower h_eq_hyp_6112 PolynomialRingsNs1210 (by positivity) le_rfl (CoreArithmeticNs1418.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_eq_hyp_6112)
  · simp only [hU, CoreArithmeticNs1418.abs_le_lem_1444]
    exact CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by omega) R

end ArtinGaloisNs298.P
