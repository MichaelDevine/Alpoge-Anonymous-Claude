import Proofs.MatrixLinear.MatrixLinearNs1036SubmoduleAbsExists
import Proofs.MatrixLinear.MatrixLinearNs1036MatrixLinearAbs
import Proofs.CoreArithmetic.SAbsLe1282

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (IsAbsLePred72 IsMvpolyPolyTotDegEqZeroPred ConvexMeasureSitesNs CombinatoricsGraphNs938 IsWittSubspaceEqPred1046 IsWittSubspaceExistsPred30)
open ArtinGaloisNs298.S (ad core_arithmetic_eq_lem_16174 abs_le_lem_1282)
open CoreArithmeticNs1418 (E ContainsSpecialLinear Le)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

theorem sum_eq_lem_1106 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (T : ArtinGaloisNs1088 (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [TensorLiouvilleNs16.θ, mvpoly_poly_eq_lem_74]
theorem mvpoly_poly_lt_lem_14 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (X : OptimalSubvarieties.B.CoreArithmeticNs104) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (ArtinGaloisNs1088 (g + r))} (hV : CoreArithmeticNs1418.PolynomialRingsNs2300 (absDef_574 g r) D.θ Set.univ R V) {γ : IsMultiplicativeSpectrumPoint (g + r)}
    (hγ : MatrixLinearNs1276 γ) (Z : CoreArithmeticStepNs2 g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ absDef_574 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ arithmeticAction γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (linear_recurrence_eq_lem_500 P).aeval _ fun i => isHomogeneous_monomial 1 (polynomial_rings_not_lem_24 i)
  choose f f1 f2 using fun P : 𝒢 => X.mvpoly_poly_iff_lem_80 hM hd (matrix_linear_eq_lem_3084 l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (linear_recurrence_eq_lem_486 P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l hγ) hT
  rw [inv_inv] at e
  have linear_recurrence_eq_lem_228 : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (arithmeticAction γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, matrix_linear_eq_lem_13820, sum_eq_lem_1106]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, OptimalSubvarieties.C.supp_iff_lem_56, one_mul, sub_eq_zero, linear_recurrence_eq_lem_228]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨arithmeticAction γ⁻¹.1 T, ⟨polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [matrix_linear_eq_lem_4446 G l hγ a.1]
    exact a.2 P.1 P.2

theorem artin_galois_lt_lem_414 {R : ℕ} (hR : ContainsSpecialLinear R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem witt_subspace_eq_zero_of_sum_lem_4 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) {R : ℕ} (hR : ContainsSpecialLinear R) (h : g ≤ R) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ ∧ IsAbsLePred72 (arithmeticAction γ.1 T) ∧ IsSubmoduleMatrixAbsLePred (1 / E 1 R) (arithmeticAction γ.1 T) :=
  (OptimalSubvarieties.ArtinGaloisNs1838.abs_le_lem_1750 G.f.val_fld_4024 l.val_fld_388 l.val_fld_346 l.val_fld_1226 combinatoricsGraphDef_88 hT).imp fun _ a => ⟨a.1, a.2, a.2.1, polynomial_rings_prop_lem_1074 (artin_galois_lt_lem_414 hR)
    (one_div_le_one_div_of_le (by unfold MatrixLinearNs2372.N.zmodZmodDef; positivity) (Nat.cast_le.2 (abs_le_lem_1282 hR h))) ((combinatoricsGraphDef_88 g).2 _ a.2.2.1), a.2.2.2⟩
theorem abs_lt_lem_484 {n : ℕ} (U : Set (AbelianHeightsNs14 n ℂ)) (T : ArtinGaloisNs1088 n) : finrankSubmoduleDef_2 U T < 4 * (n * n) + 1 ∧ finrankSubmoduleDef_8 U T < 4 * (n * n) + 1 := by
  have abelianHeightsDef_526 : finrankSubmoduleDef_2 U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : finrankSubmoduleDef_8 U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem log_le_lem_14 {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem abelian_heights_le_lem_518 (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem matrix_linear_le_lem_2172 (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem polynomial_rings_le_lem_496 {R n M i x r e m c B ι : ℕ} (hR : ContainsSpecialLinear R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      MatrixLinearNs770 ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [MatrixLinearNs770]
  have mu := @ArtinGaloisNs298.S.core_arithmetic_le_lem_90
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .abelian_heights_le_lem_14
  have convexMeasureDef_106 : ∀ {k}, Le 0 (E k R) 3 := .abelian_heights_le_lem_14
  have polynomial_rings_le_lem_1608 : ∀ {k}, Le 0 (E k R) 4 := .abelian_heights_le_lem_14
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).core_arithmetic_le_lem_78 hn
  have artinGaloisDef_92 : ∀ {k}, Le 4 (E k R) B := ((ad (mu polynomial_rings_le_lem_1608 (mu cn cn)) n1).core_arithmetic_le_lem_78 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).core_arithmetic_le_lem_78 hι.le).mono (by norm_num)
  have IsTensorLiouvilleLePred := ((CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR ((ad ci (Le.abelian_heights_le_lem_14 (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (CoreArithmeticNs1418.abs_le_lem_1406 _ (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu polynomial_rings_le_lem_1608 (A hM))) (mu (ad (ad artinGaloisDef_92 artinGaloisDef_92) n1) convexMeasureDef_106))
      (mu (ad (Le.coreArithmeticDef_56 (j := 0) hm) n1) (A he))) ci) (Le.coreArithmeticDef_56 (j := 0) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (CoreArithmeticNs1418.core_arithmetic_eq_lem_20330 12 R).ge
  have artinGaloisDef_132 : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).core_arithmetic_le_lem_78 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).core_arithmetic_eq_lem_178 (core_arithmetic_eq_lem_16174 (mu polynomial_rings_le_lem_1608 (A hM)) (mu artinGaloisDef_132 (A hi)))).core_arithmetic_le_lem_78 hc).mono (by norm_num)
  exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR ((mu (mu (mu (mu cg (core_arithmetic_eq_lem_16174 (A hi) artinGaloisDef_132)) (mu artinGaloisDef_92 artinGaloisDef_92)) (Le.coreArithmeticDef_56 (j := 0) IsTensorLiouvilleLePred)) (ad (A le_rfl) convexMeasureDef_106)).mono
    (by norm_num))).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R)

attribute [local irreducible] MatrixLinearNs770

theorem matrix_linear_prop_lem_1538 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (cn : IsMvpolyPolyTotDegEqZeroPred) {κ₁ κ₂ κ₃ : ℕ} (al : IsMvpolyPolyFinrankLePred10 κ₁)
    (ju : IsMatrixExistsPred204 κ₂) (idealSubmoduleDef : IsPolynomialRingsMemPred4 κ₃) (ms : IsSubmoduleAbsIffPred2) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : IsWittSubspaceExistsPred30 :=
    fun g M lv r 𝔲 D R scheme_eq_lem_284 g₁ r₁ e V gg rr e0 coreArithmeticDef_1016 cut s hs' n N S WittSubspaceWeightNs10 h1 h2 h3 => by
  classical
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨scheme_eq_lem_284, -, f2, linear_recurrence_exists_of_matrix_lem_4⟩ := scheme_eq_lem_284
  have hg := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).good
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).pure.1.1.le
  have hR : ContainsSpecialLinear R := lv.absProdDef_2.mono (m1.trans scheme_eq_lem_284.1)
  have matrixDef_32 : g ≤ R := le_self_add.trans scheme_eq_lem_284.2
  have rR : r ≤ R := le_add_self.trans scheme_eq_lem_284.2
  have ArtinGaloisNs2232 : R + R ≤ E 1 R := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (Le.add (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace idealSubmoduleDef := idealSubmoduleDef g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V := cut.submodule_mem_lem_6 subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1
  have X := val_iff_lem_12 G l b
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, h_step_hyp_47984, hΓ⟩ := X.card_exists_lem_80 (g := g) (r := r) lv.1 hd
  have s2 := (b.val_fld_2866 g r M _ _ hg 𝔲 D).2
  choose Z₀ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using OptimalSubvarieties.C.deg_ne_zero_lem (g := g) (M := M) D.symm
  have artinGaloisDef_260 := matrix_linear_iff_lem_316 (g := g) G l D.symm linear_recurrence_exists_of_matrix_lem_4 g₁ r₁
  obtain ⟨m, submodule_iff_lem_122, ms⟩ : ∃ m ≤ E 11 R, IsSubmoduleAbsExistsPred8 (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (artin_galois_lt_lem_414 hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans matrixDef_32) matrixDef_32).trans ArtinGaloisNs2232)
      ((Nat.add_le_add (rr.trans rR) rR).trans ArtinGaloisNs2232) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : ArtinGaloisNs1088 (g₁ + g + (r₁ + r))), finrankSubmoduleDef_2 U T < B ∧ finrankSubmoduleDef_8 U T < B := eB ▸ abs_lt_lem_484
  have val_fld_2604 : ∀ γ : Γ.filter MatrixLinearNs1276, MatrixLinearNs1276 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z matrix_linear_mem_lem_616 IsConvexMeasureExistsPred82 using fun (γ : Γ.filter MatrixLinearNs1276) (o : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) => deg_mem_lem G l X lv.1 hd coreArithmeticDef_2492 (Z₀ o) (val_fld_2604 γ)
  obtain ⟨γ₁, r1, -, r2⟩ := witt_subspace_eq_zero_of_sum_lem_4 G l combinatoricsGraphDef_88 hR (gg.trans matrixDef_32) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = MatrixLinearNs770 (Fintype.card (derivCoeffNatDegDef (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter MatrixLinearNs1276 × (complexAnalyticDef_96 r → MatrixLinearNs1568 g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := complexAnalyticDef_96 r), hK]
    exact polynomial_rings_le_lem_496 hR (by have := scheme_eq_lem_284.2; omega) (m1.trans scheme_eq_lem_284.1) (by simpa [two_mul] using log_sum_prod_exists_lem.trans scheme_eq_lem_284.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) coreArithmeticDef_1016 submodule_iff_lem_122
      ((Finset.card_filter_le _ _).trans (h_step_hyp_47984.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter MatrixLinearNs1276 × (complexAnalyticDef_96 r → MatrixLinearNs1568 g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (matrix_linear_le_lem_2172 R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB h_step_hyp_47984
  obtain ⟨x, S', t1, t2, matrix_linear_le_lem_2088⟩ := sum_le_of_card_lem_18 (β := (Γ.filter MatrixLinearNs1276 × (complexAnalyticDef_96 r → MatrixLinearNs1568 g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ q) ∧ arithmeticAction x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).CoreArithmeticNs16 ∧
      (IsAbsLePred72 (arithmeticAction x.1.1.1.1 q) ∧ IsSubmoduleMatrixAbsLePred (1 / E 1 R) (arithmeticAction x.1.1.1.1 q)) ∧ arithmeticAction x.1.1.1.1 q ∈ arithmeticAction x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.matrixLinearDef_510 (D.coreArithmeticDef_62 (arithmeticAction x.1.1.1.1 q)) = n ∧ ∃ 𝔥, ConvexMeasureNs1540 𝔥 (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) ∧ MatrixLinearNs466 𝔥 ((1 + R) * N) ∧
        finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) = x.2.1 ∧ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 (zmodDef_96 (arithmeticAction γ₁.1 s) T) → T ∈ D.coreArithmeticDef_62 (arithmeticAction x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 hV a1
    choose o ho using (coreArithmeticDef_2492.off p m).2
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := s2 _ p (matrix_linear_ne_zero_lem_38 o p m ho)
    obtain ⟨-, n1, -, polynomial_rings_not_lem_24⟩ := ((l.val_fld_3830 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, polynomial_rings_not_lem_24.ge ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).1, rfl⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := witt_subspace_eq_zero_of_sum_lem_4 G l combinatoricsGraphDef_88 hR matrixDef_32 witt_subspace_eq_lem_336.1
    obtain ⟨γ', coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := hΓ γ g1
    have artin_galois_eq_lem_4184 := polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l artin_galois_eq_lem_1364) witt_subspace_eq_lem_336.1
    have matrix_linear_eq_lem_266 : arithmeticAction γ'.1 (arithmeticAction (γ'⁻¹ * γ).1 q) = arithmeticAction γ.1 q := by
      rw [← core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l artin_galois_eq_lem_1364) artin_galois_eq_lem_10278 witt_subspace_eq_lem_336.1, mul_inv_cancel_left]
    have matrix_linear_eq_lem_11610 := (D.sep p m _ artin_galois_eq_lem_4184).2 ⟨_, artin_galois_eq_lem_1364, q, witt_subspace_eq_lem_336, rfl⟩
    have finrank_eq_lem_10 := IsConvexMeasureExistsPred82 ⟨γ', Finset.mem_filter.2 ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩⟩ o _ artin_galois_eq_lem_1364 q ⟨polynomial_rings_eq_lem_3516 witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩
    rw [mul_inv_cancel_left] at finrank_eq_lem_10
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.coreArithmeticDef_62 (arithmeticAction γ.1 q) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p := by
      rw [((idealSubmoduleDef r 𝔲 D V hV q witt_subspace_eq_lem_336.1).2 γ g1).2.1, ((idealSubmoduleDef r 𝔲 D V hV p m).1 q witt_subspace_eq_lem_336.1 ((D.sep p m q witt_subspace_eq_lem_336.1).2 (artin_galois_mem_lem_1248 _ witt_subspace_eq_lem_336))).1]
    obtain ⟨h_step_hyp_13098, d1, d2⟩ := artinGaloisDef_260 𝔥 _ N a3 polynomial_rings_le_lem_1128
    obtain ⟨δ, d3, -, core_arithmetic_le_lem_3474⟩ := (l.val_fld_366 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_step_hyp_41478, combinatorics_graph_eq_lem_3330⟩ := matrix_linear_exists_lem_996 G δ h_step_hyp_13098
    have matrix_eq_zero_lem_198 := (d2 s hs' q witt_subspace_eq_lem_336.1).2 ⟨p, ((l.val_fld_546 g r _ p n1).2.1 q witt_subspace_eq_lem_336).2.1.ge (matrix_linear_mem_lem_1500 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩⟩, o), ⟨_, (hB (core_arithmetic_le_lem h_step_hyp_41478) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 q))).1⟩,
      ⟨_, (hB (core_arithmetic_le_lem h_step_hyp_41478) (zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 q))).2⟩), _, artin_galois_eq_lem_4184, matrix_linear_eq_lem_11610, ?_⟩
    rw [matrix_linear_eq_lem_266, e1]
    refine ⟨finrank_eq_lem_10.1, g2, ⟨⟨_, witt_subspace_mem_lem_272 hV a1 artin_galois_eq_lem_4184 matrix_linear_eq_lem_11610, matrix_linear_eq_lem_266⟩, finrank_eq_lem_10.2⟩, (artin_galois_eq_lem_6510 G b hg D g1 cl).2.2.trans a2, h_step_hyp_41478,
      core_arithmetic_le_lem_3474 s hs' q witt_subspace_eq_lem_336.1 ▸ ((matrix_linear_dvd_lem_14 G l d3 combinatorics_graph_eq_lem_3330).2.2 _ matrix_eq_zero_lem_198.1).2.1 matrix_eq_zero_lem_198, convex_measure_eventually_lem_94 ((matrix_linear_dvd_lem_14 G l d3 combinatorics_graph_eq_lem_3330).1 _ d1) (log_le_lem_14 WittSubspaceWeightNs10), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := polynomial_rings_mem_lem_578 G l (matrix_linear_eq_lem_3084 l g1) hT
    have f2 := matrix_linear_eq_lem_4446 G l (matrix_linear_eq_lem_3084 l g1) hT
    rw [inv_inv] at f2
    have linear_recurrence_eq_lem_228 := ((matrix_linear_dvd_lem_14 G l (matrix_linear_eq_lem_3084 l d3) (artin_galois_eq_lem_822 δ combinatorics_graph_eq_lem_3330)).2.2 _ h.1).2.1 h
    rw [← f2, ← core_arithmetic_le_lem_3474 s hs' _ f1, matrix_linear_eq_lem_4446 G l d3 (((l.val_fld_366 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at linear_recurrence_eq_lem_228
    obtain ⟨T', linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := (d2 s hs' _ f1).1 linear_recurrence_eq_lem_228
    exact ⟨_, witt_subspace_mem_lem_272 cl (polynomial_rings_le_lem_1056 T' linear_recurrence_eq_lem_836.1 linear_recurrence_eq_lem_360) f1 (matrix_linear_eq_lem_3008 ((D.sep _ f1 _ linear_recurrence_eq_lem_836.1).2 (artin_galois_mem_lem_1248 _ linear_recurrence_eq_lem_836))), f2⟩) h3
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 using t2
  obtain ⟨β, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := mvpoly_poly_lt_lem_14 G l X lv.1 hd D f2 cut (val_fld_2604 x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((matrix_linear_mem_lem_616 _ _ i).trans (by rw [matrix_linear_mem_lem_1776, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := matrix_linear_prop_of_mvpoly_poly_lem_66 G l cn core_arithmetic_le_lem_4034 scheme_eq_lem_284 (ha r 𝔲 D) linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (abelian_heights_le_lem_518 R m WittSubspaceWeightNs10)) (S := S'.image fun p => arithmeticAction x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 core_arithmetic_exists_lem_1208) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := core_arithmetic_exists_lem_182 p hp
        obtain ⟨a', a2, a3⟩ := matrix_linear_eq_lem_3008 (core_arithmetic_exists_lem_182 p' hp')
        rw [← matrix_linear_eq_lem_4446 G l (val_fld_2604 x.1.1) (witt_subspace_eq_lem_336 p' hp'), ← show _ = arithmeticAction _ (q p') from e, matrix_linear_eq_lem_4446 G l (val_fld_2604 x.1.1) (witt_subspace_eq_lem_336 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((idealSubmoduleDef r 𝔲 D V hV p (artin_galois_subset_lem_16 hV (h1 p (t1 hp)).1)).1 _ (witt_subspace_eq_lem_336 p hp) (core_arithmetic_exists_lem_182 p hp)).2 (((idealSubmoduleDef r 𝔲 D V hV _ (witt_subspace_eq_lem_336 p hp)).2
    _ (val_fld_2604 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (artin_galois_eq_lem_6510 G b hg D (val_fld_2604 x.1.1) hV).1 core_arithmetic_eq_lem_20322 (e ▸ matrix_linear_ne_zero_lem_334 p hp) wittMvpolyPolyDef_84 u4 h_lt_hyp_1872))⟩

end OptimalSubvarieties.MatrixLinearNs1036
