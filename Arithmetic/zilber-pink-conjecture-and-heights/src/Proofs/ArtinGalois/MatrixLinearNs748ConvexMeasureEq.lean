import Proofs.MatrixLinear.MatrixLinearNs748MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 IsMatrixExistsPred38)
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem convex_measure_eq_lem_46 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : core_arithmetic_le_lem_36 τ x y = SchemesCurvesNs116 (-J (Fin g) ℤ) x (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) y := by
  rw [core_arithmetic_le_lem_36, SchemesCurvesNs116, add_comm, artinGaloisDef_26, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = CoreArithmeticNs4000.artin_galois_iff_lem_86 (-J (Fin g) ℤ) from rfl, map_neg, CoreArithmeticNs4000.abs_lt_lem_494,
    neg_mulVec, dotProduct_neg, MatrixLinearNs790.complexAnalyticDef_42, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem convex_measure_prop_of_coprime_lem (M : ℕ) (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : convex_measure_eq_lem_120 M τ y = core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M y := funext fun c => by
  rw [convex_measure_eq_lem_120, convex_measure_eq_lem_46, core_arithmetic_eq_lem_154]
  congr 1

abbrev IsCoreArithmeticEqPred {R : Type} (x : artinGaloisDef_1040 g → R) (b n : Fin r → R) : artinGaloisDef_1040 (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (matrix_linear_eq_lem_9940 g r).symm

theorem combinatorics_graph_iff_lem_50 (x x' : artinGaloisDef_1040 g → ℤ) (b n b' n' : Fin r → ℤ) :
    IsCoreArithmeticEqPred x b n ⬝ᵥ J _ ℤ *ᵥ IsCoreArithmeticEqPred x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : artinGaloisDef_1040 G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [matrix_linear_eq_lem_9940, dotProduct, Fin.sum_univ_add]
  ring

theorem artin_galois_eq_lem_9462 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (N : ℕ) (n : Fin r → ℤ) (T : ArtinGaloisNs1088 (g + r)) (hT : T ∈ absDef_574 g r) (j : ℤ) (x : artinGaloisDef_1040 g → ℤ)
    (b : Fin r → ℤ) : (matrix_linear_ne_zero_lem_22 T fun i => ((IsCoreArithmeticEqPred x b (j • -n) i : ℤ) : ℚ) / N) =
      SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem N x) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T)) (((j : ℝ) / N) • polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        matrixLinearDef_1370 T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((mvpoly_poly_eq_lem_1986 g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((matrix_linear_eq_lem_9940 g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [convex_measure_eq_lem_46, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [matrix_linear_exists_lem, artinGaloisDef_98]
    ring
  · rw [← matrix_linear_eq_lem_6084, ← CoreArithmeticNs4000.artin_galois_eq_lem_10166, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem artin_galois_exists_lem_610 {U : AbelianHeightsNs14 (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ IsCoreArithmeticEqPred x b n = IsCoreArithmeticEqPred x' b' n :=
  ⟨fun i => (U *ᵥ IsCoreArithmeticEqPred x b n) (matrix_linear_eq_lem_9940 g r (.inl i)), fun i => (U *ᵥ IsCoreArithmeticEqPred x b n) (matrix_linear_eq_lem_9940 g r (.inr (.inl i))),
    funext ((matrix_linear_eq_lem_9940 g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [matrix_linear_eq_lem_9940]))))⟩

theorem abs_lt_lem_98 (U : AbelianHeightsNs14 (g + r) ℤ) (a i) : (artin_galois_mem_lem_1100 U *ᵥ a) i = (U *ᵥ IsCoreArithmeticEqPred a 0 0) (matrix_linear_eq_lem_9940 g r (.inl i)) := by
  rcases i with i | i <;> simp [artin_galois_mem_lem_1100, matrix_linear_eq_lem_9940, mulVec, dotProduct, Fin.sum_univ_add]

theorem artin_galois_eq_lem_972 (j : ℤ) (n : Fin r → ℤ) (x x' : artinGaloisDef_1040 g → ℤ) (b b') :
    IsCoreArithmeticEqPred (j • x' + x) (b + j • b') (j • -n) = IsCoreArithmeticEqPred x b 0 + j • IsCoreArithmeticEqPred x' b' (-n) :=
  funext ((matrix_linear_eq_lem_9940 g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem artin_galois_exists_lem_474 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {σ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mk : TensorLiouvilleStruct16 σ T T' u) {N : ℕ} (MatrixLinearNs996 : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem N a) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T)) (((j : ℝ) / N) • polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 n)) =
      s * SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem N (artin_galois_mem_lem_1100 (u (2 * N ^ 2)) *ᵥ a)) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T')) (((j : ℝ) / N) • (polynomial_rings_eq_lem_2610 T' *ᵥ artinGaloisDef_98 n + artinGaloisDef_98 c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := artin_galois_exists_lem_610 row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have IsMatrixSumEqPred2 := artin_galois_eq_lem_9462 (g := g) mvpoly_poly_eq_lem_1986 N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : artin_galois_mem_lem_1100 U *ᵥ a = x := funext fun i => (abs_lt_lem_98 U a i).trans (by simp [ha])
  have o := combinatorics_graph_iff_lem_50 (artin_galois_mem_lem_1100 U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, combinatorics_graph_iff_lem_50] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := artin_galois_eq_lem_972 (g := g) j n
  have := h (IsCoreArithmeticEqPred (j • 0 + a) (0 + j • 0) (j • -n))
  have z := artin_galois_eq_lem_9808 (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (core_arithmetic_eq_of_matrix_lem_796 (E := -J (Fin g) ℤ) (matrix_linear_exists_lem N (j • c)) (matrix_linear_exists_lem N (artin_galois_mem_lem_1100 U *ᵥ a)) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T')))
    (((j : ℝ) / N) • polynomial_rings_eq_lem_2610 T' *ᵥ artinGaloisDef_98 n)
  rw [SchemesCurvesNs116, ← artin_galois_lt_lem_932, MatrixLinearNs1854.matrix_linear_eq_lem_3244, Pi.smul_apply, smul_eq_mul, show artin_galois_mem_lem_1100 U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * IsCoreArithmeticEqPred a 0 0 ⬝ᵥ m *ᵥ IsCoreArithmeticEqPred 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [IsMatrixSumEqPred2 T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, IsMatrixSumEqPred2 T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _) (zpow_ne_zero _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _), mul_left_comm (ex _), ← mul_assoc (SchemesCurvesNs116 _ _ _ _), mul_comm (SchemesCurvesNs116 _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • artinGaloisDef_98 c = matrix_linear_exists_lem N (j • c) from funext fun i => by simp [matrix_linear_exists_lem, artinGaloisDef_98]; ring]

open IntermediateField in
theorem finrank_le_lem_88 (k : MatrixLinearNs1842.AlgClosureLoc10) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : MatrixLinearNs1842.AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := artin_galois_eq_lem_9808 h
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank core_arithmetic_eq_of_matrix_lem_184, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem submodule_mem_lem_292 : IsMatrixLinearEqPred1732 := by
  intro ⟨f, _, _, artin_galois_le_lem_818, _, b, galois_mem_lem_4⟩ g
  have d := matrix_linear_eq_lem_12394 f
  obtain ⟨M₀, p, h⟩ := matrix_linear_eq_lem_3854 (f.val_fld_4032 g 1 one_pos) (matrix_linear_exists_lem_712 f.val_fld_4032 f.val_fld_854 f.val_fld_3190 f.hL2 d g)
  refine ⟨M₀, p, fun M hM convexMeasureDef_96 => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (convexMeasureDef_96.pow two_ne_zero)
  obtain ⟨⟨val_fld_1812, -⟩, g1⟩ := h M hM convexMeasureDef_96
  obtain ⟨C, matrix_linear_lt_lem_352⟩ := T.matrix_linear_lt_lem_352 f.hL2 d (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finrank_le_lem_88 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := matrix_linear_lt_lem_352 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (artinGaloisDef_1512 · τ) MatrixLinearNs790.matrix_eq_lem_350).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le core_arithmetic_eq_lem_15176 σ hσ N MatrixLinearNs996 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (artin_galois_le_lem_818.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := galois_mem_lem_4.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N MatrixLinearNs996 n => artin_galois_exists_lem_474 b.2.1 mk (N := N) MatrixLinearNs996 n
  simp only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at H
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ val_fld_1812) τ hk.1
  have : ∀ j, ∃ l : artinGaloisDef_1040 g → ℤ, (polynomial_rings_eq_lem_2610 T')ᵀ j = vᵀ j + artinGaloisDef_98 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, v *ᵥ artinGaloisDef_98 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, artinGaloisDef_98, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (convex_measure_eq_lem_120 M τ (vᵀ j) a) = s * convex_measure_eq_lem_120 M τ ((polynomial_rings_eq_lem_2610 T')ᵀ j + artinGaloisDef_98 c) a := fun a => by
      obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 u1
      rw [convex_measure_prop_of_coprime_lem, convex_measure_prop_of_coprime_lem, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, h, artin_galois_eq_lem_6438 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, MatrixLinearNs790.zmodZmodDef, MatrixLinearNs790.zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (PolynomialRingsNs1186 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := MatrixLinearNs1124 ((polynomial_rings_eq_lem_2610 T')ᵀ j + artinGaloisDef_98 c) (vᵀ j) ⟨s * convex_measure_eq_lem_120 M τ (vᵀ j) a / σ (convex_measure_eq_lem_120 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (core_arithmetic_eq_lem_15176 j i a)
        rw [← convex_measure_prop_of_coprime_lem, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [artinGaloisDef_98]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N MatrixLinearNs996 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [OptimalSubvarieties.complexAnalyticDef_42, MatrixLinearNs790.complexAnalyticDef_42, ofReal_div, ofReal_ofNat] using (coreArithmeticDef_2204 f.val_fld_4048 f.val_fld_5780 d g σ τ u₀ N mk₀ MatrixLinearNs996).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, artinGaloisDef_98, show ∀ j, polynomial_rings_eq_lem_2610 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end OptimalSubvarieties.MatrixLinearNs748
