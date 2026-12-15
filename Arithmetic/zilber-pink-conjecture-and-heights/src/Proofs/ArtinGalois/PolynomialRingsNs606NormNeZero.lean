import Mathlib
import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixLinearEq
import Proofs.LinearRecurrence.PolynomialRingsNs606LinearRecurrenceStruct

set_option autoImplicit false

namespace PureShimura.PolynomialRingsNs606
open Matrix
variable (S : WittSubspaceNs1120)

theorem norm_ne_zero_lem_58 {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem artin_galois_ne_zero_lem_488 {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := h_step_hyp_54506 h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem artin_galois_exists_lem_936 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540) (D : PolynomialRingsNs280) :
    ∃ (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).ArtinGaloisNs846 k y ∧ (S.C D).PolynomialRingsNs56 k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.ConvexMeasureNs1540 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, PureShimura.L.matrix_linear_mem_lem_2534⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.CombinatoricsGraphNs366 y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (PureShimura.MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have polynomial_rings_dvd_lem_62 : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with h_step_hyp_26526
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact polynomial_rings_dvd_lem_62.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have core_arithmetic_prop_lem_2620 : (S.C D).ArtinGaloisNs846 (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, core_arithmetic_prop_lem_2620, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => artin_galois_ne_zero_lem_488 (alg i j)
  set d0 : ℤ := ∏ i, d i with core_arithmetic_exists_lem_828
  have h_ne_zero_hyp_1124 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have integrable_prop_of_cont_compact_lem : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, core_arithmetic_exists_lem_828, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => norm_ne_zero_lem_58 ((integrable_prop_of_cont_compact_lem i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), core_arithmetic_prop_lem_2620, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 h_ne_zero_hyp_1124) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), integrable_prop_of_cont_compact_lem i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def IsAbsIffPred20 : Prop := ∀ D : PolynomialRingsNs280, CoreArithmeticNs3740.ArtinGaloisNs72 D → ∃ b : ℕ, ∀ (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) (N : ℕ), D.Hom D δ → PolynomialRingsNs1684.CoreArithmeticNs3878 N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.coreArithmeticDef_224 δ y = y ↔ y = x) →
    ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, E.MatrixLinearNs946 D ⊤ t x ∧ |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem submodule_eq_lem_438 (D : PolynomialRingsNs280) : D.cen ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem artin_galois_eq_lem_5512 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540) (core_arithmetic_eq_lem_13896 : IsAbsIffPred20) : IsMatrixLinearEqPred1750 S := by
  intro core_arithmetic_prop_lem_1102 D cr
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_1102 D cr
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_13896 D cr
  obtain ⟨y, k, η, core_arithmetic_prop_lem_2620, hh⟩ := artin_galois_exists_lem_936 S artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) core_arithmetic_prop_lem_2620 hh ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 core_arithmetic_prop_lem_2620.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [submoduleDef_248]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [submodule_eq_lem_438]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [submodule_eq_lem_438]; exact PureShimura.L.matrix_linear_mem_lem_2534⟩ (by rw [submodule_eq_lem_438]; exact hp) ht
  obtain ⟨k', -, hfin, h_le_hyp_178, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_log_le_hyp_1170 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_log_le_hyp_1170 c
  refine ⟨k', h_le_hyp_178, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section core_arithmetic_eq_lem_13896
variable {D : PolynomialRingsNs280}

def IsArtinGaloisIffPred4 (δ : CoreArithmeticNs1920 D.n ℚ) : MatrixLinearNs1520 D.n := LinearMap.ker (δ - 1).mulVecLin

theorem matrix_iff_lem_94 {δ : CoreArithmeticNs1920 D.n ℚ} {v : IsPolynomialRingsEqPred490 D.n ℚ} : v ∈ IsArtinGaloisIffPred4 δ ↔ δ *ᵥ v = v := by
  simp [IsArtinGaloisIffPred4, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem artin_galois_iff_lem_144 {δ : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) ↔ W.coreArithmeticDef_224 δ y = y := by
  constructor
  · intro h
    have hle : matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) ≤ LinearMap.eqLocus (PolynomialRingsNs1684.submoduleMatrixMatrixDef_2 δ).mulVecLin LinearMap.id := PureShimura.L.submodule_iff_lem_198.2 fun v core_arithmetic_eq_lem_15176 => by
      show PolynomialRingsNs1684.submoduleMatrixMatrixDef_2 δ *ᵥ matrix_linear_prop_of_prime_lem_26 v = matrix_linear_prop_of_prime_lem_26 v
      have e : PolynomialRingsNs1684.submoduleMatrixMatrixDef_2 δ *ᵥ matrix_linear_prop_of_prime_lem_26 v = matrix_linear_prop_of_prime_lem_26 (δ *ᵥ v) := by
        funext i
        simp [PolynomialRingsNs1684.submoduleMatrixMatrixDef_2, matrix_linear_prop_of_prime_lem_26, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, matrix_iff_lem_94.1 core_arithmetic_eq_lem_15176]
    exact hle h
  · intro h
    refine PureShimura.L.matrix_linear_iff_lem_1258.2 fun φ => matrix_iff_lem_94.2 ?_
    rw [← PureShimura.L.matrix_iff_lem_134]
    exact congrArg (φ ∘ ·) h

theorem mvpoly_poly_ne_zero_lem_68 : matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 := funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]

theorem artin_galois_prop_of_mvpoly_poly_lem_354 (δ : CoreArithmeticNs1920 D.n ℚ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (hxp : x ∈ matrix_linear_nonempty_lem_12 D.L) (hxV : x ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ)) (j₀ : ℕ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < j₀, ∀ a ∈ IsArtinGaloisIffPred4 δ, MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L j) = 0) (t : IsPolynomialRingsEqPred490 D.n ℤ)
    (htV : E.MatrixLinearNs946 D (IsArtinGaloisIffPred4 δ) t x) (hP : MvPolynomial.eval (submoduleDef_248 t) (mvpolyPolyCoeffDef_44 D.L j₀) ≠ 0) : E.MatrixLinearNs946 D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have h_eq_zero_hyp_126 : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := htV.2 _ htV.1 (PureShimura.L.matrix_linear_eq_zero_lem_986 _)
  have htx : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) *ᵥ x = 0 := by rw [PureShimura.L.matrix_eq_lem_1910, h_eq_zero_hyp_126, neg_zero]
  have h_norm_le_hyp_128 : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) := PureShimura.WittSubspaceNs26.matrix_linear_iff_lem_1258 htV.1
  have h_step_hyp_40776 : ∀ j : ℕ, (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))).charpoly.coeff j = ((ad D.L ℚ (submoduleDef_248 t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) = (ad D.L ℚ (submoduleDef_248 t)).map (Rat.castHom ℝ) :=
      (linear_recurrence_eq_lem_586 D.L (Rat.castHom ℝ) (submoduleDef_248 t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (submoduleDef_248 t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← mvpoly_poly_coeff_eq_lem_16]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a b : ℝ, (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [h_step_hyp_40776]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← mvpoly_poly_coeff_eq_lem_16]
    exact mvpoly_poly_eq_zero_lem_280 _ _ (fun a' ha' => polynomial_rings_le_of_mvpoly_poly_lem_152 j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h_norm_le_hyp_128) (Submodule.smul_mem _ _ hxV))
  refine linear_recurrence_eq_zero_lem_44 D.L (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) x htx hxp.1 artin_galois_exists_of_submodule_matrix_lem (matrix_linear_prop_of_prime_lem_26 a) ?_
  rw [PureShimura.L.matrix_eq_lem_1910, PureShimura.WittSubspaceNs26.matrix_eq_lem_2154, ← PureShimura.WittSubspaceNs26.matrix_eq_lem_522, ha, mvpoly_poly_ne_zero_lem_68, neg_zero]

noncomputable def mvpolyPolyTotDegDef_2 (D : PolynomialRingsNs280) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (mvpolyPolyCoeffDef_44 D.L j).totalDegree

theorem mvpoly_poly_abs_ne_zero_lem_12 (D : PolynomialRingsNs280) (a : IsPolynomialRingsEqPred490 D.n ℚ) : MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L D.n) = MvPolynomial.aeval a (mvpolyPolyCoeffDef_44 D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [mvpoly_poly_coeff_eq_lem_16]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem abs_le_lem_1252 (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.coreArithmeticDef_224 δ y = y ↔ y = x) → MatrixLinearNs806.MatrixLinearNs1724 (IsArtinGaloisIffPred4 δ) B →
      ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, E.MatrixLinearNs946 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + mvpolyPolyTotDegDef_2 D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072.abs_exists_lem_410 D
  refine ⟨c, fun x δ B hδ hx hfix h_step_hyp_18592 => ?_⟩
  have hxV : x ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) := artin_galois_iff_lem_144.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ IsArtinGaloisIffPred4 δ, MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvpoly_poly_abs_ne_zero_lem_12 D 0⟩
  have prop_fld_236 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvpoly_poly_abs_ne_zero_lem_12 D 0⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < Nat.find ex, ∀ a ∈ IsArtinGaloisIffPred4 δ, MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L j) = 0 := by
    intro j hj a ha
    by_contra coeff_ne_zero_of_val_lem
    exact Nat.find_min ex hj ⟨a, ha, coeff_ne_zero_of_val_lem⟩
  have hsub : D.Sub (IsArtinGaloisIffPred4 δ) := fun u hu u' hu' => matrix_iff_lem_94.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, matrix_iff_lem_94.1 hu, matrix_iff_lem_94.1 hu'])
  have h_step_hyp_32212 : D.ArtinGaloisNs1668 (IsArtinGaloisIffPred4 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ), ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hy
        rw [PureShimura.WittSubspaceNs26.matrix_eq_lem_2154, ← PureShimura.WittSubspaceNs26.matrix_eq_lem_522]
        exact PureShimura.WittSubspaceNs26.matrix_linear_iff_lem_1258 (hsub v core_arithmetic_eq_lem_15176 u hu)
      | zero => simp [PureShimura.L.sum_eq_zero_lem_176]
      | add y z _ _ hy hz =>
        rw [PureShimura.L.matrix_linear_eq_lem_7480, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvpolyPolyCoeffDef_44 D.L (Nat.find ex)).totalDegree ≤ mvpolyPolyTotDegDef_2 D :=
    Finset.single_le_sum (f := fun j => (mvpolyPolyCoeffDef_44 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_step_hyp_54050, h_step_hyp_29500, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hc (IsArtinGaloisIffPred4 δ) x B (mvpolyPolyTotDegDef_2 D) _ h_step_hyp_32212 h_step_hyp_18592 hκ prop_fld_236
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (artin_galois_iff_lem_144.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, artin_galois_prop_of_mvpoly_poly_lem_354 δ x' (connectedComponentIn_subset _ _ hx) hxV _ polynomial_rings_le_of_mvpoly_poly_lem_152 t h_step_hyp_54050 h_step_hyp_29500, supp_coeff_le_of_mvpoly_poly_lem_80⟩
end core_arithmetic_eq_lem_13896

end PureShimura.PolynomialRingsNs606
