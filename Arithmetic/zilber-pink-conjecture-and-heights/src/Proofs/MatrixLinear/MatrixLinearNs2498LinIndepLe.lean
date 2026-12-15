import Proofs.ArtinGalois.ArtinGaloisNs2884ArtinGaloisEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2498
open Matrix Finset CoreArithmeticNs1486 CoreArithmeticNs3164 CoreArithmeticNs3380 ArtinGaloisNs2884 PureShimura.L
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)

theorem lin_indep_le_of_finrank_submodule_lem {ι : Type} (S : Finset ι) (r : ι → ι → Prop) (IsMatrixSumEqPred2 : ∀ a b, r a b → r b a) {Δ : ℕ}
    (h : ∀ b ∈ S, ∀ T ⊆ S, (∀ a ∈ T, r a b) → T.card ≤ Δ) :
    ∃ T ⊆ S, S.card ≤ T.card * (Δ + 1) ∧ ∀ a ∈ T, ∀ b ∈ T, r a b → a = b := by
  classical
  obtain ⟨T, m, k⟩ := exists_max_image (S.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, r a b → a = b) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at m k
  obtain ⟨m, i⟩ := m
  refine ⟨T, m, (card_le_card fun a ha => by_contra fun d => ?_).trans (card_biUnion_le_card_mul T
    (fun b => insert b (S.filter (r · b))) _ fun b hb => (card_insert_le _ _).trans (Nat.succ_le_succ
      (h b (m hb) _ (filter_subset _ _) fun a m => (mem_filter.1 m).2))), i⟩
  simp only [mem_biUnion, mem_insert, mem_filter, ha, true_and, not_exists, not_and, not_or] at d
  have := k (insert a T) ⟨insert_subset ha m, by
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun _ => trivial, fun b m p => ((d b m).2 p).elim⟩, fun b m => ⟨fun p => ((d b m).2 (IsMatrixSumEqPred2 _ _ p)).elim, i b m⟩⟩⟩
  rw [card_insert_of_notMem fun m => (d a m).1 rfl] at this
  omega
theorem witt_subspace_eq_of_matrix_lem_78 (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := Nat.divisors_mul a b ▸ card_mul_le
theorem matrix_linear_eq_of_matrix_lem_776 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : IsPolynomialRingsEqPred490 c ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 _ _)).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_eq_lem_7718 {n : ℕ} (g : MatrixLinearNs1452 n) (y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 g.1 (coreArithmeticDef_224 g⁻¹.1 y) = y := by
  rw [← matrix_linear_eq_of_matrix_lem_776, g.mul_inv]; exact (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem matrix_linear_eq_lem_8148 {n : ℕ} (γ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 (submoduleZmodDef_2 γ).1 y = arithmeticAction γ y := congrArg (· *ᵥ y) (ext fun _ _ => Rat.cast_intCast _)
theorem matrix_linear_eq_lem_8252 {D : PolynomialRingsNs280} {g : MatrixLinearNs1452 D.n} (h : g ∈ G D.L ℚ) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D (coreArithmeticDef_224 g.1 y) (coreArithmeticDef_224 g.1 v) = euclid_norm_eq_lem_8 D y v := by
  have i : submoduleMatrixMatrixDef_2 g.1 * submoduleMatrixMatrixDef_2 g⁻¹.1 = 1 := by rw [← matrix_eq_lem_2850, g.mul_inv, matrix_eq_lem_870]
  have k : MatrixLinearNs2814 D.L (submoduleMatrixMatrixDef_2 g.1) := fun a => (submodule_iff_lem_198 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 g.1) ∘ₗ matrixDef_478 D.L ℝ)
    (LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 g.1) ∘ₗ matrixDef_478 D.L ℝ ∘ₗ (submoduleMatrixMatrixDef_2 g.1).mulVecLin))).2 (fun b _ => by
      change submoduleMatrixMatrixDef_2 g.1 * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 b) = ad D.L ℝ (submoduleMatrixMatrixDef_2 g.1 *ᵥ matrix_linear_prop_of_prime_lem_26 b) * submoduleMatrixMatrixDef_2 g.1
      rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, show MatrixLinearNs2814 D.L g.1 from h.1.1]) matrix_linear_mem_lem_2534
  change (submoduleMatrixMatrixDef_2 g.1 *ᵥ v) ⬝ᵥ -(_ * matrixDef_210 D.L (submoduleMatrixMatrixDef_2 g.1 *ᵥ y)) *ᵥ submoduleMatrixMatrixDef_2 g.1 *ᵥ v = v ⬝ᵥ -(_ * matrixDef_210 D.L y) *ᵥ v
  rw [k.matrixDef_210 i, mulVec_mulVec, neg_mul, mul_assoc, mul_assoc, mul_eq_one_comm.1 i, mul_one, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, k.matrix_linear_mem_lem_2370 i]
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
theorem matrix_linear_mem_lem_2334 {d : MatrixLinearNs1452 κ.D₁.n} (h : polynomial_rings_eq_of_matrix_lem_166 d.1 * κ.b.J * i.e = κ.b.J * i.e) (l : CoreArithmeticInjNs2) : (convexMeasureDef_662 l d).1 * κ.g.e l = κ.g.e l := by
  by_cases m : l ∈ τ.𝓛
  swap
  · rw [(κ.off l m).2.2.1, mul_zero]
  obtain ⟨-, -, -, e, -, -, abs_exists_lem_148⟩ := κ.on l m
  refine e ▸ Matrix.map_injective (τ.v l).κ.injective (Matrix.map_mul.trans ?_)
  rw [show (convexMeasureDef_662 l d).1.map (τ.v l).κ = polynomial_rings_eq_of_matrix_lem_166 d.1 from ext fun _ _ => map_ratCast (τ.v l).κ _]
  change _ = (κ.d l m).e.map _
  rw [matrix_sum_mem_lem_24 κ.b ((κ.d l m).e.map _), Matrix.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases o : ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ
  · obtain ⟨ρ, supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩ := o
    rw [show κ.b.J'.map σ = κ.b.J'.map ρ from ext fun x y => complex_analytic_eq_lem_432 _ (κ.b.rat.2.1 x y), show κ.b.J.map σ = κ.b.J.map ρ from
      ext fun x y => complex_analytic_eq_lem_432 _ (κ.b.rat.1 x y), show (κ.d l m).e.map (τ.v l).κ = ((κ.d l m).e.map (τ.v l).κ).map ρ from
      ext fun _ _ => (supp_coeff_eq_lem_16 _).symm, ← matrix_eq_lem_348 d.1 ρ, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, abs_exists_lem_148.on.2.1,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  · rw [← (κ.d l m).cut.2.2.1, Matrix.map_mul, ← Matrix.mul_assoc (κ.b.J'.map σ), (abs_exists_lem_148.off σ o).1, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
theorem core_arithmetic_eq_lem_134 (card_eq_lem_106 : IsCoprimeNormIffPred) (ex : IsMatrixExistsPred210) {g : CoreArithmeticNs1920 D.n ℚ} {P : ℕ} (h : D.Hom D g) (d : CoreArithmeticNs3878 P g) (e : PolynomialRingsNs1684.Eqv (i.p * i.p') (κ.M ^ 3) g 1)
    (p : ∀ l : CoreArithmeticInjNs2, l.1 ∣ P → l.1 ∣ i.p * i.p') : ∃ g₁ ∈ Q κ.D₁, g₁.1 * matrixMatrixDef_208 ℚ κ.b.ι = matrixMatrixDef_208 ℚ κ.b.ι * g ∧ ∀ l : CoreArithmeticInjNs2,
      AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖(P : ℚ_[l])‖⁻¹ (convexMeasureDef_662 l g₁) ∧ (¬ l.1 ∣ i.p * i.p' → convexMeasureDef_662 l g₁ ∈ IsMvpolyPolyTotDegEqZeroPred2 κ.D₁.L (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖) := by
  obtain ⟨j, A, e⟩ := e
  obtain ⟨k, hk⟩ := κ.g.pos.2.2.1.trans (dvd_pow_self κ.M three_ne_zero)
  obtain ⟨g, matrixDetDef_12, rfl⟩ := (card_eq_lem_106 D).2.2 _ g h s.hy.2.2.2.2.2.1 ⟨j, (k : ℤ) • A, by
    rw [e, hk, Nat.cast_mul, mul_smul]; congr 1; ext; simp only [PolynomialRingsNs1684.matrixMatrixDef_106, map_apply, Matrix.smul_apply]; simp⟩
  obtain ⟨g₁, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_eq_lem_494 κ.b card_eq_lem_106 ex s.det_le_lem_16.1.fa.2.2.1 matrixDetDef_12
  refine ⟨g₁, g1, g2, fun l => ?_⟩
  have b := ((card_eq_lem_106 D).2.1 P g d.1).1.2 d l
  replace b : AbelianHeightsNs314 (polynomialRingsDef_1212 l) _ (convexMeasureDef_662 l g₁) := ⟨(coreArithmeticDef_2204 l).1 ▸ matrix_le_lem_146 _ b.1 (by positivity), (coreArithmeticDef_2204 l).2 ▸ matrix_le_lem_146 _ b.2 (by positivity)⟩
  have n1 : ∀ N : ℕ, ¬ l.1 ∣ N → ‖(N : ℚ_[l])‖ = 1 := fun N h => by
    rw [norm_integral_eq_of_measurable_lem l (N := N) (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)), Nat.factorization_eq_zero_of_not_dvd h, pow_zero, inv_one]
  refine ⟨b, fun o => (core_arithmetic_iff_lem_560 (norm_nonneg _)).2 ⟨((card_eq_lem_106 _).1 _ g1.1).1 l, by rwa [n1 P (mt (p l) o), inv_one] at b, ?_⟩⟩
  have : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ ((convexMeasureDef_662 l g).1 - 1) := fun x y => by
    have := congrArg (fun a : ℚ => ‖(a : ℚ_[l])‖) (congrFun₂ e x y)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, n1 _ o, one_pow,
      one_mul, PolynomialRingsNs1684.matrixMatrixDef_106, map_apply, Rat.cast_intCast] at this
    change ‖((convexMeasureDef_662 l g).1 - 1) x y‖ ≤ _
    refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)))
    rw [Matrix.sub_apply, Matrix.sub_apply, Rat.cast_sub, one_apply, one_apply, apply_ite (Rat.cast : ℚ → ℚ_[l]), Rat.cast_one,
      Rat.cast_zero]
    rfl
  have matrix_linear_le_lem_2040 : κ.b.ext ℚ_[l] 1 = 1 := by
    have := schemes_curves_eq_lem_18 κ.b (Int.castRingHom ℚ_[l]) 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), show κ.b.ext ℤ 1 = 1 from (sum_congr rfl fun _ _ => by
      rw [Matrix.mul_one]; rfl).trans κ.b.one.1,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  rw [(coreArithmeticDef_2204 l).1, ← matrix_linear_le_lem_2040, MatrixLinearNs2072.ext, MatrixLinearNs2072.ext, ← sum_sub_distrib]
  simpa only [MatrixLinearNs2072.ext, Matrix.mul_sub, Matrix.sub_mul] using matrix_le_lem_146 κ.b this (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem mvpoly_poly_ideal_mem_lem_2 (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) (artin_galois_le_lem_2234 : MatrixLinearNs1958) (sc : CurveReduction) (coreArithmeticDef_2634 : IsAnalyticExpEventuallyPred) (card_eq_lem_106 : IsCoprimeNormIffPred) (ex : IsMatrixExistsPred210) (tac_step_26 : MatrixLinearStruct202) : IsMatrixLinearEventuallyPred32 := by
  intro c c₁
  obtain ⟨a₁, polynomialRingsDef_692⟩ := polynomialRingsDef_692 c c₁
  obtain ⟨a₂, artin_galois_le_lem_2234⟩ := artin_galois_le_lem_2234 c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, coreArithmeticDef_2634⟩ := coreArithmeticDef_2634 (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨matrixLinearDef_800, polynomialRingsDef_692⟩ := polynomialRingsDef_692 C C' (by omega)
  obtain ⟨coreArithmeticDef_352, artin_galois_le_lem_2234⟩ := artin_galois_le_lem_2234 C C' (by omega)
  obtain ⟨IsNormNormLePred, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  refine ⟨(e₁ + cm + 1) * matrixLinearDef_800 + (e₁ * IsNormNormLePred + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * coreArithmeticDef_352 + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, matrix_linear_le_lem_238⟩ matrix_linear_mem_of_mvpoly_poly_lem_134 IsConvexMeasureExistsPred82 hr g hg => ?_⟩
  replace polynomialRingsDef_692 := polynomialRingsDef_692 D D' i q s τ q₁ κ hf
  replace coreArithmeticDef_2634 := coreArithmeticDef_2634 κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_step_hyp_18796, -, -, -, ⟨MatrixLinearNs996, -⟩, -⟩ := s.hy
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have M0 := κ.g.pos.2.1
  have PolynomialRingsNs1206 : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have MatrixLinearNs1474 : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_step_hyp_18796.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ PolynomialRingsNs1206.ne').trans (by omega))
      ((Nat.pow_log_le_self _ PolynomialRingsNs1206.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ matrix_linear_le_lem_944 MatrixLinearNs1474 b₁ b₂
  choose g₁ g1 g2 coreArithmeticDef_2204 using fun a : MatrixLinearNs1452 κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * matrixMatrixDef_208 ℚ κ.b.ι)
    core_arithmetic_eq_lem_134 κ card_eq_lem_106 ex h (core_arithmetic_eq_lem_25104 d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_step_hyp_18796.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : MatrixLinearNs1452 κ.D₁.n → matrixLinearDef_768 κ.D₁.n → MatrixLinearNs1452 κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * submoduleZmodDef_2 γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((card_eq_lem_106 κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have mvpolyPolyDef_588 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : CoreArithmeticInjNs2, AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (convexMeasureDef_662 l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact norm_le_lem_362 (norm_le_lem_362 ⟨(coreArithmeticDef_2204 a l).1.2, (coreArithmeticDef_2204 a l).1.1⟩ (((card_eq_lem_106 _).2.1 _ a M0).1.2 ((tac_step_26 _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_sum_hyp_330 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : CoreArithmeticInjNs2, ¬ l.1 ∣ i.p * i.p' → (convexMeasureDef_662 l a)⁻¹ * convexMeasureDef_662 l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem core_arithmetic_le_lem_5742) (witt_subspace_le_lem_306 κ.g l x1 (inv_mem ((coreArithmeticDef_2204 a l).2 o)))) core_arithmetic_le_lem_5742)
      (show convexMeasureDef_662 l (submoduleZmodDef_2 γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have h_le_hyp_7062 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.SchemesCurvesNs116 (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨mvpolyPolyDef_588 a m γ k, by positivity, fun l => ⟨fun o =>
    artin_galois_le_lem_50 (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, norm_integral_eq_of_measurable_lem l M0, Nat.cast_pow, norm_pow, norm_integral_eq_of_measurable_lem l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (sum_le_lem_8 l).le (coprime_le_lem_2 κ o)) (by positivity)), fun o =>
    let ⟨x, x1, core_arithmetic_le_lem_5742⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem core_arithmetic_le_lem_5742 (h_sum_hyp_330 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have matrix_linear_le_lem_2040 := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.ArtinGaloisNs1868 (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => polynomialRingsDef_692 _ cm _ _ (h_le_hyp_7062 a m γ k) (h_le_hyp_7062 a' m' 1 matrix_linear_le_lem_2040) h (((artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 MatrixLinearNs1474 b₃ (core_arithmetic_le_lem_1066 MatrixLinearNs1474 cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt matrix_linear_mem_of_mvpoly_poly_lem_134)
  have coreArithmeticDef_942 : κ.x' ∈ κ.D₁.X := κ.b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((card_eq_lem_106 _).1 a m.1).2.1.1 m).2.2
  have matrix_linear_le_lem_2338 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * euclid_norm_eq_lem_8 _ (coreArithmeticDef_224 (A a 1)⁻¹.1 κ.x') (arithmeticAction γ (coreArithmeticDef_224 (A a' 1)⁻¹.1 κ.x') - coreArithmeticDef_224 (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (coreArithmeticDef_2634 _ coreArithmeticDef_942 _ (hom _ (mul_mem (mvpolyPolyDef_588 a m γ k) (inv_mem (mvpolyPolyDef_588 a' m' 1 matrix_linear_le_lem_2040))))).1 (by
      have := (matrix_linear_le_lem_2338 1 _ ((Nat.one_le_pow _ _ (by omega)).trans IsConvexMeasureExistsPred82) h).le
      rwa [← matrix_linear_eq_lem_8252 (mvpolyPolyDef_588 a m 1 matrix_linear_le_lem_2040).1, matrix_linear_eq_lem_7718, Nat.cast_one, one_mul, show coreArithmeticDef_224 _ (_ - _) = coreArithmeticDef_224 _ _ - coreArithmeticDef_224 _ _ from mulVec_sub _ _ _,
        matrix_linear_eq_lem_7718, ← matrix_linear_eq_lem_8148, ← matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776, ← Units.val_mul, ← Units.val_mul, show A a 1 * submoduleZmodDef_2 γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := lin_indep_le_of_finrank_submodule_lem R' (fun a a' => ∃ γ ∈ κ.g.Γ, mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], mvpoly_poly_lin_indep_le_lem, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ coreArithmeticDef_352) fun a' m' T submoduleDef_244 h => by
    choose! γ h_mem_hyp_2934 h_step_hyp_49720 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((artin_galois_le_lem_2234 D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => polynomial_rings_eq_of_matrix_lem_166 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (mvpolyPolyDef_588 a (submoduleDef_244 m) _ (h_mem_hyp_2934 a m))
        (inv_mem (mvpolyPolyDef_588 a' m' 1 matrix_linear_le_lem_2040)), ((card_eq_lem_106 _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (submoduleDef_244 m) a' m' _ (h_mem_hyp_2934 a m) (h_step_hyp_49720 a m), rfl⟩)
      fun a m b k e => matrix_linear_le_lem_238 a (submoduleDef_244 m) b (submoduleDef_244 k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact norm_le_lem_362 (Ab a (submoduleDef_244 m) _ (h_mem_hyp_2934 a m) l) ⟨(Ab a' m' 1 matrix_linear_le_lem_2040 l).2, (Ab a' m' 1 matrix_linear_le_lem_2040 l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨convexMeasureDef_662 l (A b (γ b) * (A a (γ a))⁻¹), ((card_eq_lem_106 _).1 _ (mul_mem (mvpolyPolyDef_588 b (submoduleDef_244 k) _ (h_mem_hyp_2934 b k)) (inv_mem (mvpolyPolyDef_588 a (submoduleDef_244 m) _ (h_mem_hyp_2934 a m)))).1).1 l,
      matrix_linear_mem_lem_2334 κ ?_ l, (κ.g.lo l).core_arithmetic_eq_of_matrix_lem_476.1 (by
        simpa [mul_assoc] using mul_mem (h_sum_hyp_330 b (submoduleDef_244 k) _ (h_mem_hyp_2934 b k) l o) (inv_mem (h_sum_hyp_330 a (submoduleDef_244 m) _ (h_mem_hyp_2934 a m) l o)))⟩
    have := congrArg (polynomial_rings_eq_of_matrix_lem_166 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← matrix_eq_lem_2202, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrix_sum_mem_lem_12, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    matrix_linear_le_lem_2088 a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => coreArithmeticDef_224 (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (mvpolyPolyDef_588 a (t1 m) 1 matrix_linear_le_lem_2040))).2 _ coreArithmeticDef_942,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_776, ← Units.val_mul, hA]; simp [MatrixLinearNs2634.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 matrix_linear_le_lem_2040 (by
      rw [show coreArithmeticDef_224 (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [arithmeticAction, euclid_norm_eq_lem_8])]
    have MatrixLinearNs2180 : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 MatrixLinearNs996.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) MatrixLinearNs2180
    have core_arithmetic_eq_lem_20322 := MatrixLinearNs1474.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((matrix_linear_le_lem_944 core_arithmetic_eq_lem_20322 (artin_galois_le_of_nat_deg_lem (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have val_iff_lem_160 := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (ideal_prod_mem_of_prime_spectrum_lem_4 _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := witt_subspace_eq_of_matrix_lem_78 i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul core_arithmetic_eq_lem_20322 ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul val_iff_lem_160 val_iff_lem_160).trans (dvd_of_eq (by ring))))).trans ((witt_subspace_eq_of_matrix_lem_78 _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (artin_galois_le_of_nat_deg_lem (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((witt_subspace_eq_of_matrix_lem_78 _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := mvpolyPolyDef_588 a (t1 m) 1 matrix_linear_le_lem_2040
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238⟩ := (coreArithmeticDef_2634 (coreArithmeticDef_224 (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ coreArithmeticDef_942) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ IsNormNormLePred) ⟨γ, k.1, rfl⟩ (by
    rw [matrix_linear_eq_lem_8148]
    exact_mod_cast matrix_linear_le_lem_2338 _ _ (((artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 MatrixLinearNs1474 (matrix_linear_le_lem_944 MatrixLinearNs1474 (artin_galois_le_of_nat_deg_lem b₃ IsNormNormLePred) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.complexAnalyticDef_134.2.2.2.1)).trans b₁)) (MatrixLinearNs1474.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans IsConvexMeasureExistsPred82) h)
  have ae := MatrixLinearNs2814.matrix_linear_eq_lem_11628 (show MatrixLinearNs2814 κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (submoduleDef_248 v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (matrix_linear_le_lem_1238 (sc D D' i q s τ q₁ κ _ _ v _
    (h_le_hyp_7062 a (t1 m) 1 matrix_linear_le_lem_2040) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← matrix_linear_eq_lem_8252 aQ.1, matrix_linear_eq_lem_7718] at v3
      rw [← matrix_eq_lem_1592]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.ArtinGaloisNs1868 ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [polynomial_rings_eq_of_matrix_lem_166])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * submoduleZmodDef_2 γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * submoduleZmodDef_2 γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show polynomial_rings_eq_of_matrix_lem_166 (_ + _) = polynomial_rings_eq_of_matrix_lem_166 _ + polynomial_rings_eq_of_matrix_lem_166 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show polynomial_rings_eq_of_matrix_lem_166 (z • _) = (z : ℂ) • polynomial_rings_eq_of_matrix_lem_166 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]

end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2498
