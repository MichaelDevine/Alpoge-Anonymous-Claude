import Proofs.MatrixLinear.GGenMatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem submodule_mem_lem_328 {Λ : Set (PlacedSiteTensor g ℤ)} {y : PlacedSiteTensor g ℤ} (h : y ∈ Λ) : submoduleDef_244 y ∈ submoduleDef_294 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem matrix_linear_mem_of_submodule_lem_68 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (PlacedSiteTensor g ℤ)} (f : PlacedSiteTensor g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (submoduleDef_244 y) ∈ U) : ∀ y ∈ submoduleDef_294 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem matrix_linear_mem_lem_2478 {Λ Λ' : Set (PlacedSiteTensor g ℤ)} {P Q : PlacedSiteTensor g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleDef_294 Λ, submoduleDef_244 P * y * submoduleDef_244 Q ∈ submoduleDef_294 Λ' :=
  matrix_linear_mem_of_submodule_lem_68 (LinearMap.mulRight ℝ (submoduleDef_244 Q) ∘ₗ LinearMap.mulLeft ℝ (submoduleDef_244 P)) _ fun y hy => by
    have := submodule_mem_lem_328 (h y hy)
    rwa [matrix_eq_lem_284, matrix_eq_lem_284] at this
theorem matrix_linear_eq_lem_6242 (y z : PlacedSiteTensor g ℤ) : ((matrixLinearDef_164 y z : ℤ) : ℝ) = matrixLinearDef_164 (submoduleDef_244 y) (submoduleDef_244 z) := by
  have matrix_eq_zero_lem_168 : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : submoduleDef_244 (CoreArithmeticNs3752 g ℤ) = CoreArithmeticNs3752 g ℝ := by ext p q; simp [submoduleDef_244, CoreArithmeticNs3752, kroneckerMap_apply, matrix_eq_zero_lem_168]
  have e : matrixLinearDef_164 (submoduleDef_244 y) (submoduleDef_244 z) = (submoduleDef_244 (y * CoreArithmeticNs3752 g ℤ * zᵀ * CoreArithmeticNs3752 g ℤ)).trace := by
    rw [matrix_eq_lem_284, matrix_eq_lem_284, matrix_eq_lem_284, hW]; rfl
  rw [e]; simp [matrixLinearDef_164, trace, submoduleDef_244]
theorem card_abs_le_of_matrix_lem_26 {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : AbelianHeightsNs314 b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem abelian_heights_eq_lem_200 : AbelianHeightsNs314 1 (CoreArithmeticNs3752 g ℝ) := by
  have h : AbelianHeightsNs314 1 (J (Fin g) ℝ) := by simpa using matrix_abs_eq_lem_60 (g := g) matrix_lt_lem_32
  exact artin_galois_le_lem_50 (matrix_iff_lem_122 h h) (by norm_num)

theorem matrix_linear_eq_lem_8946 : IsMatrixLinearEqPred1386 := fun polynomial_rings_prop_of_mvpoly_poly_lem_702 t2 matrix_linear_le_lem_2088 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  set P : ℕ := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hP
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, witt_subspace_eq_lem_336, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := matrix_linear_le_lem_2088 𝔩 τ N v hn hp
  let φ : Module.End ℝ (PlacedSiteTensor g ℝ) := LinearMap.mulRight ℝ (submoduleDef_244 v) - LinearMap.mulLeft ℝ (submoduleDef_244 v)
  have hφ : ∀ y, φ y = y * submoduleDef_244 v - submoduleDef_244 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (submoduleDef_244 y) = submoduleDef_244 (y * v - v * y) := fun y => by rw [core_arithmetic_eq_lem_23364, matrix_eq_lem_284, matrix_eq_lem_284, hφ]
  have cm : Commute (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) φ := by
    ext1 y
    rw [core_arithmetic_eq_lem_20202] at d0
    simp only [Module.End.mul_apply, core_arithmetic_eq_lem_20202, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleDef_294 (Set.range x) = Submodule.span ℝ (Set.range fun i => submoduleDef_244 (x i)) := by
    rw [submoduleDef_294, ← Set.range_comp]; rfl
  let CombinatoricsGraphNs1094 : Matrix (Fin n) (Fin n) ℤ := of fun i j => matrixLinearDef_164 (x i) (x j)
  let h_matrix_hyp_2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => matrixLinearDef_164 (x i * v - v * x i) (x j * v - v * x j)
  have := polynomial_rings_prop_of_mvpoly_poly_lem_702 _ (matrixLinearDef_486 (CoreArithmeticNs3752 g ℝ) (CoreArithmeticNs3752 g ℝ)) (matrixLinearDef_320 (artinGaloisDef_132 τ)) φ n (fun i => submoduleDef_244 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094) ((Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2)
    (fun u w => (witt_subspace_eq_lem_336 u w).trans ((matrix_linear_eq_of_matrix_lem_1168 (matrix_linear_eq_of_matrix_lem_1126 hH.inv.posSemidef) (matrix_linear_eq_of_matrix_lem_1126 hH.posSemidef) _ _).trans (witt_subspace_eq_lem_336 w u).symm))
    (fun u hu => (matrix_linear_lt_of_matrix_lem_10 hH.inv hH hu).trans_eq (witt_subspace_eq_lem_336 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := submodule_mem_lem_328 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [matrixLinearDef_320, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨matrix_linear_eq_lem_6242 _ _, by rw [hφ', hφ']; exact matrix_linear_eq_lem_6242 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact matrix_linear_mem_of_submodule_lem_68 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094).adjugate * (Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2).trace =
      ((CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := card_abs_le_of_matrix_lem_26 (norm_le_lem_362 (norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 (hx i)) abelian_heights_eq_lem_200) (matrix_eq_lem_958 (matrix_iff_lem_2.2 (hx j)))) abelian_heights_eq_lem_200)
      refine ((congrArg abs (matrix_linear_eq_lem_6242 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => matrix_eq_lem_2762 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_eq_lem_998 (hl i) _) _) _ p p

theorem matrix_linear_eq_lem_4674 (l1 : coefficientNorm) {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) (e : artinGaloisDef_132 τ * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * artinGaloisDef_132 τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add polynomial_rings_eq_lem_3516).isUnit.mul_left_cancel ?_))
  unfold matrixMatrixDef_250
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * mvpoly_poly_eq_lem_1986 - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem cont_abs_mem_lem_2 : IsMatrixLinearEqPred902 := fun l1 sqrtNormIntegralDef _ g => ⟨fun _ h _ h' => matrix_linear_eq_lem_4674 l1 h h', fun G _ ρ 𝒯 F => by
  have tac_step_34 : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → ArtinGaloisNs1088 g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ absDef_314 g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ absDef_314 g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → ArtinGaloisNs1088 g => artinGaloisDef_132 (τ j)) {τ | ∀ j, τ j ∈ absDef_314 g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have matrix_deriv_coeff_eq_lem : Continuous (complexAnalyticDef_68 : AbelianHeightsNs14 g ℝ → PlacedSiteTensor g ℝ) := (matrixDef_478 ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine tac_step_34 (fun τ j => arithmeticAction (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.artin_galois_exists_of_submodule_lem γ) τ h
    simp only [(sqrtNormIntegralDef g).1]
    exact ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ absDef_314 g},
        complexAnalyticDef_62 (artinGaloisDef_132 (τ j) - artinGaloisDef_132 (τ₁ j)) (artinGaloisDef_132 (τ i) - artinGaloisDef_132 (τ₁ i)) y ∈ submoduleDef_294 Λ := fun τ h => by
      have := tac_step_34 (fun τ => complexAnalyticDef_68 (artinGaloisDef_132 (τ j) - artinGaloisDef_132 (τ₁ j)) * y - y * complexAnalyticDef_68 (artinGaloisDef_132 (τ i) - artinGaloisDef_132 (τ₁ i))) (submoduleDef_294 Λ)
        (((matrix_deriv_coeff_eq_lem.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (matrix_deriv_coeff_eq_lem.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(submoduleDef_294 Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← core_arithmetic_eq_zero_lem_842, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := tac_step_34 (fun τ => (artinGaloisDef_132 (τ j) - Z) * x - x * (artinGaloisDef_132 (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.artin_galois_exists_of_submodule_lem γ⁻¹ τ h) τ h _ (submodule_mem_lem_328 hy)) hD
    rw [core_arithmetic_eq_zero_lem_842, LinearMap.sub_apply, sub_add_cancel, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (F.mem τ h j)).2, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := matrix_linear_mem_lem_2478 (hΛ γ) _ k
    rwa [← core_arithmetic_eq_lem_4906, core_arithmetic_eq_lem_15126, core_arithmetic_eq_lem_15126, ← matrix_eq_lem_284, ← matrix_eq_lem_284] at this⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.G
