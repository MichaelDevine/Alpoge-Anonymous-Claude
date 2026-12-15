import Proofs.MatrixLinear.GMatrixLinearEqPart5
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem core_arithmetic_le_lem_102 (A : AbelianHeightsNs14 G ℚ) : ∃ (d : ℚ) (B : AbelianHeightsNs14 G ℤ), d ≠ 0 ∧ combinatoricsGraphDef_32 B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : artinGaloisDef_1040 G × artinGaloisDef_1040 G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [combinatoricsGraphDef_32] using hz (i, j)
theorem matrix_eq_lem_1304 (A : AbelianHeightsNs14 G ℤ) : (combinatoricsGraphDef_32 A).trace = (A.trace : ℤ) := by simp [combinatoricsGraphDef_32, trace]
theorem matrix_linear_eq_lem_9496 (A B : AbelianHeightsNs14 G ℤ) : combinatoricsGraphDef_32 (A - B) = combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B := by ext; simp [combinatoricsGraphDef_32]
theorem matrix_linear_exists_lem_1460 (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) {𝔥 h_step_hyp_41076 : Lie G} {z : PlacedSiteTensor G ℤ} {A : AbelianHeightsNs14 G ℚ} (hA : A ∈ 𝔥)
    (h : matrix_linear_exists_lem_20 (z.map (Int.cast : ℤ → ℚ)) A ∉ h_step_hyp_41076) : ∃ φ : PlacedSiteTensor G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, combinatoricsGraphDef_32 A ∈ 𝔥 → ∃ B, combinatoricsGraphDef_32 B ∈ h_step_hyp_41076 ∧ TensorLiouvilleNs68 L (matrix_linear_exists_lem_20 y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((core_arithmetic_le_lem_1308 G).1 h_step_hyp_41076.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := core_arithmetic_le_lem_102 A
  obtain ⟨d', C', d1, e'⟩ := core_arithmetic_le_lem_102 C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * matrix_linear_exists_lem_20 y A').trace) fun _ _ => by rw [abelian_heights_eq_lem_1074, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have linear_recurrence_eq_lem_500 : matrix_linear_exists_lem_20 (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • matrix_linear_exists_lem_20 (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg ComplexAnalyticNs108.G.subsetEqualIndicator (Matrix.mulVec_smul _ d (polynomialRingsDef_562 A))
    have := matrix_eq_lem_1304 (C' * matrix_linear_exists_lem_20 z A')
    rw [show (C' * matrix_linear_exists_lem_20 z A').trace = 0 from k, ComplexAnalyticNs108.G.matrix_eq_lem_772, e',
      show combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 z A') = matrix_linear_exists_lem_20 (z.map (Int.cast : ℤ → ℚ)) (combinatoricsGraphDef_32 A') from core_arithmetic_eq_lem_4674 (Int.castRingHom ℚ) z A', e, linear_recurrence_eq_lem_500] at this
    simpa [d0, d1] using this
  · obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := matrix_eq_lem_1304 (C' * B)
    rw [ComplexAnalyticNs108.G.matrix_eq_lem_772, e', smul_mul_assoc, trace_smul, (hT _).1 mvpoly_poly_eq_lem_1986 C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * matrix_linear_exists_lem_20 y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => matrix_eq_lem_2762 C' polynomial_rings_eq_lem_4406 i i
theorem matrix_linear_prop_of_finrank_lem_8 {u : IsMultiplicativeSpectrumPoint G} {𝔥 h_step_hyp_41076 : Lie G} (h : ∀ A ∈ 𝔥, complexAnalyticDef_136 ℚ u A ∈ h_step_hyp_41076) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ h_step_hyp_41076) :
    MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 u.1) 𝔥 h_step_hyp_41076 := by
  let f : AbelianHeightsNs14 G ℚ →ₗ[ℚ] AbelianHeightsNs14 G ℚ := ⟨⟨complexAnalyticDef_136 ℚ u, matrix_linear_eq_lem_14118 u⟩, matrix_linear_eq_zero_lem_116 u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (core_arithmetic_eq_lem_5390 u)
  have : 𝔥.toSubmodule.map f = h_step_hyp_41076.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine matrix_linear_exists_lem_382 fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem matrix_linear_eq_lem_960 {l : ℕ} {x : AbelianHeightsNs14 G ℤ} (h : CoreArithmeticNs1746 l x) : CoreArithmeticNs1746 l (complexAnalyticDef_68 x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem matrix_linear_eq_lem_5206 {l : ℕ} {γ δ : IsMultiplicativeSpectrumPoint G} (h : TensorLiouvilleNs68 l γ.1 δ.1) : CoreArithmeticNs1746 l (complexAnalyticDef_70 γ - complexAnalyticDef_70 δ) := fun p q => by
  have k : CoreArithmeticNs1746 l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert core_arithmetic_eq_of_matrix_lem_830 (matrix_eq_lem_998 (matrix_eq_lem_2762 (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_15762 γ * (δ⁻¹).1 - (γ⁻¹).1 * core_arithmetic_eq_lem_19022 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [complexAnalyticDef_70, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem matrix_linear_eq_lem_13756 {B : ℝ} {γ : IsMultiplicativeSpectrumPoint G} (h : AbelianHeightsNs314 B γ.1) : AbelianHeightsNs314 B (γ⁻¹).1 := by
  have : complexAnalyticDef_30 ℝ γ⁻¹ = -(J (Fin G) ℝ * (complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * complexAnalyticDef_30 ℝ γ⁻¹ + J (Fin G) ℝ * core_arithmetic_eq_lem_11582 (R := ℝ) γ * complexAnalyticDef_30 ℝ γ⁻¹
      - J (Fin G) ℝ * (complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin G) ℝ * core_arithmetic_eq_lem_23010 (R := ℝ) γ
  exact matrix_iff_lem_2.1 (show AbelianHeightsNs314 B (complexAnalyticDef_30 ℝ γ⁻¹) from this ▸ matrix_eq_lem_1328 (matrix_abs_eq_lem_54 (matrix_abs_eq_lem_60 (matrix_eq_lem_958 (matrix_iff_lem_2.2 h)))))
theorem matrix_linear_eq_lem_3148 {γ : IsMultiplicativeSpectrumPoint G} (α : IsMultiplicativeSpectrumPoint G) (h : TensorLiouvilleNs68 4 γ.1 1) : TensorLiouvilleNs68 4 (α * γ * α⁻¹).1 1 := by
  have := matrix_eq_lem_998 (matrix_eq_lem_2762 α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022] at this
def FewOptimal {Γ : Type} [Group Γ] (K c CoreArithmeticNs1070 : ℕ) (y : Γ → PlacedSiteTensor G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 →
  ∀ φ : PlacedSiteTensor G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, ArtinGaloisClosureNs K c fun γ => ∃ γ', ∃ s : ℤ, CoreArithmeticNs1746 l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem abs_sum_le_of_matrix_det_lem (artin_galois_le_of_submodule_sum_lem : ComplexAnalyticNs108.IsLinIndepExistsPred20) (gp : PrimeAbsStruct) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* IsMultiplicativeSpectrumPoint G) (α α' : IsMultiplicativeSpectrumPoint G) (A : Set Γ)
    (y : PlacedSiteTensor G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, TensorLiouvilleNs68 4 (σ γ).1 1) → (∀ γ, TensorLiouvilleNs68 4 (σ' γ).1 1) → 2 ≤ B →
    AbelianHeightsNs314 B (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) → ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 α σ) A B → ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 α' σ') A B → ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧
      (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ FewOptimal K c CoreArithmeticNs1070 fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ := by
  obtain ⟨c₃, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem G
  obtain ⟨c₄, gp⟩ := gp ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := artin_galois_le_of_submodule_sum_lem Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : PlacedSiteTensor G ℤ →+ ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G) → ℤ) →+ PlacedSiteTensor G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, complexAnalyticDef_70 (complexAnalyticDef_72 α σ γ) * (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 (complexAnalyticDef_72 α' σ' γ)⁻¹ =
      complexAnalyticDef_70 α * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) * complexAnalyticDef_70 α'⁻¹ := fun γ => by
    rw [core_arithmetic_le_lem_3408, core_arithmetic_le_lem_3408, _root_.conj_inv, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994]
    linear_combination (norm := noncomm_ring) complexAnalyticDef_70 α * complexAnalyticDef_70 (σ γ) * core_arithmetic_eq_lem_3142 α * y * complexAnalyticDef_70 α'⁻¹ * complexAnalyticDef_70 α' * complexAnalyticDef_70 (σ' γ)⁻¹ * complexAnalyticDef_70 α'⁻¹
      + complexAnalyticDef_70 α * complexAnalyticDef_70 (σ γ) * y * core_arithmetic_eq_lem_3142 α' * complexAnalyticDef_70 (σ' γ)⁻¹ * complexAnalyticDef_70 α'⁻¹
  obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := gp Γ (fun γ => e (complexAnalyticDef_70 (complexAnalyticDef_72 α σ γ) * (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 (complexAnalyticDef_72 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := core_arithmetic_eq_lem_8784 (complexAnalyticDef_72 α σ) (complexAnalyticDef_72 α' σ') (fun γ => matrix_linear_eq_lem_3148 α (f γ)) (fun γ => matrix_linear_eq_lem_3148 α' (f' γ))
        (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (matrix_linear_exists_lem_1464 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have core_arithmetic_le_lem_2850 : ∀ x, complexAnalyticDef_70 α⁻¹ * (complexAnalyticDef_70 α * x * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_3142 α * x * complexAnalyticDef_70 α'⁻¹ * complexAnalyticDef_70 α' + x * core_arithmetic_eq_lem_3142 α'
  refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at convexMeasureDef_106
    have := convexMeasureDef_106 l hl hd (φ.comp (((AddMonoidHom.mulRight (complexAnalyticDef_70 α')).comp (AddMonoidHom.mulLeft (complexAnalyticDef_70 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (core_arithmetic_le_lem_2850 _)).symm.trans (k γ))
    refine ⟨j, core_arithmetic_prop_lem_3116 (fun γ ⟨γ', s, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ⟨γ', s, fun i => ?_, linear_recurrence_eq_lem_500.trans (congrArg φ (core_arithmetic_le_lem_2850 _)).symm.dvd⟩) (by omega) k⟩
    have := matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 α) linear_recurrence_eq_lem_486) (complexAnalyticDef_70 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem matrix_linear_prop_of_prime_lem_2 {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → PlacedSiteTensor G ℤ)
    (h : ∀ i, P i → ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ W ∧ FewOptimal K c CoreArithmeticNs1070 (y i)) : ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → PlacedSiteTensor G ℤ → Prop), (∀ i, P i → ∃ φ : PlacedSiteTensor G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          ArtinGaloisClosureNs K c fun γ => ∃ γ', ∃ s : ℤ, CoreArithmeticNs1746 l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ W ∧ (P i → FewOptimal K c CoreArithmeticNs1070 (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose CoreArithmeticNs1070 a b d using h'
  refine ⟨∏ i, CoreArithmeticNs1070 i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (linear_recurrence_eq_lem_486 i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => core_arithmetic_prop_lem_3116 (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := linear_recurrence_eq_lem_500 i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem convexMeasureDef_696 {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem abs_eq_lem_668 {M : ℕ} {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : γ ∈ artin_galois_eq_lem_4852 g r M) : MatrixLinearNs1276 γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact matrix_linear_eq_lem_12654
  | mul x y _ _ a b => exact matrix_linear_eq_lem_10010 a b
  | inv x _ a => exact matrix_linear_eq_lem_3084 a

theorem matrix_linear_eq_lem_11550 (F : MatrixLinearNs718) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) : IsAbelianHeightsEqPred392 := fun _ artin_galois_le_of_submodule_sum_lem _ _ gp e1 e2 submoduleDef_184 g r M c₀ d _ => by
  obtain ⟨c₁, submoduleDef_184⟩ := submoduleDef_184 g r c₀ d
  obtain ⟨c₂, abs_sum_le_of_matrix_det_lem⟩ := abs_sum_le_of_matrix_det_lem artin_galois_le_of_submodule_sum_lem gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := core_arithmetic_le_lem_288 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd IsNormLePred22 => ?_⟩
  obtain ⟨s, y, n, β, convex_measure_exists_lem_240, T, π, A, α, suppCoeffSumDef_2, D, gen, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, a, ha, s1, s2, ad⟩ := submoduleDef_184 X e h S Γ ρ hX hd IsNormLePred22
  refine ⟨s, y, n, β, convex_measure_exists_lem_240, T, suppCoeffSumDef_2, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have val_fld_2138 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := matrix_linear_exists_lem_1464 hE 2
  have linear_recurrence_eq_lem_836 : ∀ j γ, TensorLiouvilleNs68 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (IsNormLePred22.grp γ).2.1 (matrixLinearDef_166 j p) (matrixLinearDef_166 j q)
    rw [(IsNormLePred22.grp γ).1, ← matrix_linear_eq_lem_7226] at this
    change _ ∣ (artin_galois_le_lem_2234 j j (mvpoly_poly_eq_lem_12 fun j => (ρ j γ).1) - artin_galois_le_lem_2234 j j (mvpoly_poly_eq_lem_12 fun _ => 1) : AbelianHeightsNs14 (g + r) ℤ) p q at this
    rwa [matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨artin_galois_le_lem_50 ((mvpoly_poly_eq_lem_1986 j).2 γ (.inl k)).1 val_fld_2138, artin_galois_le_lem_50 (matrix_linear_eq_lem_13756 ((mvpoly_poly_eq_lem_1986 j).2 γ (.inl k)).1) val_fld_2138⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have core_arithmetic_lt_lem_330 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := suppCoeffSumDef_2.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (mvpoly_poly_eq_lem_1986 j).1
  rcases t with t | t
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := matrix_linear_prop_of_prime_lem_2 hW (fun i => CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : MatrixLinearSizeNs2 g r M)) _
      fun i ⟨st, b, l1, sqrtNormIntegralDef⟩ => abs_sum_le_of_matrix_det_lem Γ (ρ true) (ρ false) (α true) (α false) A (complexAnalyticDef_70 (κ i)) K _ gen (linear_recurrence_eq_lem_836 _) (linear_recurrence_eq_lem_836 _)
        (hE.trans val_fld_2138) (by
          have := polynomial_rings_eq_lem_4406 i _ b (abs_eq_lem_668 st.1) l1 sqrtNormIntegralDef
          rw [← core_arithmetic_eq_lem_994, ← core_arithmetic_eq_lem_994]
          exact artin_galois_le_lem_50 (matrix_iff_lem_122 this (matrix_eq_lem_958 (matrix_linear_eq_lem_13756 this))) (convexMeasureDef_696 hE).1) (sh _) (sh _)
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans core_arithmetic_lt_lem_330, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (convexMeasureDef_106 (fun L z => ∀ A, combinatoricsGraphDef_32 A ∈ combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1) → ∃ B, combinatoricsGraphDef_32 B ∈ combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1) ∧ TensorLiouvilleNs68 L (matrix_linear_exists_lem_20 z A) B)
      (fun i ⟨st, b, l1, sqrtNormIntegralDef⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i matrix_linear_le_of_matrix_lem_2 => core_arithmetic_prop_lem_3116
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i matrix_linear_le_of_matrix_lem_2)⟩
    · by_contra ne
      have val_lt_lem_128 : ∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1)) (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1)) :=
        fun γ => matrix_linear_prop_of_finrank_lem_8 (fun A hA => by_contra fun k => ne ((matrix_linear_exists_lem_1460 core_arithmetic_le_lem_1308 hA (by rwa [core_arithmetic_eq_lem_4806])).imp fun φ k =>
          ⟨⟨γ, by rw [← core_arithmetic_eq_lem_994, ← core_arithmetic_eq_lem_994]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.ideal_exists_lem_30 D hα
      obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 hα
      have hκ := abs_eq_lem_668 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.matrix_linear_eq_lem_13846 (𝔲 := ⊥) (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 d1
      rw [core_arithmetic_le_lem_3474 a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticAction (κ i).1 b) b) ∈ closure (mvpoly_poly_ideal_eq_zero_lem_18 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => norm_abs_exists_lem_4 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, sqrtNormIntegralDef.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (suppCoeffSumDef_2.matrix_linear_le_of_matrix_lem_2 i).2 _ (by simpa [MatrixLinearNs1428.MatrixLinearNs4] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticAction (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα _) hκ) (matrix_linear_eq_lem_3084 (hα _))) (by exact_mod_cast polynomial_rings_eq_lem_4406 i _ b hκ l1 sqrtNormIntegralDef) (F.matrix_linear_mem_lem_830 l1.1 (hα _)).1
        (by
          convert F.matrix_linear_mem_lem_76 hα D.mem (by rintro (_ | _); exacts [l1.1, sqrtNormIntegralDef.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticAction _ (arithmeticAction _ _) = arithmeticAction _ (arithmeticAction _ _)
            rw [← F.matrix_linear_eq_lem_5850 l1.1 (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα _) hκ) (matrix_linear_eq_lem_3084 (hα _))) (hα _), inv_mul_cancel_right,
              F.matrix_linear_eq_lem_5850 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.mvpoly_poly_eq_lem_4 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.ConvexMeasureNs1540 _) (core_arithmetic_le_lem_3474 P (D.mem P hP))).mp (((F.mvpoly_poly_eq_lem_4 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine core_arithmetic_eq_lem_9248 (matrix_eq_lem_942 (matrix_eq_lem_942 (F.matrix_linear_eq_lem_13846 (m true) (hα true)) (val_lt_lem_128 γ)) (matrix_eq_lem_866 (F.matrix_linear_eq_lem_13846 (m false) (hα false)))) ?_
          simp only [core_arithmetic_le_lem_3408]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [matrix_linear_eq_lem_120, F.matrix_linear_eq_lem_3418 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := this
      exact no ⟨⟨𝔮, N, witt_subspace_eq_lem_336.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← core_arithmetic_eq_lem_994]
      exact matrix_linear_eq_lem_5206 s2
    · have := matrix_eq_lem_998 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [IsIntegralExistsPred] at this
      rw [sub_mul, mul_assoc B, core_arithmetic_eq_lem_19022, mul_one] at this
      simp only [← core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_23946]
      exact this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := matrix_linear_prop_of_prime_lem_2 hW (fun i => CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : MatrixLinearSizeNs2 g r M)) _
      fun i _ => abs_sum_le_of_matrix_det_lem Γ (ρ true) (ρ true) (α true) (α true) A (complexAnalyticDef_68 ((ρ true (T i)).1 - 1)) K _ gen (linear_recurrence_eq_lem_836 _) (linear_recurrence_eq_lem_836 _)
        (hE.trans val_fld_2138) (by
          rw [core_arithmetic_eq_lem_7434, mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022]
          exact artin_galois_le_lem_50 (core_arithmetic_prop_lem_3442 (matrix_eq_lem_338 ((mvpoly_poly_eq_lem_1986 true).2 _ (.inr ⟨i, rfl⟩)).1 matrix_lt_lem_32)) (convexMeasureDef_696 hE).2) (sh _) (sh _)
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans core_arithmetic_lt_lem_330, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [matrix_linear_eq_lem_9978] at convexMeasureDef_106
    refine (convexMeasureDef_106 (fun L z => ∀ A, combinatoricsGraphDef_32 A ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (norm_abs_exists_lem_4 true p.2.1) → ∃ B, combinatoricsGraphDef_32 B ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (norm_abs_exists_lem_4 true p.2.1) ∧
      TensorLiouvilleNs68 L (matrix_linear_exists_lem_20 z A) B) (fun i matrix_linear_le_of_matrix_lem_2 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i matrix_linear_le_of_matrix_lem_2 => core_arithmetic_prop_lem_3116
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i matrix_linear_le_of_matrix_lem_2)⟩
    · by_contra ne
      obtain ⟨γ, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := e2 Γ ρ π _ (T i) _ D (suppCoeffSumDef_2.threeSiteGhzOrWittVar i true).1 (suppCoeffSumDef_2.threeSiteGhzOrWittVar i true).2 matrix_linear_le_of_matrix_lem_2 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => matrix_linear_iff_lem_1230.2 fun A hA => by_contra fun k => ne ((matrix_linear_exists_lem_1460 core_arithmetic_le_lem_1308 (z := complexAnalyticDef_68 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from core_arithmetic_eq_lem_6818 (Int.castRingHom ℚ) _, core_arithmetic_eq_lem_22550])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), matrix_linear_ne_zero_lem_334⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have core_arithmetic_eq_lem_23628 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← core_arithmetic_eq_lem_1564, ← core_arithmetic_eq_lem_17614]; exact matrix_linear_eq_lem_960 s2
    · rw [core_arithmetic_eq_lem_22550]; exact k.2

end OptimalSubvarieties.MatrixLinearNs1842.G
