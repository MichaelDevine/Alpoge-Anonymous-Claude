import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearExists
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem card_prop_of_matrix_lem {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : AbelianHeightsNs314 P A) (hB : AbelianHeightsNs314 Q B) : AbelianHeightsNs314 (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem matrix_linear_eq_of_matrix_lem_1150 {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : AbelianHeightsNs314 P A) (h : P ≤ Q) : AbelianHeightsNs314 Q A :=
  fun i j => (hA i j).trans h

theorem finrank_submodule_exists_lem_8 {B : ℝ} {γ : IsMultiplicativeSpectrumPoint g} (h : AbelianHeightsNs314 B γ.1) (h' : AbelianHeightsNs314 B (γ⁻¹).1) : AbelianHeightsNs314 (B ^ 2) (complexAnalyticDef_70 γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem finrank_exists_of_submodule_lem_12 {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem artin_galois_le_of_submodule_sum_lem : IsMatrixLinearEqPred576 := by
  intro sum_iff_lem_44 g
  obtain ⟨hmul, matrix_linear_le_lem_796, -⟩ := sum_iff_lem_44 g
  set N := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hN
  refine ⟨Module.finrank ℝ (PlacedSiteTensor g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : AbelianHeightsNs314 1 (1 : PlacedSiteTensor g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* IsMultiplicativeSpectrumPoint g, (∀ a ∈ A, AbelianHeightsNs314 B (τ a).1 ∧ AbelianHeightsNs314 B (τ a)⁻¹.1) → ∀ k γ, ConvexMeasureNs104 A k γ →
        AbelianHeightsNs314 (B ^ ((N + 2) * k)) (complexAnalyticDef_70 (τ γ)) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * k)) (complexAnalyticDef_70 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_step_hyp_36432, rfl⟩
      suffices h : AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) (complexAnalyticDef_70 (τ L.prod)) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) (complexAnalyticDef_70 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 h.1 this, matrix_linear_eq_of_matrix_lem_1150 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [matrix_linear_le_lem_796] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_hyp_36432 δ List.mem_cons_self)
        have core_arithmetic_eq_lem_23628 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (finrank_submodule_exists_lem_8 h4 h5) h2) core_arithmetic_eq_lem_23628,
          matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem h3 (finrank_submodule_exists_lem_8 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (PlacedSiteTensor g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (card_prop_of_matrix_lem h2 hy) h4) ?_, matrix_linear_eq_of_matrix_lem_1150 h2 h5, matrix_linear_eq_of_matrix_lem_1150 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (PlacedSiteTensor g ℝ) * (k + 1))])
  set o : G → PlacedSiteTensor g ℤ := fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : PlacedSiteTensor g ℤ, submoduleDef_244 (a * b) = submoduleDef_244 a * submoduleDef_244 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (PlacedSiteTensor g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ))
  have matrix_linear_mem_lem_2754 : ∀ k m γ, k ≤ m → ConvexMeasureNs104 A k γ → ConvexMeasureNs104 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_exists_of_submodule_lem_12 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, matrix_linear_mem_lem_2754 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have core_arithmetic_exists_lem_630 : ∀ a γ, submoduleDef_244 (o (a * γ)) = submoduleDef_244 (complexAnalyticDef_70 (σ a)) * submoduleDef_244 (o γ) * submoduleDef_244 (complexAnalyticDef_70 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have core_arithmetic_eq_lem_7230 : ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [core_arithmetic_exists_lem_630]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (submoduleDef_244 (complexAnalyticDef_70 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (submoduleDef_244 (complexAnalyticDef_70 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, core_arithmetic_exists_lem_630 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => matrix_linear_mem_lem_2754 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (mvpoly_poly_submodule_exists_lem_6.symm.le (core_arithmetic_eq_lem_7230 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end MatrixLinearNs2372.ComplexAnalyticNs108
