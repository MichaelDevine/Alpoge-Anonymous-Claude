import Proofs.MatrixLinear.GMatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem core_arithmetic_eq_lem_24950 (sqrtNormIntegralDef : ArtinGaloisNs94) (β α : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (β * α).1 τ = arithmeticAction β.1 (arithmeticAction α.1 τ) := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  rw [a1, a1, a1, Submonoid.coe_mul, matrix_eq_lem_772]
  exact ((polynomial_rings_le_lem_1128 _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem core_arithmetic_eq_lem_248 (sqrtNormIntegralDef : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(sqrtNormIntegralDef g).1, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from matrix_eq_lem_334 (R := ℚ)]; exact ((sqrtNormIntegralDef g).2.2.1 τ).1
theorem core_arithmetic_le_lem_3408 {G : Type} [Group G] (α : IsMultiplicativeSpectrumPoint g) (ρ : G →* IsMultiplicativeSpectrumPoint g) (γ : G) : complexAnalyticDef_72 α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem core_arithmetic_prop_lem_3116 {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    ArtinGaloisClosureNs K c q → ArtinGaloisClosureNs K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem core_arithmetic_le_lem_6308 {τ : ArtinGaloisNs1088 g} {Y Y' : ℝ} (h : Y ≤ Y') : ConvexMeasurePermNs τ Y → ConvexMeasurePermNs τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem exp_exists_lem {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem core_arithmetic_eq_lem_16604 {x : PlacedSiteTensor g ℤ} (h : CoreArithmeticNs1746 4 (x - 1)) : ∃ z : PlacedSiteTensor g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem core_arithmetic_eq_lem_8784 {G : Type} [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (h : ∀ γ, TensorLiouvilleNs68 4 (σ γ).1 1) (h' : ∀ γ, TensorLiouvilleNs68 4 (σ' γ).1 1)
    (y : PlacedSiteTensor g ℤ) : IsMatrixLinearExistsPred384 fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := core_arithmetic_eq_lem_16604 (core_arithmetic_eq_lem_3564 _ (h γ))
  obtain ⟨q, hq⟩ := core_arithmetic_eq_lem_16604 (core_arithmetic_eq_lem_3564 _ (core_arithmetic_eq_lem_13444 _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, core_arithmetic_eq_lem_994, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (gp : IsPolynomialRingsIffPred) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G)
    (y : PlacedSiteTensor g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, TensorLiouvilleNs68 4 (σ γ).1 1) → (∀ γ, TensorLiouvilleNs68 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → AbelianHeightsNs314 (Real.exp Y ^ c₁) y → PolynomialRingsNs1658 σ A (Real.exp Y ^ c₁) → PolynomialRingsNs1658 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ CoreArithmeticNs1070 → ∀ v v' : PlacedSiteTensor g ℤ, ((∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ * v - v' * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹))) →
        l ∣ m) → ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ * v - v' * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 log_sum_prod_exists_lem => ?_⟩
  obtain ⟨b, -⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (core_arithmetic_eq_lem_8784 σ σ' f f' y) (hB.trans (matrix_linear_exists_lem_1464 hB _))
    fun k γ hw => artin_galois_le_lem_50 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * CoreArithmeticNs1070, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul log_sum_prod_exists_lem polynomial_rings_not_lem_24 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (convexMeasureDef_106 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (core_arithmetic_prop_lem_3116 (fun _ k => k) (by omega))

theorem ExpStruct28 (en : IsPolynomialRingsEqPred1350) (mvpolyPolySuppDef_90 : MatrixLinearNs1840) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ),
    ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, IsComplexAnalyticMemPred8 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → ConvexMeasurePermNs (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_step_hyp_41076, N, h1, h2, h3, h4⟩ := mvpolyPolySuppDef_90 G ρ 𝒯 A a τ₀ Y D hb
  refine core_arithmetic_le_lem_6308 ?_ (en G ρ 𝒯 𝔥 h_step_hyp_41076 N D.lin_indep_exists_lem s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have core_arithmetic_eq_lem_23628 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem core_arithmetic_le_lem_104 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem core_arithmetic_eq_lem_18438 : IsPolynomialRingsEqPred598 := fun sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 gp r2 en mvpolyPolySuppDef_90 complex_analytic_eq_lem_318 g c₀ => by
  obtain ⟨C, hC, matrix_linear_le_lem_506⟩ := matrix_linear_le_lem_506 g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨c₁, sz⟩ := core_arithmetic_le_lem_104 C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin artin_galois_le_of_submodule_sum_lem gp g c₁ c₂
  obtain ⟨c₄, ExpStruct28⟩ := ExpStruct28 en mvpolyPolySuppDef_90 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_eq_hyp_6612 => ?_⟩
  have D' := (complex_analytic_eq_lem_318 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (complex_analytic_eq_lem_318 g).2 α _ ha.1.1
  obtain ⟨h_step_hyp_41076, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_linear_le_lem_2088 𝔥 _ N v ((val_fld_5530 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_hyp_41076 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_exists_lem D'.two
  obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := sz _ hE
  have m0 := D.lin_indep_exists_lem.mem _ D.base.2.2.2.1 false
  have m1 := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef α m0).1
  have hb' := artin_galois_le_lem_50 hb le
  have IsMvpolyPolyCardExistsPred10 : ∀ γ : IsMultiplicativeSpectrumPoint g, Eqv (Real.exp (Y + 1)) (arithmeticAction α.1 (τ₀ false)) (arithmeticAction γ.1 (arithmeticAction α.1 (τ₀ false))) → _ := fun γ h =>
    (((matrix_linear_le_lem_506 _ m1).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : PolynomialRingsNs1658 (complexAnalyticDef_72 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 _ (D'.eq x hx false)).1 matrix_linear_mem_lem_616, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 _ (D'.eq x hx false)).2 matrix_linear_mem_lem_616⟩
  have e : ∀ γ, (complexAnalyticDef_72 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022]; rfl
  have matrixLinearDef_164 : AbelianHeightsNs314 (Real.exp (Y + 1) ^ c₁) (complexAnalyticDef_68 ((complexAnalyticDef_72 α (ρ false) T).1 - 1)) := by
    refine artin_galois_le_lem_50 (core_arithmetic_prop_lem_3442 (matrix_eq_lem_338 (IsMvpolyPolyCardExistsPred10 _ ?_).1 matrix_lt_lem_32)) polynomialRingsDef_754
    have k := (((matrix_linear_le_lem_506 _ m0).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ m0).1).2 _ (by linarith [exp_exists_lem hY]) hT).2.1 _ le
    have := (((matrix_linear_le_lem_506 _ m0).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ m0, core_arithmetic_le_lem_3408, inv_mul_cancel_right, core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ m0]
  refine (r2 G _ _ A _ T h_step_hyp_41076 N _ D'.lin_indep_exists_lem D.gen (hE.trans matrix_linear_mem_lem_1776) sh matrixLinearDef_164 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1).1 hp' (hN.trans (le.trans matrix_linear_mem_lem_1776))).imp
    (fun h => g1 _ (core_arithmetic_le_lem_6308 (up hY (by omega)) (ExpStruct28 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_step_hyp_41076 ha' h)))
    fun ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_
  · simpa [core_arithmetic_le_lem_3408] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * core_arithmetic_eq_lem_15762 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : IsMultiplicativeSpectrumPoint g, complexAnalyticDef_30 ℤ γ = γ.1 := fun γ => by ext; simp [complexAnalyticDef_30]
    have := core_arithmetic_eq_lem_24092 α _ h_eq_hyp_6612
    rwa [complexAnalyticDef_136, z, z] at this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := fin G _ _ A _ _ K m D.gen (D'.lin_indep_exists_lem.four false) (D'.lin_indep_exists_lem.four false) D'.two
      (hE.trans matrix_linear_mem_lem_1776) matrixLinearDef_164 sh sh linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (Real.exp_le_exp.2 ?_), fun l hl hd => core_arithmetic_prop_lem_3116 (fun γ h => ?_) (by omega)
      (convexMeasureDef_106 l hl hd _ _ fun h => linear_recurrence_eq_lem_320 l fun γ => by simpa only [matrix_linear_eq_lem_9978] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [matrix_linear_eq_lem_9978, e, ← core_arithmetic_eq_lem_7434]
      convert matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 α) h) (complexAnalyticDef_70 α⁻¹) using 1
      generalize complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) complexAnalyticDef_70 α * x * core_arithmetic_eq_lem_3142 α * v * complexAnalyticDef_70 α⁻¹ - complexAnalyticDef_70 α * v * core_arithmetic_eq_lem_3142 α * x * complexAnalyticDef_70 α⁻¹

theorem core_arithmetic_eq_lem_7168 : IsPolynomialRingsEqPred258 := fun sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 gp linear_recurrence_eq_zero_of_submodule_matrix_lem_4 r1 en mvpolyPolySuppDef_90 complex_analytic_eq_lem_318 g c₀ => by
  obtain ⟨C, hC, matrix_linear_le_lem_506⟩ := matrix_linear_le_lem_506 g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨c₁, sz⟩ := core_arithmetic_le_lem_104 C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin artin_galois_le_of_submodule_sum_lem gp g c₁ c₂
  obtain ⟨c₄, ExpStruct28⟩ := ExpStruct28 en mvpolyPolySuppDef_90 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN coreArithmeticDef_2492 cl q0 witt_subspace_eq_lem_336 ne => ?_⟩
  let β : Bool → IsMultiplicativeSpectrumPoint g := fun j => cond j (α * κ⁻¹) α
  have D' := (complex_analytic_eq_lem_318 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (complex_analytic_eq_lem_318 g).2 α _ ha.1.1
  obtain ⟨h_step_hyp_41076, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_linear_le_lem_2088 𝔥 _ N v ((val_fld_5530 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_hyp_41076 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_exists_lem D'.two
  have h_exp_le_hyp_114 : 1 ≤ Real.exp Y := by linarith [exp_exists_lem hY]
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := sz _ hE
  have m0 := D.lin_indep_exists_lem.mem _ D.base.2.2.2.1
  have m1 := D'.lin_indep_exists_lem.mem _ D'.base.2.2.2.1
  have mb' := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef α coreArithmeticDef_2492).1
  have mk := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef κ coreArithmeticDef_2492).1
  have artin_galois_le_lem_2990 : arithmeticAction (α * κ⁻¹).1 (arithmeticAction κ.1 b) = arithmeticAction α.1 b := by rw [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ coreArithmeticDef_2492, inv_mul_cancel_right]
  have hb' := artin_galois_le_lem_50 hb le
  have mvpoly_poly_eq_lem_1986 := (((matrix_linear_le_lem_506 _ (m1 false)).2.2.2 _ mb').2 _ h_exp_le_hyp_114 ((((matrix_linear_le_lem_506 _ (m0 false)).2.2.2 _ coreArithmeticDef_2492).2 _ h_exp_le_hyp_114 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have core_arithmetic_exists_lem_182 := (((matrix_linear_le_lem_506 _ (m0 true)).2.2.2 _ mk).2 _ h_exp_le_hyp_114 witt_subspace_eq_lem_336).2.2.2.1 (α * κ⁻¹)
  rw [artin_galois_le_lem_2990] at core_arithmetic_exists_lem_182
  have polynomial_rings_eq_lem_4406 := artin_galois_le_lem_50 ((((matrix_linear_le_lem_506 _ mb').2.2.2 _ (m1 true)).2 _ h_exp_le_hyp_114
    (((matrix_linear_le_lem_506 _ (m1 true)).2.2.2 _ mb').2 _ h_exp_le_hyp_114 core_arithmetic_exists_lem_182).1).2.2.2.2.1 _ mvpoly_poly_eq_lem_1986)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have IsMvpolyPolyCardExistsPred10 : ∀ j, ∀ x ∈ A, ∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 (matrix_linear_eq_lem_120 β τ₀ j)) → _ := fun j x hx B h =>
    (((matrix_linear_le_lem_506 _ (m1 j)).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, PolynomialRingsNs1658 (complexAnalyticDef_72 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 false x hx _ hb').1 matrix_linear_mem_lem_616, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 false x hx _ hb').2 matrix_linear_mem_lem_616⟩
    · exact ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 true x hx _ polynomial_rings_eq_lem_4406).1 matrix_linear_ne_zero_lem_38, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 true x hx _ polynomial_rings_eq_lem_4406).2 matrix_linear_ne_zero_lem_38⟩
  have h_mem_hyp_4370 : (fun _ => arithmeticAction α.1 b) ∈ closure (matrix_linear_eq_lem_120 β '' 𝒯) := by
    have co : ContinuousOn (matrix_linear_eq_lem_120 β) {τ | ∀ j, τ j ∈ absDef_314 g} := continuousOn_pi.2 fun j => by
      simp only [matrix_linear_eq_lem_120, (sqrtNormIntegralDef g).1]
      exact ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticAction κ.1 b) b) (by rintro (_ | _); exacts [coreArithmeticDef_2492, mk])).mono
      D.lin_indep_exists_lem.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact artin_galois_le_lem_2990.symm
  have hs' : matrix_linear_eq_lem_120 β s ∈ matrix_linear_eq_lem_120 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_step_hyp_41076 N _ ((linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g).2 G _ _ D'.lin_indep_exists_lem).1 D.gen (hE.trans matrix_linear_mem_lem_1776) sh ⟨h_mem_hyp_4370, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.lin_indep_exists_lem.mem _ hs'⟩ ((val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1).1 hp' (hN.trans (le.trans matrix_linear_mem_lem_1776)) fun h => ne ?_).imp
    (fun h => g1 _ (core_arithmetic_le_lem_6308 (up hY (by omega)) (ExpStruct28 G _ _ A _ _ _ D' hb' _ hs' h_step_hyp_41076 ha' h)))
    fun ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_
  · have : arithmeticAction (κ * α⁻¹).1 (arithmeticAction (α * κ⁻¹).1 (s true)) = arithmeticAction (κ * α⁻¹).1 (arithmeticAction α.1 (s false)) := congrArg _ h
    rwa [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (D.lin_indep_exists_lem.mem s hs _), ← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (D.lin_indep_exists_lem.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, core_arithmetic_eq_lem_248 sqrtNormIntegralDef] at this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := fin G _ _ A 1 _ K m D.gen (D'.lin_indep_exists_lem.four true) (D'.lin_indep_exists_lem.four false) D'.two
      (hE.trans matrix_linear_mem_lem_1776) (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) (sh true) (sh false) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => core_arithmetic_prop_lem_3116 (fun γ h => ?_) (by omega)
      (convexMeasureDef_106 l hl hd _ (complexAnalyticDef_70 (α * κ⁻¹) * v' * complexAnalyticDef_70 (α * κ⁻¹)⁻¹) fun h => linear_recurrence_eq_lem_320 l _ fun γ => by
        simpa only [mul_one, ← core_arithmetic_eq_lem_994] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : complexAnalyticDef_70 (complexAnalyticDef_72 (β true) (ρ true) γ) * 1 * complexAnalyticDef_70 (complexAnalyticDef_72 (β false) (ρ false) γ)⁻¹ =
          complexAnalyticDef_70 (α * κ⁻¹) * complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) * complexAnalyticDef_70 α⁻¹ := by
        simp only [mul_one, ← core_arithmetic_eq_lem_994, core_arithmetic_le_lem_3408, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 (α * κ⁻¹)) h) (complexAnalyticDef_70 α⁻¹) using 1
      generalize complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) complexAnalyticDef_70 δ * x * core_arithmetic_eq_lem_3142 α * v * complexAnalyticDef_70 α⁻¹ - complexAnalyticDef_70 δ * v' * core_arithmetic_eq_lem_3142 δ * x * complexAnalyticDef_70 α⁻¹

end MatrixLinearNs2372.ComplexAnalyticNs108.G
