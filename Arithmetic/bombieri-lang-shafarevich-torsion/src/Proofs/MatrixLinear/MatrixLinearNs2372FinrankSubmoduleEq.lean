import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem finrank_submodule_eq_lem_22 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem finrank_submodule_le_lem_20 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem submodule_exists_lem_20 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : ArtinGaloisNs1088 g) : submoduleAbsDef 𝔩 τ ⊆ submoduleAbsDef 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem matrix_linear_exists_lem_62 (c0 : CoreArithmeticNs100) {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) :
    ∀ N, 0 < N → ∃ v, TensorLiouvilleNs68 N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem finrank_le_lem_230 (c0 : CoreArithmeticNs100) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u)
    {𝔩 h_step_hyp_27536 : Lie g} (c : CombinatoricsGraphNs26 u h_step_hyp_27536 𝔩) : Module.finrank ℚ h_step_hyp_27536 ≤ Module.finrank ℚ 𝔩 :=
  (matrix_linear_eq_lem_12938 g u m.core_arithmetic_ne_zero_lem_468 (matrix_linear_exists_lem_62 c0 m) h_step_hyp_27536.toSubmodule 𝔩.toSubmodule c).1
theorem matrix_linear_prop_lem_2460 {ρ : ℂ ≃+* ℂ} {a b x y : ArtinGaloisNs1088 g} {u v : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) (mv : SchemesCurvesNs244 ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : TensorLiouvilleNs68 N' (v N') (u N')) : TensorLiouvilleNs68 N (v N) (u N) :=
  polynomial_rings_dvd_lem_58 (mv.core_arithmetic_ne_zero_lem_468 N N' h0 d) (polynomial_rings_dvd_lem_58 (matrix_linear_eq_lem_9064 d c) (polynomial_rings_eq_lem_6244 (m.core_arithmetic_ne_zero_lem_468 N N' h0 d)))

theorem statement_type_bridge (h2 : ArtinGaloisNs94) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336) (matrix_linear_le_lem_842 : IsCompactExistsPred) {𝔩 𝔪 : Lie g} {τ x : ArtinGaloisNs1088 g}
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (ht : CoreArithmeticNs236 𝔩 τ) (hm : ArtinGaloisNs1668 𝔪 x) (s : submoduleAbsDef 𝔩 τ ⊆ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔪 𝔩 ∧
      arithmeticAction γ.1 '' submoduleAbsDef 𝔪 x = submoduleAbsDef 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((matrix_linear_le_lem_842 g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨h_submodule_hyp_14, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = h_submodule_hyp_14 := finrank_submodule_eq_lem_22 (((h_step_hyp_48100 g 𝔩 τ).2 ht).2.2 h_submodule_hyp_14 _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h_eq_hyp_32 g 𝔩 _ (n hm)).2.1 τ (h (h_eq_hyp_32 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem matrix_linear_prop_lem_1382 (h2 : ArtinGaloisNs94) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336) (matrix_linear_le_lem_842 : IsCompactExistsPred) (alg : IsMatrixLinearEqZeroPred42) (c0 : CoreArithmeticNs100) (c1 : SchemesCurvesNs34) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582)
    (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174) (tr : F.ArtinGaloisNs3102) : ArtinGaloisNs1898 := by
  intro g M σ τ τ' u 𝔩 absDef_436 sum_le_lem_864 mk ht
  obtain ⟨𝒯, l⟩ := absDef_436.2 M absDef_436.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := absDef_436.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (IsMatrixLinearExistsPred124 σ.symm u' (2 * M ^ 2)) = IsMatrixLinearExistsPred124 σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨h_step_hyp_4844, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := polynomial_rings_prop_lem_1164 g M σ.symm τ' τ u' 𝔩 τ absDef_436 sum_le_lem_864 mk' ht
  obtain ⟨h_step_hyp_36778, x₂, y₂, tensorLiouvilleDef_56, t₂, -, m₂, k₂, s₂⟩ := polynomial_rings_prop_lem_1164 g M σ τ τ' u h_step_hyp_4844 x₁ absDef_436 sum_le_lem_864 mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have IsConvexMeasureExistsPred82 := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have h_step_hyp_40950 := (alg g M 𝒯 l).1 h_step_hyp_4844 x₁ t₁.1
  have s₀ : abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ) ⊆ F.IsAbsExistsPred156 (flip (IsMatrixLinearExistsPred124 σ u (2 * M ^ 2))) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef h_step_hyp_4844 x₁)) := by
    intro p hp
    rw [← (co.2 _ IsConvexMeasureExistsPred82.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := finrank_le_lem_230 c0 matrix_linear_eq_lem_12938 m₁ k₁
  have r₂ := finrank_le_lem_230 c0 matrix_linear_eq_lem_12938 m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := statement_type_bridge h2 h_eq_hyp_32 h_step_hyp_48100 h12 matrix_linear_le_lem_842 ht t₂.1 (((polynomial_rings_mem_lem_546 h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← polynomial_rings_eq_lem_3604 h2 hγ (polynomial_rings_subset_lem_30 h_step_hyp_36778 x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ h_step_hyp_40950.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : finrankDef_12 h_step_hyp_4844 x₁ = finrankDef_12 𝔩 τ := by
    rw [← IsConvexMeasureExistsPred82.2, ← h_step_hyp_40950.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, matrix_linear_mem_lem_2820⟩ := combinatoricsGraphDef_634 g M σ τ τ' u h_step_hyp_4844 x₁ (submoduleAbsDef 𝔩 τ) absDef_436 mk t₁.1 (h_eq_hyp_32 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨h_step_hyp_59978, l'⟩ := absDef_436.2 M' a b; (alg g M' h_step_hyp_59978 l').2 𝔩 τ ht.1)
    fun p hp => s₀ (polynomial_rings_mem_lem_546 h2 _ _ hp)
  obtain ⟨h_step_hyp_27536, -, r', h'⟩ := move h2 h12 δ h_step_hyp_4844
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ matrix_linear_mem_lem_2820
  obtain ⟨-, e₂, d₂⟩ := (h_eq_hyp_32 g h_step_hyp_27536 _ (t t₁).1).2.1 τ' hδ
  exact ⟨h_step_hyp_27536, ((h_step_hyp_48100 g h_step_hyp_27536 _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ matrix_linear_mem_lem_2820⟩

theorem matrix_linear_prop_lem_1058 (h2 : ArtinGaloisNs94) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336) (matrix_linear_le_lem_842 : IsCompactExistsPred) (c0 : CoreArithmeticNs100) (c2 : ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) (polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174) :
    ArtinGaloisNs714 := by
  intro g M σ τ τ' u 𝔩 h_step_hyp_27536 absDef_436 sum_le_lem_864 mk ht ht' rk matrix_linear_mem_lem_2820
  have p0 : 0 < 2 * M ^ 2 := by have := absDef_436.1; positivity
  have hX' := polynomial_rings_subset_lem_30 h_step_hyp_27536 τ'
  constructor
  · obtain ⟨𝔪, x'', x, tensorLiouvilleDef_56, t₂, gen, m₂, k₂, s₂⟩ := polynomial_rings_prop_lem_1164 g M σ τ τ' u h_step_hyp_27536 τ' absDef_436 sum_le_lem_864 mk ht'
    obtain ⟨γ, -, val_lt_lem_128, e, -⟩ := statement_type_bridge h2 h_eq_hyp_32 h_step_hyp_48100 h12 matrix_linear_le_lem_842 ht t₂.1 (Γ := artin_galois_exists_of_submodule_lem g M)
      (fun p hp => let ⟨q, hq, r⟩ := matrix_linear_mem_lem_2820 _ p0 p hp; s₂ ⟨q, polynomial_rings_mem_lem_546 h2 _ _ hq, r⟩)
      ((finrank_le_lem_230 c0 matrix_linear_eq_lem_12938 m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := matrix_linear_mem_lem_2820 N hN (arithmeticAction γ.1 x'') (e ▸ ⟨x'', (h_eq_hyp_32 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x tensorLiouvilleDef_56 m₂).2 γ q u₁ m₁
    have IsCoreArithmeticLtPred24 := (c2 g h_step_hyp_27536 τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_11938, one_mul, mul_assoc, matrix_linear_eq_lem_11938, mul_one]
    obtain ⟨B, hB, artinGaloisDef_92⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((val_lt_lem_128 _).2 (by
      rw [matrix_mem_lem_264, ← matrix_eq_lem_772, ← matrix_eq_lem_772, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (IsCoreArithmeticLtPred24 _).1 hB
      rwa [matrix_mem_lem_264, ← matrix_eq_lem_772, ← matrix_eq_lem_772] at this
    · have e1 := matrix_eq_lem_1104.1 c₁
      have e2 := matrix_eq_lem_1104.1 (cβ N hN)
      have matrix_linear_eq_lem_9940 := matrix_eq_lem_1104.1 artinGaloisDef_92
      have matrix_linear_eq_lem_662 := congrArg (matrix_linear_exists_lem_470 N) (matrix_linear_eq_lem_11938 γ)
      have matrix_linear_eq_lem_8308 := congrArg (matrix_linear_exists_lem_470 N) (matrix_linear_exists_lem_144 β)
      have core_arithmetic_eq_lem_18972 := congrArg (matrix_linear_exists_lem_470 N) eA
      rw [matrix_eq_lem_1104]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize matrix_linear_exists_lem_470 N (γ⁻¹).1 * matrix_linear_exists_lem_470 N A * matrix_linear_exists_lem_470 N γ.1 = A' at *
      calc matrix_linear_exists_lem_470 N (u N) * matrix_linear_exists_lem_470 N A = matrix_linear_exists_lem_470 N (u N) * matrix_linear_exists_lem_470 N γ.1 * A' * matrix_linear_exists_lem_470 N (γ⁻¹).1 := by
            rw [← core_arithmetic_eq_lem_18972]; simp only [mul_assoc]
        _ = matrix_linear_exists_lem_470 N β.1 * (matrix_linear_exists_lem_470 N (tensorLiouvilleDef_56 N) * A') * matrix_linear_exists_lem_470 N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = matrix_linear_exists_lem_470 N β.1 * matrix_linear_exists_lem_470 N B * (matrix_linear_exists_lem_470 N (β⁻¹).1 * matrix_linear_exists_lem_470 N β.1) * matrix_linear_exists_lem_470 N (tensorLiouvilleDef_56 N) * matrix_linear_exists_lem_470 N (γ⁻¹).1 := by
            rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_8308]; simp only [mul_assoc, one_mul, mul_one]
        _ = matrix_linear_exists_lem_470 N β.1 * matrix_linear_exists_lem_470 N B * matrix_linear_exists_lem_470 N (β⁻¹).1 * (matrix_linear_exists_lem_470 N β.1 * matrix_linear_exists_lem_470 N (tensorLiouvilleDef_56 N)) * matrix_linear_exists_lem_470 N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, matrix_linear_eq_lem_662, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := matrix_linear_mem_lem_2820 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := norm_abs_exists_of_card_lem ((matrix_linear_le_lem_842 g h_step_hyp_27536 τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : IsMultiplicativeSpectrumPoint g, arithmeticAction (β⁻¹).1 '' submoduleAbsDef h_step_hyp_27536 τ' = Y ∧ ∃ q ∈ submoduleAbsDef h_step_hyp_27536 τ', ∃ v, SchemesCurvesNs244 σ τ₁ q v ∧
        (∀ K, 0 < K → TensorLiouvilleNs68 K (v K) (β.1 * u₀ K)) ∧ TensorLiouvilleNs68 n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, matrix_linear_prop_lem_2460 mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := matrix_linear_mem_lem_2820 n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [core_arithmetic_eq_lem_248 h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, core_arithmetic_iff_lem_162 h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : IsMultiplicativeSpectrumPoint g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have matrix_linear_le_lem_512 : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', h_step_hyp_63414, c', d'⟩ := h (4 * N) matrix_linear_le_lem_512
    have key : ∀ K, 0 < K → K ∣ 4 * N → TensorLiouvilleNs68 K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine polynomial_rings_dvd_lem_58 (c K hK) ?_
      have := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 K (β * β'⁻¹).1) (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 (c' K hK)) (matrix_linear_prop_lem_2460 mk h_step_hyp_63414 matrix_linear_le_lem_512 hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := matrix_linear_exists_lem_62 c0 mk 4 (by norm_num)
      have a := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 d) (key 4 (by norm_num) (Dvd.intro N rfl))) (polynomial_rings_eq_lem_5264 4 w)
      have b := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 b) (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 a) hw)
    · have := polynomial_rings_eq_lem_5726 h2 hX' e
      rw [inv_inv] at this
      rw [witt_subspace_eq_of_matrix_lem_54 h2 _ _ hX', e', this]

theorem conj : IsMatrixLinearEqPred1794 := by
  intro lv sum_le_lem_864 h4 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h_norm_lt_hyp_10 h_norm_lt_hyp_22 c0 matrix_linear_eq_lem_12938 matrix_linear_prop_lem_1382 matrix_linear_prop_lem_1058 matrix_linear_eq_lem_12148 g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := sum_le_lem_864 g
  have absDef_436 : WittSubspaceNs764 g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have h_step_hyp_43354 : IsMatrixLinearExistsPred48 g (M₀ * M₁) := l₁ _ absDef_436.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ absDef_314 g, ConvexMeasureNs1540 (submoduleDef_14 τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have det_eq_lem_278 : ∀ σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → ∃ h_step_hyp_23472 h_step_hyp_8468 𝔥 : Lie g, ArtinGaloisNs1668 h_step_hyp_23472 τ ∧ submoduleAbsDef h_step_hyp_23472 τ = submoduleAbsDef (submoduleDef_14 τ) τ ∧
      CoreArithmeticNs236 h_step_hyp_8468 τ' ∧ CombinatoricsGraphNs26 u h_step_hyp_23472 h_step_hyp_8468 ∧ ConvexMeasureNs1540 𝔥 τ' ∧ submoduleAbsDef h_step_hyp_8468 τ' ⊆ submoduleAbsDef 𝔥 τ' ∧ finrankDef_12 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, matrixLinearDef_510, -⟩ := (h_step_hyp_13094 g τ).2.1 _ (adm τ mk.src)
    obtain ⟨h_step_hyp_23472, -, t, e, -⟩ := (h_step_hyp_48100 g _ τ).1 n
    obtain ⟨h_step_hyp_8468, t', r, d, matrix_linear_mem_lem_2820⟩ := matrix_linear_prop_lem_1382 g _ σ τ τ' u h_step_hyp_23472 absDef_436 h_step_hyp_43354 mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, h_norm_lt_hyp_10 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := matrix_linear_mem_lem_2820 1 one_pos x (by rw [e, ← matrixLinearDef_510]; exact hx)
    obtain ⟨n', e', d'⟩ := (h_eq_hyp_32 g h_step_hyp_8468 τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (h_step_hyp_13094 g x').2.2.1 h_step_hyp_8468 n'
    obtain ⟨combinatorics_graph_mem_lem_360, polynomialRingsDef_188, -, absSumDef_22, -⟩ := (h_step_hyp_13094 g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h_eq_hyp_32 g h_step_hyp_8468 τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h_eq_hyp_32 g 𝔥 x' combinatorics_graph_mem_lem_360).2.1 τ' (polynomialRingsDef_188 ▸ mem)
    have z := (h_norm_lt_hyp_22 g).2 x' (matrix_linear_eq_lem_12148 g σ x x' v mv cm)
    have le : finrankDef_12 h_step_hyp_23472 τ ≤ sd τ := (((h_eq_hyp_32 g h_step_hyp_23472 τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨h_step_hyp_23472, h_step_hyp_8468, 𝔥, t.1, e, t', (matrix_linear_prop_lem_1058 g _ σ τ τ' u h_step_hyp_23472 h_step_hyp_8468 absDef_436 h_step_hyp_43354 mk t t' r matrix_linear_mem_lem_2820).1, (absSumDef_22 τ').1 mem,
      by rw [e₂, ← polynomialRingsDef_188]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := det_eq_lem_278 σ τ τ' u mk
    ((h_step_hyp_13094 g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have sum_eq_lem_1098 : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨sum_eq_lem_1098, fun 𝔩 t => ?_⟩
  obtain ⟨h_step_hyp_27536, t', r, d, matrix_linear_mem_lem_2820⟩ := matrix_linear_prop_lem_1382 g _ σ τ τ' u 𝔩 absDef_436 h_step_hyp_43354 mk t
  obtain ⟨k, last⟩ := matrix_linear_prop_lem_1058 g _ σ τ τ' u 𝔩 h_step_hyp_27536 absDef_436 h_step_hyp_43354 mk t t' r matrix_linear_mem_lem_2820
  refine ⟨h_step_hyp_27536, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨h_step_hyp_23472, h_step_hyp_8468, 𝔥, n₀, e₀, t₀, k₀, a, s, polynomialRingsDef_188⟩ := det_eq_lem_278 σ τ τ' u mk
  have n' := ((h_step_hyp_13094 g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : submoduleAbsDef (submoduleDef_14 τ') τ' = submoduleAbsDef 𝔥 τ' :=
    (((h_eq_hyp_32 g _ τ' n').2.2.2.1 𝔥 ((h_step_hyp_13094 g τ').2.1 𝔥 a).1).2
      (submodule_exists_lem_20 (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (polynomialRingsDef_188.trans sum_eq_lem_1098.ge)
  have l1 : h_step_hyp_8468 ≤ submoduleDef_14 τ' := ((h_step_hyp_48100 g h_step_hyp_8468 τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have sqrtNormIntegralDef : 𝔩 ≤ h_step_hyp_23472 := ((h_step_hyp_48100 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ submodule_exists_lem_20 hl τ)
  have k₁ : CombinatoricsGraphNs26 u 𝔩 (h_step_hyp_27536 ⊓ h_step_hyp_8468 : Lie g) :=
    (matrix_linear_eq_lem_12938 g u mk.core_arithmetic_ne_zero_lem_468 (matrix_linear_exists_lem_62 c0 mk) 𝔩.toSubmodule h_step_hyp_27536.toSubmodule k).2.1 h_step_hyp_8468.toSubmodule
      fun N hN A hA => k₀ N hN A (sqrtNormIntegralDef hA)
  have := finrank_submodule_eq_lem_22 (inf_le_left : h_step_hyp_27536 ⊓ h_step_hyp_8468 ≤ h_step_hyp_27536) (r.le.trans (finrank_le_lem_230 c0 matrix_linear_eq_lem_12938 mk k₁))
  exact this ▸ inf_le_right.trans l1

end PolynomialRingsNs244
end MatrixLinearNs2372
