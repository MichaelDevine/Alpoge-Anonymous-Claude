import Proofs.PolynomialRings.ArtinGaloisNs2112PolynomialRingsEq
import Proofs.PolynomialRings.ArtinGaloisNs2112ArtinGaloisEq

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height
open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894 Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

namespace Arithmetic2.ArtinGaloisNs2112

theorem witt_subspace_eq_lem_94 : WittSubspaceNs280 := by
  classical
  intro h_step_hyp_26284 artin_galois_eq_lem_3864 smooth h_step_hyp_42394 absDef_104 h_step_hyp_23910 L K _ _ _ _ _ X Δ n E Y mvpoly_poly_submodule_exists_lem_6 hgt
  have h_step_hyp_4128 : IsArtinGaloisEqPred2 X := mvpoly_poly_submodule_exists_lem_6.2.1
  obtain ⟨h_step_hyp_36436, p, -, h_eq_hyp_6414, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((h_step_hyp_26284 L K X Δ n mvpoly_poly_submodule_exists_lem_6).2 E p h_step_hyp_36436 h_eq_hyp_6414).1 hgt
  have h_step_hyp_26934 : Δ.IsFinPlaceEqZeroPred m (fun a => (τ a : K)) fun i => (f i : K) := (artin_galois_eq_lem_3864 L K X Δ n p m _ _ mvpoly_poly_submodule_exists_lem_6).1 htf
  obtain ⟨r, t, CoreArithmeticNs4008, G₀, hti, hT₀, hbound⟩ :=
    polynomial_rings_eq_lem_3652 h_step_hyp_42394 L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) h_eq_hyp_6414 h_step_hyp_26934
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, h_nonempty_hyp_28, hbo⟩ := absDef_104 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_step_hyp_4128
  let IsDiffOnDiffCardEqZeroPred : Finset K := CoreArithmeticNs4008 ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun matrix_det_prod_ne_zero_lem : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2))
  obtain ⟨A₁, hA₁⟩ := h_step_hyp_42394 L K (Set.range X.x) IsDiffOnDiffCardEqZeroPred
  refine ⟨G, g, A₀ ∪ A₁, hG, h_nonempty_hyp_28, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps h_le_hyp_2732 => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_eq_hyp_1884 := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have h_step_hyp_50860 : ∀ a ∈ IsDiffOnDiffCardEqZeroPred, a ∈ artinGaloisDef_1174 X F := fun a ha =>
    artin_galois_mem_lem_800 ((h_eq_hyp_1884 a ha).1 (by rw [X.adjoin_x]; trivial))
  obtain ⟨B, φ, prop_fld_860⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : CoreArithmeticNs62 K F := ⟨B, φ⟩ with hs
  have h_step_hyp_59086 : ArtinGaloisNs2552 X s.A s.φ y := prop_fld_860
  obtain ⟨T, h_eq_hyp_5438, h_mem_hyp_1064⟩ := h_step_hyp_23910 F S
  have matrix_linear_eq_lem_10524 : ArtinGaloisNs2166 Δ T y := h_mem_hyp_1064 L K X Δ y hcp
  set z := comp (artinGaloisDef_1066 F) s with hz
  have h_mem_hyp_1534 : ∀ a ∈ s.A, a ∈ z.A := fun a ha => polynomial_rings_iff_lem_332.2 ⟨ha, Subring.mem_top _⟩
  have witt_subspace_prop_lem_538 : ∀ a, z.val a = s.val a := fun a => by rw [hz, polynomial_rings_mem_lem_616, artin_galois_eq_lem_8948]
  have h_step_hyp_58940 : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsCoreArithmeticIffPred6.ArtinGaloisNs20 z w := fun w hw =>
    artin_galois_eq_lem_10066 L K X Δ F F s (artinGaloisDef_1066 F) y T w h_step_hyp_59086 matrix_linear_eq_lem_10524 (artin_galois_eq_lem_3840 F)
      (fun j l => h_step_hyp_50860 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [artin_galois_eq_lem_8948]; exact hw c hc⟩)
  have h_exists_hyp_268 : WittSubspaceNs904.IsPolynomialRingsEqZeroPred22 z CoreArithmeticNs4008 := fun a ha => by
    rcases h_step_hyp_59086.1 a (h_step_hyp_50860 a (by simp [IsDiffOnDiffCardEqZeroPred, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (h_mem_hyp_1534 a h)
    · exact Or.inr ⟨h_mem_hyp_1534 _ h, by rw [witt_subspace_prop_lem_538, polynomial_rings_eq_lem_4206 s h]; exact h0⟩
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_53192, h_step_hyp_6890⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 prop_fld_860 hmaps h_le_hyp_2732
  have h_mem_hyp_2738 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => h_mem_hyp_1534 _ (h_step_hyp_53192 a ha (h_step_hyp_50860 _ (by simp [IsDiffOnDiffCardEqZeroPred, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact h_mem_hyp_1534 _ (h_step_hyp_59086.val_iff_lem_102 (q : F)).1
  have h_ne_zero_hyp_1616 : Q 0 ≠ 0 := fun h => h_ne_zero_hyp_604 (by simp [h])
  have core_arithmetic_eq_lem_15176 : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := h_step_hyp_6890 i (h_step_hyp_50860 _ (by simp [IsDiffOnDiffCardEqZeroPred]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, polynomial_rings_eq_lem_4206 s h]; exact hQi)
    rw [e1, witt_subspace_prop_lem_538, e2, mul_div_cancel_left₀ _ h_ne_zero_hyp_1616]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := discr_abs_le_lem_22 F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (ideal_norm_ideal_ne_of_fin_place_lem w).le
  have h_log_height_sum_le_hyp_4 : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact h_eq_hyp_5438
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_abs_hyp_36 : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd h_exists_hyp_268 h_mem_hyp_2738 hq h_step_hyp_58940 (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [core_arithmetic_eq_lem_15176] at h1
    have h_step_hyp_61424 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have h_log_le_hyp_1170 : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_step_hyp_61424
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left h_log_le_hyp_1170 (abs_nonneg _)
      _ = _ := by ring
  have h_eq_hyp_7032 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [h_eq_hyp_7032]
        exact logHeight_smul_eq_logHeight _ h_ne_zero_hyp_1616
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := WittSubspaceNs904.PolynomialRingsNs1794.log_height_sum_le_lem_16 _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Arithmetic2.ArtinGaloisNs2112
