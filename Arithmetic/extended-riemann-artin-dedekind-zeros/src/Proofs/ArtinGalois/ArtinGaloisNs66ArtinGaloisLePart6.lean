module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs3010
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois1530
public import Proofs.ArtinGalois.FieldAbs364
public import Proofs.ArtinGalois.ArtinGaloisNs2826ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.CoreArithmeticNs3528ArtinGalois108

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3166 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p₀ : CoreArithmeticNs226 L)
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (m : ℕ)
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixDef_284 : ℕ) (B : ℝ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B),
    1 ≤ m → m ≤ sc.n → IsCardLePred112 c₀ w S → ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462 →
    (∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) →
    (∀ k < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 w sc m (G.M k)) →
      dist (S.nu_2 (g.β.toNNReal • artinGaloisDef_1390 ℛ G C.convex_measure_ne_zero_lem_166)) (S.nu_2 (g.β.toNNReal • artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := ArtinGaloisNs1824.artin_galois_le_lem_2494 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (ArtinGaloisNs1824.artin_galois_le_lem_3322 c w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hR hF hT hA k hk).1

theorem artin_galois_le_lem_584 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p₀ : CoreArithmeticNs226 L)
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (m : ℕ)
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixDef_284 : ℕ) (B : ℝ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B),
    1 ≤ m → m ≤ sc.n → IsCardLePred112 c₀ w S → ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462 →
    (∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) →
    (∀ k < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 w sc m (G.M k)) →
    ∀ ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) →
    ∀ γ : convexMeasureDef_312, (∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 ComplexAnalyticNs166 o) →
      dist (S.nu_2 (g.β.toNNReal • (γ • artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166))) (S.nu_2 (g.β.toNNReal • artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := ArtinGaloisNs1824.artin_galois_le_lem_2494 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hR hF hT hA ComplexAnalyticNs166 h_supp_mem_hyp_58 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with core_arithmetic_le_lem_1142 | hnpos
  · have h0 : artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166 = 0 := by simp [artinGaloisDef_1188, core_arithmetic_le_lem_1142, core_arithmetic_prop_lem_1546]
    rw [h0, convex_measure_eq_zero_lem_972]
    simp [core_arithmetic_le_lem_1142]
  have complexAnalyticDef_134 : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s u' := by
    intro s u u' h
    unfold core_arithmetic_prop_lem_1546
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, h_step_hyp_7804, h_step_hyp_13934⟩ := ArtinGaloisNs1824.artin_galois_prop_of_card_lem_98 w G ComplexAnalyticNs166 h_supp_mem_hyp_58
  let ν : w.W.M.F → S.X := fun y => S.nu_2 (g.β.toNNReal • y)
  have h_step_hyp_44990 : ∀ (h : convexMeasureDef_312) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.nu_2 (g.β.toNNReal • h • y) = h • S.nu_2 (g.β.toNNReal • y)
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_4068]
    exact ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_2948 S h (g.β.toNNReal • y)
  let x₀ := artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166
  let S₀ := ArtinGaloisNs1824.artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (ArtinGaloisNs1824.zmodDef_248 w 0 ComplexAnalyticNs166)) 0
  let S₁ := ArtinGaloisNs1824.artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (ArtinGaloisNs1824.zmodDef_248 w 1 ComplexAnalyticNs166)) 0
  let P₁ := core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j => ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (G.X j)))
  have h_step_hyp_592 : G.small (ArtinGaloisNs1824.zmodDef_248 w 0 ComplexAnalyticNs166) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [ArtinGaloisNs1824.zmodDef_248]
  have h_step_hyp_36928 : ∀ j < G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have h_eq_hyp_2056 : γ₀ • x₀ = S₀ := by
    show γ₀ • core_arithmetic_prop_lem_1546 _ _ = ArtinGaloisNs1824.artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (ArtinGaloisNs1824.zmodDef_248 w 0 ComplexAnalyticNs166)) 0
    rw [abs_eq_lem_178, ArtinGaloisNs1824.artin_galois_eq_lem_4112]
    refine complexAnalyticDef_134 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (h_step_hyp_36928 j hj') (hA j hj').1 γ₀ (G.X j) (G.artin_galois_eq_lem_5580 hj'), h_step_hyp_7804 j hj', h_step_hyp_592]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [abs_eq_lem_178, abs_eq_lem_178]
    refine complexAnalyticDef_134 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.artin_galois_eq_lem_5580 hj'
    rw [ℛ.eqv (h_step_hyp_36928 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (h_step_hyp_36928 j hj') (hA j hj').1 γ₀ _ (hu.convex_measure_eq_lem_1760 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_eq_hyp_2056, h_step_hyp_44990 γ₀ (γ • x₀), h_step_hyp_44990 γ₀ x₀]
    exact ((S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convex_measure_eq_lem_5640 γ₀).dist_eq _ _).symm
  have h_step_hyp_47216 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (ArtinGaloisNs1824.artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (ArtinGaloisNs1824.zmodDef_248 w c' ComplexAnalyticNs166)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (ArtinGaloisNs1824.artin_galois_le_lem_3322 c w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hF hT hA).2 ComplexAnalyticNs166 h_supp_mem_hyp_58 c' hc'
      fun k hk => (hc w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hR hF hT hA k hk).2 ComplexAnalyticNs166 h_supp_mem_hyp_58 c' hc'
  have h_eq_hyp_2426 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    ArtinGaloisNs1824.artin_galois_le_lem_402 c w cp p₀ S sc g convexMeasureDef_462 G m C matrixDef_284 B ℛ hm1 hmn hF hT hA hnpos ComplexAnalyticNs166 h_supp_mem_hyp_58 γ γ₀ hγ h_step_hyp_13934
  have h1 := h_step_hyp_47216 1 (Or.inr rfl)
  have h0 := h_step_hyp_47216 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have h_lt_hyp_316 : 0 ≤ g.β := g.val_fld_5168.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add h_eq_hyp_2426 h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_hyp_316]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ArtinDedekindLSeries.ArtinGaloisNs66
