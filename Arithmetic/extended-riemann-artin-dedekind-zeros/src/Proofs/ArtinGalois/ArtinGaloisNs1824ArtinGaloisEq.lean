module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
public import Proofs.CoreArithmetic.CoreArithmeticNs3136CardEq620
public import Proofs.ArtinGalois.ArtinGaloisNs1390ArtinGaloisInj
public import Proofs.ArtinGalois.ArtinGaloisNs344Abs246

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_808 {g : CoreArithmeticNs2422} {n R : ℕ} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : ArtinGaloisNs3010 g n R convexMeasureDef_462 ϑ) :
    C.convex_measure_ne_zero_lem_166 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).convex_measure_eq_lem_2594 k μ = 0
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.core_arithmetic_eq_zero_lem_604 τ i, if_neg (by omega)]

theorem artin_galois_eq_lem_10202 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {matrixDef_284 : ℕ} {B : ℝ} (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (a : ConvexMeasureNs884 L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : towerBound → 𝓞 L) :
    ℛ.matrix_linear_exists_lem_470 a q (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (y o)) = ℛ.matrix_linear_exists_lem_470 a q' (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q' (y o)) := by
  subst hq
  rfl

theorem artin_galois_eq_lem_2820 {w : CombinatoricsGraphNs232 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q t) = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q' t) := by
  subst hq
  rfl

theorem artin_galois_eq_lem_10210 {w : CombinatoricsGraphNs232 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : towerBound → 𝓞 L)
    (hu : MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q' (y o)) : MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (y o) := by
  subst hq
  exact hu

theorem artin_galois_eq_lem_1124 {w : CombinatoricsGraphNs232 L} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (top : towerBound → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [CoreArithmeticNs3528.small, hd, CoreArithmeticNs3528.absDef_412]
  rw [artin_galois_eq_lem_2820 (w := w) (show G.CoreArithmeticNs3984 k = G.CoreArithmeticNs3984 (G.n - (d + 1)) by rw [hk']), zmod_eq_lem_198]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {matrixDef_284 : ℕ} {B : ℝ}

theorem artin_galois_eq_lem_4910 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ)
    [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] {v v' : ℕ → towerBound → 𝓞 L} (core_arithmetic_eq_lem_15176 : ∀ j < G.n, v j = v' j) (h : ℕ) :
    artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v h = artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v' h := by
  unfold artinGaloisDef_720 core_arithmetic_prop_lem_1546
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [core_arithmetic_eq_lem_15176 j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem artin_galois_prop_lem_1874 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {c : ℕ} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L}
    {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462) (hT : ∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r))
    (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] (v : ℕ → towerBound → 𝓞 L)
    (hA : ∀ j < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 j) ∧ ConvexMeasureNs1540 w sc m (matrix_linear_eq_lem_11738 j))
    (hU : ∀ j < G.n, MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 v k (G.IsCoreArithmeticLtPred4 v h k))
      (artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 matrix_linear_eq_lem_11738 v h) := by
  obtain ⟨σ, hσ⟩ := CoreArithmeticNs3136.card_eq_lem_620 (Finset.range G.n)
  have h_step_hyp_12912 : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (CoreArithmeticNs3136.core_arithmetic_mem_lem_1098 hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.CoreArithmeticNs3984 (σ i) else matrix_linear_eq_lem_11738 (σ i)
  haveI polynomial_rings_eq_lem_1442 : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i) := fun i o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q i) (G.IsCoreArithmeticLtPred4 v h (σ i) o)
  have h_step_hyp_20834 : ∀ i, (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X i o)) = G.IsCoreArithmeticLtPred4 v h (σ i) := by
    intro i
    funext o
    show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q i) (G.IsCoreArithmeticLtPred4 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [artin_galois_eq_lem_2820 (show q i = G.CoreArithmeticNs3984 (σ i) from if_pos hi)]
      simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_pos hi, zmod_eq_lem_198]
    · rw [artin_galois_eq_lem_2820 (show q i = matrix_linear_eq_lem_11738 (σ i) from if_neg hi)]
      simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_neg hi]
      exact congrFun (hiv _ (h_step_hyp_12912 i)) o
  have hunif : ∀ i, MatrixLinearNs1134 (X i) := by
    intro i
    show MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q i) (G.IsCoreArithmeticLtPred4 v h (σ i) o)
    by_cases hi : σ i < h
    · refine artin_galois_eq_lem_10210 (show q i = G.CoreArithmeticNs3984 (σ i) from if_pos hi) _ ?_
      have e : (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 (σ i)) (G.IsCoreArithmeticLtPred4 v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_pos hi, zmod_eq_lem_198]
      rw [e]
      exact G.artin_galois_eq_lem_5580 (h_step_hyp_12912 i)
    · refine artin_galois_eq_lem_10210 (show q i = matrix_linear_eq_lem_11738 (σ i) from if_neg hi) _ ?_
      simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_neg hi]
      exact hU _ (h_step_hyp_12912 i)
  have hadm : ∀ i, ConvexMeasureNs1540 w sc m (q i) := fun i => by
    show ConvexMeasureNs1540 w sc m (ite _ _ _)
    split
    · exact (hA _ (h_step_hyp_12912 i)).1
    · exact (hA _ (h_step_hyp_12912 i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.prop_fld_2346 m (fun i => C.convex_measure_ne_zero_lem_166 (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have matrix_linear_exists_lem_288 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => (1 : ℝ≥0) • ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - σ i)) (q i) (X i)) =
      artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 matrix_linear_eq_lem_11738 v h := by
    show _ = core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j => if j < h then ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (G.CoreArithmeticNs3984 j) (G.X j)
      else ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - j)) (matrix_linear_eq_lem_11738 j) fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o)
    rw [CoreArithmeticNs3136.core_arithmetic_eq_lem_17270 hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.matrix_linear_exists_lem_470 (C.convex_measure_ne_zero_lem_166 (G.n - σ i)) (q i) (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (q i) (G.IsCoreArithmeticLtPred4 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, artin_galois_eq_lem_10202 ℛ _ (show q i = G.CoreArithmeticNs3984 (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_pos hi, zmod_eq_lem_198]
    · rw [if_neg hi, artin_galois_eq_lem_10202 ℛ _ (show q i = matrix_linear_eq_lem_11738 (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_neg hi]
  rw [← matrix_linear_exists_lem_288]
  refine ArtinGaloisNs1390.artin_galois_prop_of_inj_lem_18 (fun i => G.val_iff_lem_8 k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact CoreArithmeticNs3136.inj_prop_lem_68 hσ (G.core_arithmetic_iff_lem_1022 hk (h_step_hyp_12912 i).le (h_step_hyp_12912 j).le hij)
  · intro i τ
    show C.convex_measure_ne_zero_lem_166 (G.n - G.absDef_46 k (G.val_iff_lem_8 k hk (σ i))) τ = (1 : ℝ≥0) • C.convex_measure_ne_zero_lem_166 (G.n - σ i) τ
    rw [G.artin_galois_lt_lem_918 hk (h_step_hyp_12912 i).le, one_smul]
  · intro α hα τ
    show C.convex_measure_ne_zero_lem_166 (G.n - G.absDef_46 k α) τ = 0
    by_cases hlt : G.absDef_46 k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := CoreArithmeticNs3136.core_arithmetic_exists_lem_1124 hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.artin_galois_eq_lem_5400 hk α hlt])
    · rw [show G.n - G.absDef_46 k α = 0 by omega, artin_galois_eq_zero_lem_808]
      rfl
  · intro p
    rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn]
    exact (C.S _ _).measurable_lt_lem_22 fun i => C.val_le_lem_24 _ _ i
  · intro i
    rw [G.core_arithmetic_eq_lem_8484 v hk h1 h2 (h_step_hyp_12912 i).le]
    exact (h_step_hyp_20834 i).symm

theorem artin_galois_prop_lem_702 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {c : ℕ} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L}
    {cp : ArtinGaloisStruct10 w.toExt} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462)
    (hT : ∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] (v : ℕ → towerBound → 𝓞 L)
    (hA : ∀ j < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 j) ∧ ConvexMeasureNs1540 w sc m (matrix_linear_eq_lem_11738 j))
    (hU : ∀ j < G.n, MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o))) = v j)
    (h_lt_hyp_570 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 v k (w.artinGaloisDef_1058 1 (G.X k))) x →
      w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 v k (v k)) x' →
      dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.nu_2 (g.β.toNNReal • artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 matrix_linear_eq_lem_11738 v 0)) (S.nu_2 (g.β.toNNReal • artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 matrix_linear_eq_lem_11738 v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine artin_galois_le_lem_458 S g.β.toNNReal ℛ G C.convex_measure_ne_zero_lem_166 matrix_linear_eq_lem_11738 v (g.β / sc.T) fun k hk => ?_
  have hx := artin_galois_prop_lem_1874 ℛ G C hm1 hmn hF hT matrix_linear_eq_lem_11738 v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := artin_galois_prop_lem_1874 ℛ G C hm1 hmn hF hT matrix_linear_eq_lem_11738 v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.IsCoreArithmeticLtPred4 v (k + 1) k = w.artinGaloisDef_1058 1 (G.X k) := by
    simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, if_pos (Nat.lt_succ_self k)]
  have e2 : G.IsCoreArithmeticLtPred4 v k k = v k := by simp only [CoreArithmeticNs3528.IsCoreArithmeticLtPred4, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact h_lt_hyp_570 k hk _ _ hx hx'

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824

namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3322 (c : ℕ) (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p₀ : CoreArithmeticNs226 L)
    (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (m : ℕ)
    (C : ArtinGaloisNs3010 g m G.n convexMeasureDef_462 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (matrixDef_284 : ℕ) (B : ℝ) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) :
    1 ≤ m → m ≤ sc.n → ArtinGaloisStruct632 w G c (CoreArithmeticNs3364.depth sc m) g p₀ convexMeasureDef_462 → (∀ r ≤ G.n, ArtinGaloisNs2378 w sc matrixDef_284 B m (C.convex_measure_ne_zero_lem_166 r)) →
    (∀ k < G.n, ConvexMeasureNs1540 w sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 G.matrix_linear_mem_of_mvpoly_poly_lem_134 k (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.nu_2 (g.β.toNNReal • artinGaloisDef_1390 ℛ G C.convex_measure_ne_zero_lem_166)) (S.nu_2 (g.β.toNNReal • artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166)) ≤
        G.n * g.β / sc.T) ∧
    ∀ ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' ComplexAnalyticNs166) k (w.artinGaloisDef_1058 1 (G.X k))) x →
        w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (artinGaloisDef_242 G C k) (G.IsCoreArithmeticLePred182 (artinGaloisDef_222 w G c' ComplexAnalyticNs166) k ((artinGaloisDef_222 w G c' ComplexAnalyticNs166) k)) x' →
        dist (S.nu_2 (g.β.toNNReal • x')) (S.nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.nu_2 (g.β.toNNReal • artinGaloisDef_720 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (G.small (zmodDef_248 w c' ComplexAnalyticNs166)) 0))
          (S.nu_2 (g.β.toNNReal • artinGaloisDef_1188 ℛ G C.convex_measure_ne_zero_lem_166)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun h_lt_hyp_570 => ?_, fun ComplexAnalyticNs166 h_supp_mem_hyp_58 c' hc' h_lt_hyp_570 => ?_⟩
  · rw [← artin_galois_eq_lem_400 ℛ G C.convex_measure_ne_zero_lem_166, ← artin_galois_eq_lem_5242 ℛ G C.convex_measure_ne_zero_lem_166 G.M G.matrix_linear_mem_of_mvpoly_poly_lem_134]
    exact artin_galois_prop_lem_702 ℛ G S C hm1 hmn hF hT G.M G.matrix_linear_mem_of_mvpoly_poly_lem_134 hA (fun j hj => G.core_arithmetic_le_lem_5482 hj.le)
      (fun j hj => G.core_arithmetic_le_lem_558 hj.le) h_lt_hyp_570
  · have e : ∀ j < G.n, artinGaloisDef_222 w G c' ComplexAnalyticNs166 j = G.small (zmodDef_248 w c' ComplexAnalyticNs166) j := fun j hj => by
      unfold artinGaloisDef_222
      rw [if_neg hj.ne]
    rw [artin_galois_eq_lem_4910 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (fun j hj => (e j hj).symm) 0, ← artin_galois_eq_lem_5242 ℛ G C.convex_measure_ne_zero_lem_166 G.CoreArithmeticNs3984 (artinGaloisDef_222 w G c' ComplexAnalyticNs166)]
    refine artin_galois_prop_lem_702 ℛ G S C hm1 hmn hF hT G.CoreArithmeticNs3984 (artinGaloisDef_222 w G c' ComplexAnalyticNs166) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) h_lt_hyp_570
    · rw [e j hj]
      exact (convex_measure_iff_lem_316.1 (ArtinGaloisNs2826.artin_galois_eq_lem_3222 w G ComplexAnalyticNs166 h_supp_mem_hyp_58 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact artin_galois_eq_lem_1124 G (zmodDef_248 w c' ComplexAnalyticNs166) hj

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
