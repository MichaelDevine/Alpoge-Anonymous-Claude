module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1502ConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticAbs
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsZmod8
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.MatrixLinear.TopConeAbsEq1118Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart27

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs406
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.Full

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zmod_eq_lem_572 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (towerBound → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : towerBound → σ → ZMod m => core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974, ← ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_14, abs_eq_lem_178,
    hy g E hE]
  congr 1
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  rw [smul_comm, convex_measure_eq_lem_5350 g (Loc.convex_measure_eq_lem_7476 hE.1 fun o o' h => by rw [h])]
  rfl

private theorem convex_measure_eq_zero_lem_226 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {Z : towerBound → Γ}
    {Z' : towerBound → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : ConvexMeasureConeNs14 N) (h_step_hyp_60142 : ConvexMeasureConeNs2 Z N) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 N u = 0 := by
  have e := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN h_step_hyp_60142 (Chain2.zmod_eventually_lem_12 Z') hu
  rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at e

private theorem convex_measure_eq_lem_3184 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {Z : towerBound → Γ}
    {Z' : towerBound → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : ConvexMeasureConeNs14 N) (h_step_hyp_60142 : ConvexMeasureConeNs2 Z N) (ha : ConvexMeasureConeNs2 Z' a)
    (hM : ConvexMeasureConeNs2 Z' M) (hy : ConvexMeasureConeNs2 Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : ConvexMeasureConeNs2 Z' (M ⊞₂ y) := ConvexMeasureNs506.convex_measure_eq_lem_178 hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : tensorLiouvilleDef_126 y (N ⊞₂ M) ≤ tensorLiouvilleDef_126 y N + tensorLiouvilleDef_126 y M := by
      rw [convex_measure_eq_lem_500 y (N ⊞₂ M), CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN h_step_hyp_60142 hM hy, convex_measure_eq_lem_500 y N,
        convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 hy, convex_measure_eq_lem_500 M y]
      linarith
    have c2 : tensorLiouvilleDef_126 N (y ⊞₂ M) ≤ tensorLiouvilleDef_126 N y + tensorLiouvilleDef_126 N M := by
      rw [convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 (ConvexMeasureNs506.convex_measure_eq_lem_178 hy hM), convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 hy,
        convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.matrix_linear_eq_lem_12270 c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [convex_measure_eq_lem_5090 y M]
  rw [s1]
  have c1 : tensorLiouvilleDef_126 a (N ⊞₂ (M ⊞₂ y)) ≤ tensorLiouvilleDef_126 a N + tensorLiouvilleDef_126 a (M ⊞₂ y) := by
    rw [convex_measure_eq_lem_500 a (N ⊞₂ _), CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN h_step_hyp_60142 hz ha, convex_measure_eq_lem_500 a N,
      convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 ha, convex_measure_eq_lem_500 (M ⊞₂ y) a]
    linarith
  have c2 : tensorLiouvilleDef_126 N (a ⊞₂ (M ⊞₂ y)) ≤ tensorLiouvilleDef_126 N a + tensorLiouvilleDef_126 N (M ⊞₂ y) := by
    rw [convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 (ConvexMeasureNs506.convex_measure_eq_lem_178 ha hz), convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 ha, convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 hz]
    norm_num
  exact Top.matrix_linear_eq_lem_12270 c1 c2

private theorem convex_measure_eq_lem_4888 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {Z : towerBound → Γ}
    {Z' : towerBound → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : ConvexMeasureConeNs14 N) (h_step_hyp_60142 : ConvexMeasureConeNs2 Z N) (hu : ConvexMeasureConeNs2 Z' u)
    (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [convex_measure_eq_lem_5090 N u, convex_measure_eq_lem_5090 N v]
  refine core_arithmetic_mem_lem_1168 ?_
  rw [convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 (ConvexMeasureNs506.convex_measure_eq_lem_178 hu core_arithmetic_eq_lem_15176), convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 hu, convex_measure_eq_zero_lem_226 h hN h_step_hyp_60142 core_arithmetic_eq_lem_15176]
  norm_num

private theorem convex_measure_eq_lem_2974 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : towerBound → ∀ α, Γ α} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (θ : ℝ≥0) :
    coreArithmeticDef_1216 W (fun α o => Z o α) (fun _ => θ) = θ • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  have hI := (convex_measure_iff_lem_316 (E := fun α o => Z o α)).1 IsConvexMeasureExistsPred82
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, convex_measure_eq_lem_4372, zmod_exists_lem_20 W hI.2 fun α => (hI.1 α).1]

theorem convex_measure_eq_of_zmod_lem_96 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (h_exists_hyp_426 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {IsPolynomialRingsLePred180 IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m} {T : towerBound → ∀ α, Fin (q α / m)}
    (hE : MatrixLinearNs1134 (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o))) (h_le_hyp_7238 : Indep (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o)) T) (h_step_hyp_25448 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisExistsPred496 T))
    {x y : (towerBound → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => IsPolynomialRingsLePred180 o + IsArtinGaloisExistsPred496 o) ⊞₂ (core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 c.W' fun o => IsArtinGaloisExistsPred496 o α) ⊞₂ y IsArtinGaloisExistsPred496))
        (x IsPolynomialRingsLePred180 ⊞₂ (core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 c.W' fun o => IsArtinGaloisExistsPred496 o α) ⊞₂ y IsArtinGaloisExistsPred496)) =
      dist (c.convexMeasureDef_4 (x (fun o => IsPolynomialRingsLePred180 o + IsArtinGaloisExistsPred496 o)) ⊞₂
          (coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.convexMeasureDef_4 (y IsArtinGaloisExistsPred496)))
        (c.convexMeasureDef_4 (x IsPolynomialRingsLePred180) ⊞₂ (coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.convexMeasureDef_4 (y IsArtinGaloisExistsPred496))) := by
  classical
  obtain ⟨h_step_hyp_61078, h_step_hyp_24154, -⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨-, h_step_hyp_98, h_le_hyp_470⟩ := convex_measure_iff_lem_102.1 h_step_hyp_25448
  set Z' : towerBound → (σ → ZMod m) × (σ → ZMod m) := fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o) with hZ'
  have hind : Indep T Z' := h_le_hyp_7238.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : MatrixLinearNs1134 fun ω α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α) ω := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_25448 e
  have h_mem_hyp_3946 := (convex_measure_iff_lem_316 (E := fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))).1 hP
  have hM : core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 c.W' fun o => IsArtinGaloisExistsPred496 o α) = θ • IsMvpolyPolyIdealEqZeroPred12 c.W' IsArtinGaloisExistsPred496 :=
    convex_measure_eq_lem_2974 c.W' h_step_hyp_24154 θ
  have h_step_hyp_18170 : coreArithmeticDef_1216 c.W' (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ) =
      θ • IsMvpolyPolyIdealEqZeroPred12 c.W' IsArtinGaloisExistsPred496 ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, convex_measure_eq_lem_4372, zmod_exists_lem_20 c.W' h_mem_hyp_3946.2 fun α => (h_mem_hyp_3946.1 α).1]
    have e2 : IsMvpolyPolyIdealEqZeroPred12 c.W' (fun ω α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α) ω) = IsMvpolyPolyIdealEqZeroPred12 c.W' (mvpoly_poly_eq_lem_28 IsArtinGaloisExistsPred496 T) :=
      convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 IsArtinGaloisExistsPred496 T) fun p α => (p.1 α, p.2 α))
        (convex_measure_exists_lem_434 (fun ω α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (convex_measure_eq_zero_lem_1022 h_le_hyp_470).1, convex_measure_eq_lem_5054]
  have h_step_hyp_29990 : ConvexMeasureConeNs14 (θ • IsMvpolyPolyIdealEqZeroPred12 c.W' T) := ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 h_step_hyp_98.1) θ
  have h_step_hyp_60142 : ConvexMeasureConeNs2 T (θ • IsMvpolyPolyIdealEqZeroPred12 c.W' T) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_98.1) θ
  have hMf : ConvexMeasureConeNs2 Z' (θ • IsMvpolyPolyIdealEqZeroPred12 c.W' IsArtinGaloisExistsPred496) :=
    ConvexMeasureConeNs2.mono (ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_24154.1) θ) (convex_measure_exists_lem_434 Z' Prod.snd)
  have hyf : ConvexMeasureConeNs2 Z' (y IsArtinGaloisExistsPred496) := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hy h_step_hyp_24154) (convex_measure_exists_lem_434 Z' Prod.snd)
  have hx0 : ConvexMeasureConeNs2 Z' (x IsPolynomialRingsLePred180) := ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx h_step_hyp_61078) (convex_measure_exists_lem_434 Z' Prod.fst)
  have hx1 : ConvexMeasureConeNs2 Z' (x fun o => IsPolynomialRingsLePred180 o + IsArtinGaloisExistsPred496 o) :=
    ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem hx (ConvexMeasureNs1502.convex_measure_eq_lem_792 hE)) (convex_measure_exists_lem_434 Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) := fun α => (h_mem_hyp_3946.1 α).1
  rw [← convex_measure_exists_lem_82 W c hLP, ← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510, c.convex_measure_eq_lem_1636.dist_eq, h_step_hyp_18170, hM,
    convex_measure_eq_lem_3184 hind h_step_hyp_29990 h_step_hyp_60142 hx1 hMf hyf, convex_measure_eq_lem_3184 hind h_step_hyp_29990 h_step_hyp_60142 hx0 hMf hyf,
    convex_measure_eq_lem_4888 hind h_step_hyp_29990 h_step_hyp_60142 (ConvexMeasureNs506.convex_measure_eq_lem_178 hx1 (ConvexMeasureNs506.convex_measure_eq_lem_178 hMf hyf))
      (ConvexMeasureNs506.convex_measure_eq_lem_178 hx0 (ConvexMeasureNs506.convex_measure_eq_lem_178 hMf hyf))]

theorem convex_measure_prop_of_zmod_lem_212 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (h_exists_hyp_426 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : towerBound → ∀ α, ZMod (q α)} {IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m} {T : towerBound → ∀ α, Fin (q α / m)} (hX : MatrixLinearNs1134 X)
    (h_step_hyp_25448 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisExistsPred496 T))
    (h_step_hyp_61012 : CombinatoricsGraphNs454 (fun α => mvpoly_poly_eq_lem_28 (fun o => X o α) (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))))
    (hc : ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X o α) o ≠ core_arithmetic_iff_lem_206 (fun o => IsArtinGaloisExistsPred496 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (matrix_linear_iff_lem_194 : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (coreArithmeticDef_1216 W (fun α o => X o α) (fun _ => θ)) (coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := ((convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : MatrixLinearNs1134 fun ω α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α) ω := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_25448 e
  have hPα := ((convex_measure_iff_lem_316 (E := fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (IsMvpolyPolyIdealEqZeroPred12 W fun o => X o α) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))) ≤
      2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have val_fld_588 : MatrixLinearNs1134 (fun o (_ : Unit) => X o α) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (h_step_hyp_7040 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => IsArtinGaloisExistsPred496 o α) (fun o (_ : Unit) => T o α)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast matrix_linear_iff_lem_194 α) (by positivity)
    have h := AnalyticZeroFree.MatrixLinearNs30.log_card_le_of_zmod_lem (σ := Unit) (q := fun _ => q α) W val_fld_588 (m := m) h_eq_hyp_1298 (fun _ => hc α) h1
    have e1 : IsMvpolyPolyIdealEqZeroPred12 W (fun o (_ : Unit) => X o α) = IsMvpolyPolyIdealEqZeroPred12 W fun o => X o α :=
      convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (fun o => X o α) fun a (_ : Unit) => a) (convex_measure_exists_lem_434 (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => IsArtinGaloisExistsPred496 o α) (fun o (_ : Unit) => T o α)) =
        IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) :=
      convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => IsArtinGaloisExistsPred496 o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (coreArithmeticDef_1216 W (fun α o => X o α) (fun _ => θ)) (coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • IsMvpolyPolyIdealEqZeroPred12 W fun o => X o α) (θ • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))) := sum_le_lem_206 _ _ _
    _ = ∑ α, (θ : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 W fun o => X o α) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => tensor_liouville_eq_lem_858 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem log_sum_le_of_card_lem_2 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {m : ℕ}
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
  have h_step_hyp_98 : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have val_fld_5822 : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← h_step_hyp_98]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have matrix_linear_exists_lem_1318 : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have infPlaceFinPlaceDiscrDef : 0 ≤ Real.log (q α) := Real.log_nonneg polynomial_rings_eq_lem_774
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans val_fld_5822
    have complex_analytic_lt_lem_12 : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow matrix_linear_exists_lem_1318 ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have mvpoly_poly_tot_deg_le_lem_206 : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh infPlaceFinPlaceDiscrDef (by positivity)
    have h_step_hyp_36380 : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have h_le_hyp_10462 : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have core_arithmetic_prop_lem_2620 : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold artinGaloisDef_72
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := h_cont_hyp_160.trans val_fld_5822
  have h_step_hyp_27092 : (θ : ℝ) ≤ 1 / u := hθ.trans val_fld_5822
  have hs0 : 0 ≤ ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold artinGaloisDef_72; positivity
  have h_eq_hyp_7938 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * artinGaloisDef_72 ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul h_step_hyp_27092 (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs406
