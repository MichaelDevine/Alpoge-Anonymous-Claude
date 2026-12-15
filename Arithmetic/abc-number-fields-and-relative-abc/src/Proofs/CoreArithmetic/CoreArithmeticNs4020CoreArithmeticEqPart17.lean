import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

private theorem core_arithmetic_eq_lem_16544 {x : ConvexMeasureNs1340 W j} (hx : ConvexMeasureStruct116 x) : ConvexMeasureStruct116 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (inj_zmod_eq_lem_18 (Nat.le_succ j)), fun _ hE =>
      hx.coreArithmeticDef_824 _ (hE.comp (inj_zmod_eq_lem_18 (Nat.le_succ j)))⟩

private theorem core_arithmetic_eq_lem_25438 (x : ConvexMeasureNs1340 W j) : convexMeasureDef_394 x = pre 1 x := funext fun L => by simp [convexMeasureDef_394, pre]

private theorem core_arithmetic_eq_lem_14786 (x : ConvexMeasureNs1340 W j) : (convexMeasureDef_394 x).up (j + 1 + 1) = convexMeasureDef_394 (x.up (j + 1)) :=
  funext fun L => by
  have low : zmodZmodDef_58 p 0 ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef_58 p 0 ∘ L :=
      funext fun ω => zmod_eq_lem_558 (by omega) (by omega) _
  have high : zmodZmodDef_138 p j ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef p j ∘ zmodZmodDef_138 p (j + 1) ∘ L :=
    funext fun ω => (CombinatoricsGraphVarNs.combinatorics_graph_eq_of_zmod_lem_108 (Nat.le_succ j) _).symm
  simp only [ConvexMeasureNs1340.up, convexMeasureDef_394, low, high]

theorem core_arithmetic_eq_lem_17272 (h_step_hyp_36384 : IsPrimeEqPred74) (h_step_hyp_8612 : IsPrimeEqPred72) :
    IsPrimeLePred72 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨IsCombinatoricsGraphLePred60, h_step_hyp_55462, euclid_norm_eq_lem_8⟩, ⟨lx, h_step_hyp_3560, lq⟩, split⟩ := h
  have one : ∀ {k} {y : ConvexMeasureNs1340 W k}, Le y (IsMvpolyPolyIdealEqZeroPred12 W) → Le y fun E => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E := fun hy => by
    simpa using hy
  have h_step_hyp_9448 := h_step_hyp_8612 IsCombinatoricsGraphLePred60 (one lx)
  have h_eq_hyp_6840 := h_step_hyp_8612 h_step_hyp_55462 (one h_step_hyp_3560)
  have convex_measure_prop_of_zmod_lem_244 := h_step_hyp_8612 euclid_norm_eq_lem_8 lq
  have nu := core_arithmetic_eq_lem_16544 h_step_hyp_55462
  refine ⟨⟨core_arithmetic_eq_lem_25438 x ▸ h_step_hyp_9448.1, core_arithmetic_eq_lem_25438 x' ▸ h_eq_hyp_6840.1, convex_measure_prop_of_zmod_lem_244.1⟩, ⟨?_, ?_, convex_measure_prop_of_zmod_lem_244.2.1⟩, ?_⟩
  · rw [core_arithmetic_eq_lem_25438]
    simpa using h_step_hyp_9448.2.1
  · rw [core_arithmetic_eq_lem_25438]
    simpa using h_eq_hyp_6840.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂))
      (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂))) :=
    (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hA ((zmod_exists_of_bij_lem (j + 1)).prodMap
        (zmod_exists_of_bij_lem (j + 1)))).comp
      (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := convex_measure_iff_lem_102.1 all
  have h_step_hyp_48534 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂))
      (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂))) Z :=
    hi.mono (CombinatoricsGraphVarNs.convex_measure_exists_lem_434 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((zmodZmodDef_58 p 0 a.1, zmodZmodDef_58 p 0 a.2), (zmodZmodDef_138 p (j + 1) a.1, zmodZmodDef_138 p (j + 1) a.2)))
          (mvpoly_poly_eq_lem_28 A₁ A₂)) fun _ _ e => e
  have h_step_hyp_28710 := convex_measure_ne_lem_56 hNB h_step_hyp_48534
  have h_step_hyp_11636 := ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_48534 (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_44072 : IsConvexMeasureEqPred184 (zmodZmodDef_138 p (j + 1) ∘ A₁) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_step_hyp_63404 : IsConvexMeasureEqPred184 (zmodZmodDef_138 p (j + 1) ∘ A₂) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_step_hyp_41990 : ∀ (y : ConvexMeasureNs1340 W (j + 1)), ConvexMeasureStruct116 y → ∀ s : ℤ,
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z)
              (y (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hB s)).1).mono (convex_measure_eq_lem_2946 h_step_hyp_44072 h_step_hyp_63404 s)
  have h_eq_hyp_6576 := (nu.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hB).2.1).mono h_step_hyp_63404
  have complex_analytic_mem_lem_166 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_1862 : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z)
      ((l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1)
          (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => convex_measure_eq_lem_178 (convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 (h_step_hyp_41990 x IsCombinatoricsGraphLePred60 _) l) (convex_measure_eq_lem_7566 h_eq_hyp_6576 l)) (complex_analytic_mem_lem_166 v)
  have label : ∀ v : Fin 3, (l • convexMeasureDef_394 x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (convexMeasureDef_394 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂
        ((l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1)
            (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [core_arithmetic_eq_lem_14786, core_arithmetic_eq_lem_25438, core_arithmetic_eq_lem_25438, ← convex_measure_eq_lem_5054, h_step_hyp_36384 IsCombinatoricsGraphLePred60 (one lx) nu A₁ A₂ hA,
        one_smul, convex_measure_eq_lem_5054, convex_measure_eq_lem_5054]
    exact (convex_measure_eq_lem_3186 h_step_hyp_28710 ((convex_measure_eq_lem_3042 hN.1).smul l) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hN.1) l)
      (convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 (h_step_hyp_41990 x IsCombinatoricsGraphLePred60 _) l) (convex_measure_eq_lem_7566 h_eq_hyp_6576 l)) (complex_analytic_mem_lem_166 v)).2.symm
  have h_eq_hyp_8614 : (IsConvexMeasureLePred26 θ fun v => (l • convexMeasureDef_394 x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (convexMeasureDef_394 x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂ IsConvexMeasureLePred26 θ fun v =>
        (l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1)
            (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have IsCombinatoricsGraphLtPred14 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [IsConvexMeasureLePred26, convex_measure_eq_of_inj_zmod_lem_14 (inj_zmod_mem_lem hp) hN h_step_hyp_28710 h_step_hyp_1862 l 6, Nat.cast_ofNat,
      convex_measure_eq_lem_570 hN h_step_hyp_28710 (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) h_step_hyp_1862 6) weight, IsCombinatoricsGraphLtPred14]
  have h_step_hyp_58914 : (pre R q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • (convexMeasureDef_394 x').up (j + 1 + 1) A₂) ⊞₂ IsConvexMeasureLePred26 θ c =
      R • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂
        ((q (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ IsConvexMeasureLePred26 θ c) := by
    have matrixDef_808 : R • convexMeasureDef_394 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [convexMeasureDef_394, pre, convex_measure_eq_lem_5054]
    rw [core_arithmetic_eq_lem_14786, matrixDef_808, h_step_hyp_36384 euclid_norm_eq_lem_8 lq (ConvexMeasureNs878.core_arithmetic_eq_lem_6528 nu R) A₁ A₂ hA 6]
    exact (convex_measure_eq_lem_3186 h_step_hyp_28710 ((convex_measure_eq_lem_3042 hN.1).smul R) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hN.1) R)
      (convex_measure_eq_lem_178 (h_step_hyp_41990 q euclid_norm_eq_lem_8 6) (convex_measure_eq_lem_7566 h_eq_hyp_6576 R)) (convex_measure_prop_lem_1080 hp h_step_hyp_28710.2.1 complex_analytic_mem_lem_166 θ)).2.symm
  rw [h_eq_hyp_8614, h_step_hyp_58914]
  exact (pow_le_pow_left₀ dist_nonneg (ConvexMeasureNs1908.core_arithmetic_ne_zero_lem_660 _ _ _) 2).trans
      (split _ _ Z c hB h_step_hyp_11636 hc)

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

private theorem core_arithmetic_eq_lem_6256 {α β : Type} [Fintype α] [Fintype β] {V : towerBound → α} (h : MatrixLinearNs1134 V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : MatrixLinearNs1134 fun ω => f (V ω) :=
  CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem core_arithmetic_eq_lem_6144 {Γ Δ : Type} {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
    {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y)
    (hy' : ConvexMeasureConeNs2 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [convex_measure_eq_lem_5090 y' (x ⊞₂ y), (convex_measure_eq_lem_3186 h hN hx hy hy').2]

theorem core_arithmetic_eq_lem_13902 : IsPrimeLePred50 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1))) hE.1
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_78 (p := p) j
  have four : MatrixLinearNs1134 fun ω => ((zmodZmodDef_58 p 0 (E ω), zmodZmodDef_58 p 0 (E' ω)), (zmodZmodDef_138 p j (E ω), zmodZmodDef_138 p j (E' ω))) :=
    (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 u ((zmod_exists_of_bij_lem j).prodMap (zmod_exists_of_bij_lem j))).comp
      (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  let N : towerBound → ZMod p := zmodZmodDef_58 p 0 ∘ E
  let N' : towerBound → ZMod p := zmodZmodDef_58 p 0 ∘ E'
  let L : towerBound → ZMod (p ^ j) := zmodZmodDef_138 p j ∘ E
  let L' : towerBound → ZMod (p ^ j) := zmodZmodDef_138 p j ∘ E'
  let S : towerBound → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S))) :=
      core_arithmetic_eq_lem_6256 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 S L'))) :=
      core_arithmetic_eq_lem_6256 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L L'))) := core_arithmetic_eq_lem_6256 four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_step_hyp_52252, hA₁, iA⟩ := convex_measure_iff_lem_102.1 hA
  obtain ⟨h_step_hyp_40008, hA₂, h_step_hyp_52014⟩ := convex_measure_iff_lem_102.1 hA₁
  obtain ⟨h_step_hyp_4218, uS, -⟩ := convex_measure_iff_lem_102.1 hA₂
  obtain ⟨-, hB₁, abs_mem_lem_250⟩ := convex_measure_iff_lem_102.1 hB
  obtain ⟨-, -, iB'⟩ := convex_measure_iff_lem_102.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := convex_measure_iff_lem_102.1 hC
  obtain ⟨-, h_step_hyp_37756, h_step_hyp_43456⟩ := convex_measure_iff_lem_102.1 hC₁
  obtain ⟨h_step_hyp_19166, -, h_eq_hyp_8396⟩ := convex_measure_iff_lem_102.1 (CombinatoricsGraphVarNs.convex_measure_eq_lem_792 u)
  have h_step_hyp_31864 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N' fun ω => E ω + E' ω) (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N S)) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (zmod_exists_of_bij_lem j).1 ?_⟩
    simp only [Prod.mk.injEq, zmod_eq_lem_190, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_step_hyp_62340 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N S)) (mvpoly_poly_eq_lem_28 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (zmodZmodDef_58 p 0) e.2
    have h := congrArg (zmodZmodDef_138 p j) e.2
    rw [zmod_eq_lem_190, zmod_eq_lem_190, e.1] at d
    have coreArithmeticDef_782 := add_right_cancel d
    rw [hκ, hκ, e.1, coreArithmeticDef_782] at h
    exact ⟨e.1, coreArithmeticDef_782, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (convex_measure_eq_lem_1760 g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_step_hyp_462 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (convex_measure_iff_lem_102 (E := zmodZmodDef_58 p 0 ∘ E) (E' := zmodZmodDef_138 p j ∘ E)).1
      (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hE (zmod_exists_of_bij_lem j))
    show g • ρ • pre R q E = ρ • pre R q (convex_measure_eq_lem_1760 g E)
    rw [smul_comm, pre, pre, convex_measure_eq_lem_3814, smul_comm g R, convex_measure_eq_lem_5350 g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := IsMvpolyPolyIdealEqZeroPred12 W N'
  set Q := ρ • q L'
  set F' := l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω with hF'
  have sum_le_lem_288 : ConvexMeasureConeNs14 a := convex_measure_eq_lem_3042 h_step_hyp_40008.1
  have fa : ConvexMeasureConeNs2 N' a := convex_measure_eq_lem_6708 h_step_hyp_40008.1
  have nb : ConvexMeasureConeNs14 (l • IsMvpolyPolyIdealEqZeroPred12 W N) := (convex_measure_eq_lem_3042 h_step_hyp_52252.1).smul l
  have fb : ConvexMeasureConeNs2 N (l • IsMvpolyPolyIdealEqZeroPred12 W N) := (closed_abs_eq_lem_2 N).1.smul l _ (convex_measure_eq_lem_6708 h_step_hyp_52252.1)
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ConvexMeasureConeNs2 S (l • IsMvpolyPolyIdealEqZeroPred12 W S) := (closed_abs_eq_lem_2 S).1.smul l _ (convex_measure_eq_lem_6708 uS.1)
  have mvpolyPolyProdDef_12 : ConvexMeasureConeNs2 L' Q := (closed_abs_eq_lem_2 L').1.smul ρ _ (hq.eqv.polynomial_rings_exists_lem h_step_hyp_4218)
  have h_step_hyp_52440 : ConvexMeasureConeNs14 F' := (convex_measure_eq_lem_3042 h_step_hyp_19166.1).smul l
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (fun ω => E ω + E' ω) F' := (closed_abs_eq_lem_2 _).1.smul l _ (convex_measure_eq_lem_6708 h_step_hyp_19166.1)
  have h_step_hyp_49314 : IsConvexMeasureEqPred184 N' E' := fun _ _ e => congrArg (zmodZmodDef_58 p 0) e
  have h_step_hyp_14800 : IsConvexMeasureEqPred184 L' E' := fun _ _ e => congrArg (zmodZmodDef_138 p j) e
  have h_step_hyp_35110 : ∀ c : ℝ≥0, ConvexMeasureConeNs2 N' (c • a) := fun c => (closed_abs_eq_lem_2 N').1.smul c _ fa
  have artinGaloisDef_670 : ConvexMeasureConeNs2 E' (Q ⊞₂ s • a) := (closed_abs_eq_lem_2 E').1.box _ (mvpolyPolyProdDef_12.mono h_step_hyp_14800) _ ((h_step_hyp_35110 s).mono h_step_hyp_49314)
  have key : ρ • pre R q E' ⊞₂ F' = l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S)) := by
    have h_step_hyp_32594 : Indep N' (mvpoly_poly_eq_lem_28 N S) := abs_mem_lem_250.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _) fun _ _ e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) := by
      rw [hF', ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
          ← (convex_measure_eq_zero_lem_1022 (h_eq_hyp_8396.symm.mono h_step_hyp_49314 (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _))).1,
        convex_measure_eq_lem_5488 h_step_hyp_31864 h_step_hyp_62340, (convex_measure_eq_zero_lem_1022 h_step_hyp_32594).1,
            (convex_measure_eq_zero_lem_1022 (iB'.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _) (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _))).1]
    have o₁ : IsConvexMeasureEqPred184 S (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : IsConvexMeasureEqPred184 N' (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have artinGaloisDef_346 : IsConvexMeasureEqPred184 L' (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_step_hyp_27692 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) (l • IsMvpolyPolyIdealEqZeroPred12 W S ⊞₂ l • a) :=
        (closed_abs_eq_lem_2 _).1.box _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono o₁) _ ((h_step_hyp_35110 l).mono o₂)
    have h_step_hyp_14456 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) (Q ⊞₂ s • a) :=
        (closed_abs_eq_lem_2 _).1.box _ (mvpolyPolyProdDef_12.mono artinGaloisDef_346) _ ((h_step_hyp_35110 s).mono o₂)
    have prod := (convex_measure_eq_lem_7626 h_step_hyp_52014 (sum_le_lem_288.smul l) (sum_le_lem_288.smul s) (by rw [convex_measure_mem_lem_142]; exact sum_le_lem_288.smul _)
        (h_step_hyp_35110 l) (h_step_hyp_35110 s)
      (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono (CoreArithmeticNs3634.inj_eq_lem_156 _ _)) (mvpolyPolyProdDef_12.mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _))).2.2
    rw [pre, convex_measure_eq_lem_5054, smul_smul, convex_measure_eq_lem_5090 _ Q, ← hs, ← CoreArithmeticNs2318.core_arithmetic_eq_lem_19598,
      convex_measure_eq_lem_5090 (Q ⊞₂ s • a ⊞₂ l • a) F', convex_measure_eq_lem_5090 (Q ⊞₂ s • a) (l • a),
      ← core_arithmetic_eq_lem_6144 h_eq_hyp_8396 h_step_hyp_52440 IsArtinGaloisExistsPred252 ((h_step_hyp_35110 l).mono h_step_hyp_49314) artinGaloisDef_670, convex_measure_eq_lem_5090 F' (l • a), split,
      core_arithmetic_eq_lem_6144 iA nb fb (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono o₁) ((h_step_hyp_35110 l).mono o₂), core_arithmetic_eq_lem_6144 iA nb fb h_step_hyp_27692 h_step_hyp_14456,
          convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W S) (l • a),
      convex_measure_eq_lem_5090 Q (s • a), prod, convex_measure_mem_lem_142, add_comm l s, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W S) Q]

  have fU : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L L') (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) :=
      (closed_abs_eq_lem_2 _).1.box _ (mvpolyPolyProdDef_12.mono (CoreArithmeticNs3634.inj_eq_lem_156 _ _)) _
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_step_hyp_51430 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 N L) := fun _ _ e => (zmod_exists_of_bij_lem j).1 e
  have h_step_hyp_47562 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N L) E := fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, N, L, Function.comp, e]
  calc exp_le_of_measurable_lem W l (fun E => ρ • pre R q E) E = absDef_484 E (ρ • pre R q E' ⊞₂ F') := convex_measure_eq_lem_2370 h_step_hyp_462 l u
    _ = absDef_484 (mvpoly_poly_eq_lem_28 N L) (l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S))) := by
      rw [key, convex_measure_eq_lem_4194 h_step_hyp_51430 h_step_hyp_47562]
    _ = l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ absDef_484 L (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) :=
      convex_measure_eq_lem_1420 iC h_step_hyp_43456 (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _) nb fb (sum_le_lem_288.smul _) (h_step_hyp_35110 _) fU
    _ = pre l (exp_le_of_measurable_lem W l fun E => ρ • q E) E := by rw [pre, convex_measure_eq_lem_2370 eqv l h_step_hyp_37756]

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

private theorem core_arithmetic_prop_of_zmod_lem_16 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ L) ∧ MatrixLinearNs1134 (zmodZmodDef_138 p j ∘ L) ∧ Indep (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_138 p j ∘ L) :=
  convex_measure_iff_lem_102.1 (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hL (zmod_exists_of_bij_lem j))

private theorem core_arithmetic_eq_of_zmod_lem_154 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_138 p j ∘ L) := by
  rw [← (convex_measure_eq_zero_lem_1022 (core_arithmetic_prop_of_zmod_lem_16 hL).2.2).1]
  exact convex_measure_eq_lem_5488 (fun _ _ e => (zmod_exists_of_bij_lem j).1 e) fun _ _ e => by
    simp only [mvpoly_poly_eq_lem_28, Function.comp, e]

private theorem zmod_prop_of_abs_lem {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) :
    ∀ j (E : towerBound → ZMod (p ^ j)), MatrixLinearNs1134 E → IsAbsPropPred L j j E = IsMvpolyPolyIdealEqZeroPred12 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show IsAbsPropPred L 0 0 = L.G 0 from rfl, L.zero]
    exact ((convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (convex_measure_eq_zero_lem_312 ())).symm
  | j + 1, E, hE => by
    rw [core_arithmetic_eq_of_zmod_lem_154 hE, ← zmod_prop_of_abs_lem L j _ (core_arithmetic_prop_of_zmod_lem_16 hE).2.1]
    rfl

theorem core_arithmetic_eq_lem_578 : IsPrimeZmodEqPred2 := by
  intro p _ _ W _ j l η D L E hE
  exact zmod_prop_of_abs_lem L j E hE

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2458
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [Fintype Γ]

theorem core_arithmetic_prop_lem_3480 {x y : (towerBound → Γ) → W.M.F} (h : ∀ E, MatrixLinearNs1134 E → x E = y E) (hy : ConvexMeasureStruct116 y) : ConvexMeasureStruct116 x where
  eqv g E hE := by rw [h E hE, h _ (hE.convex_measure_eq_lem_1760 g), hy.eqv g E hE]
  coreArithmeticDef_824 E hE := h E hE ▸ hy.coreArithmeticDef_824 E hE

theorem combinatorics_graph_eq_lem_6370 [AddCommGroup Γ] {x y z : (towerBound → Γ) → W.M.F} (h : ∀ E, MatrixLinearNs1134 E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show MatrixLinearNs1134 fun ω => E ω + E' ω from (hE.matrix_linear_eq_lem_2346 id).computable_eq_lem_10), h E hE.computable_eq_lem_10,
                      hy E E' hE]

theorem core_arithmetic_eq_lem_6528 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  coreArithmeticDef_824 E hE := (hx.coreArithmeticDef_824 E hE).smul c

theorem core_arithmetic_eq_lem_7870 {j : ℕ} (x : ConvexMeasureNs1340 W j) : pre 1 x = convexMeasureDef_394 x :=
  funext fun L => by simp only [pre, convexMeasureDef_394, one_smul]

theorem polynomial_rings_eq_lem_1162 {j : ℕ} (c : ℝ≥0) (x : ConvexMeasureNs1340 W j) : pre c (fun E => c • x E) = fun E => c • convexMeasureDef_394 x E :=
  funext fun L => by simp only [pre, convexMeasureDef_394, CoreArithmeticNs3666.convex_measure_eq_lem_5054]

theorem core_arithmetic_eq_lem_23488 {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) (i j : ℕ) :
    IsAbsPropPred L (i + 1) (j + 1) = convexMeasureDef_394 (IsAbsPropPred L i j) := by
  simp only [IsAbsPropPred]

theorem abs_eq_lem_92 [NeZero p] [W.IsDense] (h_step_hyp_8612 : IsPrimeEqPred72) {D : ConvexMeasureNs90 W} {η l : ℝ}
    (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (L : WittSubspaceNs138 D η l) : ∀ i j, ConvexMeasureStruct116 (IsAbsPropPred L i j) ∧ Le (IsAbsPropPred L i j) (IsMvpolyPolyIdealEqZeroPred12 W)
  | 0, j => ⟨(L.good j).convex_measure_eq_lem_1910, (L.good j).abs_eq_lem_1510 coreArithmeticDef_1500⟩
  | i + 1, 0 => ⟨(L.good 0).convex_measure_eq_lem_1910, (L.good 0).abs_eq_lem_1510 coreArithmeticDef_1500⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := abs_eq_lem_92 h_step_hyp_8612 coreArithmeticDef_1500 L i j
    have h := h_step_hyp_8612 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [core_arithmetic_eq_lem_7870, one_smul] at h
    rw [core_arithmetic_eq_lem_23488]
    exact ⟨h.1, h.2.1⟩

end CoreArithmeticNs2458

open CoreArithmeticNs2458 in
theorem core_arithmetic_prop_lem_1810 (h_step_hyp_33826 : CoreArithmeticNs1088) (h_step_hyp_8612 : IsPrimeEqPred72)
    (h_step_hyp_33842 : IsPrimeLePred72) (h_step_hyp_17502 : IsPrimeLePred50) : CoreArithmeticNs2458 := by
  intro p _ _ W _ n i j l ρ t J η D L hN coreArithmeticDef_1500 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_step_hyp_33826 L hN coreArithmeticDef_1500 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (convexMeasureDef_912 η l) q, h_step_hyp_33842 hN.computable_eq_lem_80 hN.sum hq, ?_⟩
    have eq := h_step_hyp_17502 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.convex_measure_eq_lem_1910.2.2
    have hu := abs_eq_lem_92 h_step_hyp_8612 coreArithmeticDef_1500 L i (j + 1)
    have h := h_step_hyp_8612 hm (core_arithmetic_eq_lem_1588 (hq.convex_measure_eq_lem_1910.2.2.eqv.smul ρ) l)
    refine ⟨core_arithmetic_prop_lem_3480 eq h.1, combinatorics_graph_eq_lem_6370 eq ?_⟩
    have := h.2.2 _ (core_arithmetic_eq_lem_6528 hu.1 l) hle
    rwa [polynomial_rings_eq_lem_1162] at this

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1570

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Q : ℕ} {Δ : Type}

theorem core_arithmetic_eq_of_zmod_lem_242 {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (IsConvexMeasureExistsPred82 : Loc Z) (ha : ConvexMeasureConeNs2 Z a)
    {V : towerBound → ℤ} (hV : Loc V) {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g Z = Z) :
    g • coreArithmeticDef_2774 Z x a l V = coreArithmeticDef_2774 Z x a l (convex_measure_eq_lem_1760 g V) := by
  have loc : Loc (mvpolyPolyDef_12 (x ∘ Z) V) := (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV).convex_measure_eq_lem_7476 fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [coreArithmeticDef_2774, coreArithmeticDef_2774, convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, ha g hg, smul_comm, convex_measure_eq_lem_5350 g loc]
  have move : convex_measure_eq_lem_1760 g (mvpolyPolyDef_12 (x ∘ Z) V) = mvpolyPolyDef_12 (x ∘ convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g V) := rfl
  rw [move, hg]

end CoreArithmeticNs1570

open CoreArithmeticNs1570 in
theorem core_arithmetic_eq_lem_7166 : CoreArithmeticNs1570 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hs.loc
  have h_step_hyp_11494 : ConvexMeasureConeNs2 E₀ (coreArithmeticDef_2774 Z x a l (core_arithmetic_iff_lem_206 E₀)) :=
    (convex_measure_le_lem_1530 (core_arithmetic_iff_lem_206 E₀) _).mono fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h]
  obtain ⟨eqv, -⟩ := convex_measure_eq_lem_4758 h₀ h_step_hyp_11494
  refine ⟨IsConvexMeasureIffPred24 E₀ (coreArithmeticDef_2774 Z x a l (core_arithmetic_iff_lem_206 E₀)), eqv, fun E hE h_step_hyp_43428 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.mvpoly_poly_eq_lem_28 i₀.2.1) (h_step_hyp_43428.1.mvpoly_poly_eq_lem_28 h_step_hyp_43428.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 i₀ h_step_hyp_43428 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h₀ hE) fun _ => rfl)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have artinGaloisDef_372 : convex_measure_eq_lem_1760 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← mvpolyPolyDef_420, convex_measure_exists_lem_258 h_step_hyp_11494, core_arithmetic_eq_of_zmod_lem_242 l hs.loc hs.fix
      (i₀.1.convex_measure_eq_lem_7476 fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h]) artinGaloisDef_372]
  rfl

end Arithmetic2.E.CoreArithmeticNs4020

end

end
