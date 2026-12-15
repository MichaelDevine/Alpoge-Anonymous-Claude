module

public import Proofs.ConvexMeasure.MatrixLinearNs370BijZmodPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (TendstoStruct2 zmod_eq_lem_1084 convex_measure_eq_lem_5106 conj sum_eq_zero_of_submodule_card_lem abs_prop_lem)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (tendsto_le_lem_42 convex_measure_eq_lem_2622)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22 (core_arithmetic_prop_lem_1546)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

section Seq

variable {Γ : Type} [Fintype Γ]

def ConvexMeasureSeqNs (E : ℕ → towerBound → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), MatrixLinearNs1134 fun ω α => E (i α) ω

variable {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E)

include hE

theorem ConvexMeasureSeqNs.mvpoly_poly_eq_lem_28 {a b : ℕ} (h : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact convex_measure_eq_lem_4042 (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem ConvexMeasureSeqNs.convex_measure_exists_lem_2 : ∃ g, TendstoStruct2 (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (E 0) = E 0 ∧ convex_measure_eq_lem_1760 g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.mvpoly_poly_eq_lem_28 one_ne_zero).1 (hE.mvpoly_poly_eq_lem_28 i.succ_ne_zero).1 fun c =>
      ((hE.mvpoly_poly_eq_lem_28 one_ne_zero).2 c).trans ((hE.mvpoly_poly_eq_lem_28 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (convex_measure_ne_lem_56 (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section CoreArithmeticNs1798

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem ConvexMeasureSeqNs.tendsto_eq_lem_288 {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E) {z : (towerBound → Γ) → (towerBound → Γ) → W.M.F}
    (hz : ∀ (g : convexMeasureDef_312) L L', MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 L L') → g • z L L' = z (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L')) :
    Tendsto (IsPolynomialRingsExistsPred102 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (absDef_484 (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → ConvexMeasureConeNs2 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.mvpoly_poly_eq_lem_28 hab),
        show convex_measure_eq_lem_1760 g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show convex_measure_eq_lem_1760 g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.convex_measure_exists_lem_2
  refine ((tendsto_le_lem_42 hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => deriv_eq_lem_580 fun i _ => ?_
  rw [hz (g i) _ _ (hE.mvpoly_poly_eq_lem_28 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def convexMeasureDef_140 (c : ℝ≥0) (y : (towerBound → Γ) → W.M.F) (L L' : towerBound → Γ) : W.M.F :=
  y L' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => L ω + L' ω

theorem convex_measure_eq_lem_6028 {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : convexMeasureDef_312) (L L' : towerBound → Γ)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    g • convexMeasureDef_140 c y L L' = convexMeasureDef_140 c y (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L') := by
  rw [convexMeasureDef_140, convexMeasureDef_140, convex_measure_eq_lem_3814, hy g L' (convex_measure_iff_lem_102.1 h).2.1, smul_comm,
    convex_measure_eq_lem_5350 g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem ConvexMeasureSeqNs.tendsto_eq_lem_70 {E : ℕ → towerBound → Γ} (hE : ConvexMeasureSeqNs E) {y : (towerBound → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (IsPolynomialRingsExistsPred102 fun i => convexMeasureDef_140 c y (E 0) (E (i + 1))) atTop (𝓝 (exp_le_of_measurable_lem W c y (E 0))) := by
  convert hE.tendsto_eq_lem_288 (z := convexMeasureDef_140 c y) fun g L L' h => convex_measure_eq_lem_6028 hy c g L L' h using 2
  exact convex_measure_eq_lem_2370 hy c (hE.mvpoly_poly_eq_lem_28 zero_ne_one)

end CoreArithmeticNs1798

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

theorem zmod_eq_zero_lem_56 : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [zmodZmodDef_58]

theorem zmod_lt_lem_44 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [zmodZmodDef_58, ZMod.val_one]

def IsZmodZmodEqPred18 (D : ConvexMeasureNs90 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : towerBound → ZMod (p ^ n)) : W.M.F :=
  IsZmodZmodEqPred14 D β (IsBijZmodPrimeLtPred p n ∘ L') ⊞₂ IsZmodZmodEqPred14 D (fun _ _ => c) fun ω => IsBijZmodPrimeLtPred p n (L ω) + IsBijZmodPrimeLtPred p n (L' ω)

variable [W.IsDense] (D : ConvexMeasureNs90 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i))

omit [W.IsDense] in
theorem combinatorics_graph_lt_lem_636 {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsBijZmodPrimeLtPred p n ∘ L) (IsBijZmodPrimeLtPred p n ∘ L')) := by
  exact h.comp (convex_measure_eq_lem_4216 ((IsBijZmodPrimeLtPred p n).prodCongr (IsBijZmodPrimeLtPred p n)))

omit [W.IsDense] in
theorem zmod_eq_lem_868 (β : ℕ → ℝ → ℝ≥0) (L : towerBound → ZMod (p ^ n)) :
    IsZmodZmodEqPred14 D β (IsBijZmodPrimeLtPred p n ∘ L) = convexMeasureDef_818 D n β L := by
  show convexMeasureDef_818 D n β ((IsBijZmodPrimeLtPred p n).symm ∘ IsBijZmodPrimeLtPred p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_222 (β : ℕ → ℝ → ℝ≥0) (L L' : towerBound → ZMod (p ^ n)) : IsZmodZmodEqPred18 D c β L L' =
    core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => D.zmod_eq_of_measurable_lem_2 (β i) (zmodZmodDef_58 p i ∘ L')) ⊞₂
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i =>
        D.zmod_eq_of_measurable_lem_2 (fun _ => c) fun ω => zmodZmodDef_58 p i (L ω) + zmodZmodDef_58 p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), IsBijZmodPrimeLtPred p n x i = zmodZmodDef_58 p i x := fun x i => by
    simpa using (zmod_eq_lem_1012 i.2 (IsBijZmodPrimeLtPred p n x)).symm
  rw [IsZmodZmodEqPred18, convex_measure_eq_of_zmod_lem_104 D (E := IsBijZmodPrimeLtPred p n ∘ L') (u := fun i => D.zmod_eq_of_measurable_lem_2 (β i) (zmodZmodDef_58 p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    convex_measure_eq_of_zmod_lem_104 D (u := fun i => D.zmod_eq_of_measurable_lem_2 (fun _ => c) fun ω => zmodZmodDef_58 p i (L ω) + zmodZmodDef_58 p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem convex_measure_eq_of_zmod_lem_186 (g : convexMeasureDef_312) (L L' : towerBound → ZMod (p ^ n)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    g • IsZmodZmodEqPred18 D c β L L' = IsZmodZmodEqPred18 D c β (convex_measure_eq_lem_1760 g L) (convex_measure_eq_lem_1760 g L') := by
  have u := combinatorics_graph_lt_lem_636 h
  rw [IsZmodZmodEqPred18, IsZmodZmodEqPred18, convex_measure_eq_lem_3814]
  congr 1
  · exact (convex_measure_eq_lem_3748 D hβ).eqv g _ (convex_measure_eq_lem_7358 u)
  · exact (convex_measure_eq_lem_3748 D fun _ => ConvexMeasureNs1140.const c).eqv g _ (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 u))

theorem convex_measure_eq_of_zmod_lem_414 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, β i μ ≤ ϱ) {L L' : towerBound → ZMod (p ^ n)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : absDef_484 L (IsZmodZmodEqPred18 D c β L L') = convexMeasureDef_818 D n ((fun _ _ => c) ⊓ β) L := by
  rw [convex_measure_eq_lem_4194 (Z := L) (Z' := IsBijZmodPrimeLtPred p n ∘ L) (fun _ _ e => (IsBijZmodPrimeLtPred p n).injective e)
    (fun _ _ e => congrArg (IsBijZmodPrimeLtPred p n) e), ← zmod_eq_lem_868]
  exact convex_measure_eq_lem_3972 D hβ (fun _ => ConvexMeasureNs1140.const c) h0 h_lt_hyp_82 (combinatorics_graph_lt_lem_636 h)

theorem convex_measure_prop_of_zmod_lem_74 (hp : 3 ≤ p) {x : ConvexMeasureNs1340 W (n + 1)} (hx : Eqv x)
    (sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) L) (x L) (convexMeasureDef_818 D (n + 1) β L))
    {L L' : towerBound → ZMod (p ^ (n + 1))} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) ![L, L']) (convexMeasureDef_140 c x L L') (IsZmodZmodEqPred18 D c β L L') := by
  have hL : MatrixLinearNs1134 fun ω => L ω + L' ω := convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 h)
  have one : ∀ _ : ℕ, ConvexMeasureNs1140 p 1 := fun _ => ConvexMeasureNs1140.const 1
  have IsArtinGaloisLtPred82 : convexMeasureDef_818 D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (sum_integral_mem_of_zmod_lem_6 one one c hL).2.1, convex_measure_eq_of_zmod_lem_620 hL]
  have val_fld_1674 : MatrixLinearNs1134 fun ω α => ![L, L'] α ω := by
    convert convex_measure_eq_lem_4042 h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have convexMeasureDef_642 : matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, g, Fin.sum_univ_two]
  have l1 : matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![L, L'] = L' := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, g, Fin.sum_univ_two]
  have ch := artin_galois_eq_lem_7100 (D := D) val_fld_1674 g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => ConvexMeasureNs1140.const c, hβ⟩)
    ![c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, convexMeasureDef_642]; exact (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, convexMeasureDef_642, IsArtinGaloisLtPred82]; simp [MatrixLinearExpansionNs, convexMeasureDef_746],
      by simp only [Matrix.cons_val_one, l1]; exact sum_ne_zero_of_abs_lem L' (convex_measure_eq_lem_7358 h)⟩) hp
  rw [convex_measure_eq_lem_4176, convex_measure_eq_lem_4176] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [convexMeasureDef_140, convex_measure_eq_of_zmod_lem_222, convex_measure_eq_lem_5090 (x L'), convex_measure_eq_lem_5090 (core_arithmetic_prop_lem_1546 _ fun i => D.zmod_eq_of_measurable_lem_2 (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, g, Fin.sum_univ_two, zmod_lt_lem_44, zmod_eq_zero_lem_56]

omit [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_112 {Ξ h_step_hyp_16826 : W.M.F} (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {L L' : towerBound → ZMod (p ^ n)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L'))
    (polynomial_rings_prop_lem_2038 : ∀ i < n, ∀ y, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) y → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) :
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsZmodZmodEqPred18 D c β L L') := by
  have cone := (abs_prop_lem W.mass matrix_linear_eq_lem_3368).cone
  have hd : ∀ i < n, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) := fun i hi =>
    convex_measure_iff_lem_102.2 ⟨(convex_measure_eq_lem_6298 h).comp (zmod_eq_lem_1084 hi), (convex_measure_eq_lem_7358 h).comp (zmod_eq_lem_1084 hi),
      (convex_measure_eq_lem_6820 h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [convex_measure_eq_of_zmod_lem_222 D c β L L']
  refine cone.box _ (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 cone fun i hi => ?_) _ (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact polynomial_rings_prop_lem_2038 i hi _ (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv _ (hβ i))
      (convex_measure_eq_lem_7358 (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact polynomial_rings_prop_lem_2038 i hi _ (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv _ (ConvexMeasureNs1140.const c))
      (convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem convex_measure_eq_of_zmod_lem_400 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : ConvexMeasureConeNs2 (E a) x) (hy : ConvexMeasureConeNs2 (E a) y) :
    convexMeasureDef_746 (zmodDef_30 W n E) x y = convexMeasureDef_746 (matrixDerivDef_4 W n (E a)) x y := by
  have hF : MatrixLinearNs1134 fun ω (k : σ × Fin n) => (zmodZmodDef_58 p k.2 ∘ E k.1) ω :=
    hE.comp (convex_measure_eq_lem_4216 ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (bij_zmod_eq_lem_2 n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, coreArithmeticDef_824, -⟩ := D.flat hF
  have deriv_norm_eventually_lem := (convex_measure_iff_lem_316.1 hE).1
  have IsMvpolyPolyMvpolyLePred2 : ∀ α, matrixDerivDef_4 W n (E α) ∈ 𝒦 := fun α => (convex_measure_mem_lem_456 flat).core_arithmetic_prop_lem_1546 fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← convex_measure_eq_of_zmod_lem_620 (D := D) ((deriv_norm_eventually_lem α).comp (inj_zmod_eq_lem_18 hi.le))]
    exact (convex_measure_mem_lem_456 flat).core_arithmetic_prop_lem_1546 fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show zmodZmodDef_58 p k ∘ zmodZmodDef p i ∘ E α = zmodZmodDef_58 p k ∘ E α from funext fun ω => zmod_eq_lem_558 hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (ConvexMeasureNs1140.const 1)
  have fix : ∀ α, ConvexMeasureConeNs2 (E α) (matrixDerivDef_4 W n (E α)) := fun α => (zmod_eq_lem_108 n).polynomial_rings_exists_lem (deriv_norm_eventually_lem α)
  rw [zmodDef_30, ← Finset.insert_erase (Finset.mem_univ a),
    convex_measure_eq_lem_5106 flat (Finset.notMem_erase a _) fun α _ => IsMvpolyPolyMvpolyLePred2 α]
  refine convex_measure_eq_lem_7576 (convex_measure_ne_lem_56 hE a).symm (coreArithmeticDef_824 _ ((convex_measure_mem_lem_456 flat).core_arithmetic_prop_lem_1546 fun α _ => IsMvpolyPolyMvpolyLePred2 α)).1
    ((closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem IsAbsPropPred (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_lt_hyp_82 : ∀ i μ, β i μ ≤ ϱ) {x : ConvexMeasureNs1340 W (n + 1)}
    (hx : Eqv x)
    (sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) L) (x L) (convexMeasureDef_818 D (n + 1) β L))
    {E : ℕ → towerBound → ZMod (p ^ (n + 1))} (hE : ConvexMeasureSeqNs E) :
    norm_integral_eq_of_measurable_lem (exp_le_of_measurable_lem W c x (E 0)) ^ 2 +
      convexMeasureDef_746 (matrixDerivDef_4 W (n + 1) (E 0)) (exp_le_of_measurable_lem W c x (E 0))
          (convexMeasureDef_818 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : MatrixLinearNs1134 (E 0) := convex_measure_eq_lem_6298 (hE.mvpoly_poly_eq_lem_28 zero_ne_one)
  have hy' := hE.tendsto_eq_lem_288 (z := IsZmodZmodEqPred18 D c β) fun g L L' h => convex_measure_eq_of_zmod_lem_186 D c hβ g L L' h
  rw [convex_measure_eq_of_zmod_lem_414 D c hβ h0 h_lt_hyp_82 (hE.mvpoly_poly_eq_lem_28 zero_ne_one)] at hy'
  refine convex_measure_le_of_tendsto_lem_18 (hE.tendsto_eq_lem_70 hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, -, -, -, polynomial_rings_prop_lem_2038⟩ :=
    convex_measure_exists_of_zmod_lem_10 (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, h_step_hyp_16826, matrix_linear_eq_lem_3368, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact convex_measure_prop_of_zmod_lem_112 D c hβ matrix_linear_eq_lem_3368 (hE.mvpoly_poly_eq_lem_28 (by omega : 0 ≠ i + 1)) fun j hj y hy => polynomial_rings_prop_lem_2038 j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.mvpoly_poly_eq_lem_28 (by omega : 0 ≠ i + 1)
    have norm_sum_eq_lem_28 := convex_measure_prop_of_zmod_lem_74 D c hβ hp hx sum_ne_zero_of_abs_lem hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : convexMeasureDef_312, g • z (E 0) (E (i + 1)) = z (convex_measure_eq_lem_1760 g (E 0)) (convex_measure_eq_lem_1760 g (E (i + 1)))) →
          ConvexMeasureConeNs2 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show convex_measure_eq_lem_1760 g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show convex_measure_eq_lem_1760 g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (convex_measure_iff_of_zmod_lem_4 (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => convex_measure_eq_lem_6028 hx c g _ _ hp2)
      (fx fun g => convex_measure_eq_of_zmod_lem_186 D c hβ g _ _ hp2)).2 ?_
    convert norm_sum_eq_lem_28 using 2
    funext β
    fin_cases β <;> rfl
  · exact (convex_measure_eq_of_zmod_lem_400 D hU ⟨0, by omega⟩ ((convex_measure_eq_lem_2622 hx c).polynomial_rings_exists_lem u0)
      ((convex_measure_eq_lem_2480 fun i => (ConvexMeasureNs1140.const c).min (hβ i).1).eqv.polynomial_rings_exists_lem u0)).ge

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
