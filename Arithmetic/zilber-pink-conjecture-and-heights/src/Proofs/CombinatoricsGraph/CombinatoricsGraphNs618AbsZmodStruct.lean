module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod194
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardLe436
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

def AbsZmodStruct {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance h_step_hyp_53728 {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (AbsZmodStruct P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def absZmodDef_40 {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, towerBound → ZMod (q α))
    (ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P) : ∀ i, towerBound → AbsZmodStruct P n v i
  | .inl (k, α) => fun ω => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + ConvexMeasureNs1494 ω k α
  | .inr α => zmodZmodDef_194 (Ω α) (v α) (X α)

theorem combinatorics_graph_prop_of_zmod_lem_44 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (zmodZmodDef_194 Ω v X) := by
  show MatrixLinearNs1134 ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (zmod_eq_lem_70 hq)

theorem combinatorics_graph_eq_of_zmod_lem_8 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    MatrixLinearNs1134 fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω := by
  show MatrixLinearNs1134 ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (convex_measure_eq_lem_1394 (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => zmod_eq_lem_70 (hq α))

theorem zmod_ne_lem_78 {q P : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {MatrixLinearNs2518 : towerBound → ℤ}
    (hW : ∀ ω, 0 ≤ MatrixLinearNs2518 ω ∧ MatrixLinearNs2518 ω < P) :
    card_abs_prod_le_lem (fun ω => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X MatrixLinearNs2518)) ω ≠ matrixLinearDef_666 P (core_arithmetic_iff_lem_206 X) ω + (MatrixLinearNs2518 ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X MatrixLinearNs2518)) ω = matrixLinearDef_666 P (core_arithmetic_iff_lem_206 X) ω + (MatrixLinearNs2518 ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have zmodDef_48 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, mvpolyPolyDef_12, hw, zmodDef_48]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc card_abs_prod_le_lem (fun ω => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X MatrixLinearNs2518)) ω ≠ matrixLinearDef_666 P (core_arithmetic_iff_lem_206 X) ω + (MatrixLinearNs2518 ω : ZMod P))
      ≤ card_abs_prod_le_lem (fun ω => q < (X ω).val + P) := ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), card_abs_prod_le_lem (fun ω => X ω = c) := by
        convert combinatorics_graph_eq_lem_4750 hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem combinatorics_graph_eq_of_zmod_lem_78 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω) {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) ConvexMeasureNs1494) (k : Fin n) :
    ∃ g : convexMeasureDef_312, (∀ α, convex_measure_eq_lem_1760 g (X α) = mvpolyPolyDef_12 (X α) fun ω => ((ConvexMeasureNs1494 ω k α).val : ℤ)) ∧ convex_measure_eq_lem_1760 g ConvexMeasureNs1494 = ConvexMeasureNs1494 := by
  obtain ⟨g, hg1, hg2⟩ := combinatorics_graph_eq_lem_4516 hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem combinatorics_graph_eq_of_zmod_lem_54 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, towerBound → ZMod (q α)} {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (X α) fun ω k => ConvexMeasureNs1494 ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : MatrixLinearNs1134 fun ω α => (X α ω, fun k => ConvexMeasureNs1494 ω k α) := convex_measure_eq_lem_4042 h e
  exact (convex_measure_iff_lem_316.mp hu).2

theorem combinatorics_graph_eq_of_zmod_lem_82 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)) := by
  exact core_arithmetic_eq_lem_23552 (convex_measure_iff_lem_316.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem combinatorics_graph_prop_of_zmod_lem_42 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, towerBound → ZMod (q α)}
    {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) :
    CombinatoricsGraphNs454 (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) ∧ (∀ k α, MatrixLinearNs1134 (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inl (k, α)))) ∧
      ∀ α, MatrixLinearNs1134 (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inr α)) := by
  have h_det_hyp_82 : MatrixLinearNs1134 fun ω α => X α ω := convex_measure_eq_lem_6298 h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) fun ω k α => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + ConvexMeasureNs1494 ω k α) := convex_measure_eq_lem_4042 h S
  obtain ⟨-, hU, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.mp h1
  have hD := combinatorics_graph_eq_of_zmod_lem_8 hq h_det_hyp_82
  have h_step_hyp_54696 : Indep (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)
      (fun ω k α => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + ConvexMeasureNs1494 ω k α) :=
    h_step_hyp_26658.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [zmodZmodDef_194, hα]) (core_arithmetic_eq_lem_17244 _)
  have h2 := convex_measure_iff_lem_102.mpr ⟨hD, hU, h_step_hyp_54696⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, AbsZmodStruct P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := convex_measure_eq_lem_4042 h2 R
  have e : (fun ω i => absZmodDef_40 P n Ω v X ConvexMeasureNs1494 i ω) = fun ω => R (mvpoly_poly_eq_lem_28 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)
      (fun ω k α => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + ConvexMeasureNs1494 ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : MatrixLinearNs1134 fun ω i => absZmodDef_40 P n Ω v X ConvexMeasureNs1494 i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := convex_measure_iff_lem_316.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, towerBound → Γ α} {Y : ∀ α, towerBound → Δ α}
    (h : CombinatoricsGraphNs454 Z) (hY : ∀ α, IsConvexMeasureEqPred184 (Y α) (Z α)) : CombinatoricsGraphNs454 Y := by
  obtain ⟨g, I, hd, hI⟩ := h.disjoint_exists_lem_48
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).convex_measure_eq_lem_7476 (hY α)
  have h1 : CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (Y α) := by
    refine convex_measure_prop_of_disjoint_lem_26 (I := I) (fun α => ?_) hd
    exact convex_measure_prop_lem_664 (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Loc fun ω => ∀ α, Y α ω = c α := (Loc.coreArithmeticDef_34 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, convex_measure_eq_lem_1760 g (Y α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => ∀ α, Y α ω = c α) from rfl,
    convex_measure_eq_lem_3330 g matrix_linear_eq_of_mvpoly_poly_lem_12] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => convex_measure_eq_lem_1760 g (Y α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => Y α ω = c α) from rfl]
  exact convex_measure_eq_lem_3330 g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem log_card_sum_le_lem_20 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [convex_measure_eq_lem_3884 hI]
  exact ComplexAnalyticNs196.log_card_sum_le_lem_20 _

theorem log_le_of_zmod_lem_6 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {P n : ℕ} [NeZero P] {ArtinGaloisJoinNs : towerBound → Fin n → ZMod P}
    (hW : MatrixLinearNs1134 ArtinGaloisJoinNs) {E : towerBound → ZMod P} (hE : Loc E) (hi : Indep ArtinGaloisJoinNs E) :
    ((n : ℝ) - 2) * Real.log P ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) := by
  have h_log_le_hyp_12 : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have h_mem_hyp_1758 : MatrixLinearNs1134 fun ω k => E ω + ArtinGaloisJoinNs ω k := (Indep.wittSubspaceDef_454 hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have coreArithmeticDef_2040 : Loc ArtinGaloisJoinNs := hW.1
  have h_step_hyp_25244 : Loc fun ω k => E ω + ArtinGaloisJoinNs ω k := h_mem_hyp_1758.1
  have h_le_hyp_8184 : H ArtinGaloisJoinNs = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have h_step_hyp_7008 : H (fun ω k => E ω + ArtinGaloisJoinNs ω k) = n * Real.log P := by rw [h_mem_hyp_1758.H]; simp [Real.log_pow]
  have h_le_hyp_12802 : H E ≤ Real.log P := by simpa [ZMod.card] using log_card_sum_le_lem_20 hE
  have hHp : H (mvpoly_poly_eq_lem_28 ArtinGaloisJoinNs fun ω k => E ω + ArtinGaloisJoinNs ω k) ≤ n * Real.log P + Real.log P := by
    calc H (mvpoly_poly_eq_lem_28 ArtinGaloisJoinNs fun ω k => E ω + ArtinGaloisJoinNs ω k) ≤ H (mvpoly_poly_eq_lem_28 ArtinGaloisJoinNs E) :=
          log_card_sum_le_lem_82 (coreArithmeticDef_2040.mvpoly_poly_eq_lem_28 hE) (fun ω ω' hω => by
            simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H ArtinGaloisJoinNs + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [h_le_hyp_8184]; linarith
  have hd := convex_measure_le_lem_2762 (W := W) coreArithmeticDef_2040 h_step_hyp_25244
  have has_deriv_eq_lem_62 : dist (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (mvpoly_poly_eq_lem_28 ArtinGaloisJoinNs fun ω k => E ω + ArtinGaloisJoinNs ω k) - H (fun ω k => E ω + ArtinGaloisJoinNs ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (mvpoly_poly_eq_lem_28 ArtinGaloisJoinNs fun ω k => E ω + ArtinGaloisJoinNs ω k) - H ArtinGaloisJoinNs ≤ Real.log P by linarith)
    linarith
  have hsq : dist (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg has_deriv_eq_lem_62 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt h_log_le_hyp_12]; ring
  have hip : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) = (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) ^ 2 +
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) ^ 2 - dist (IsMvpolyPolyIdealEqZeroPred12 W ArtinGaloisJoinNs) (IsMvpolyPolyIdealEqZeroPred12 W fun ω k => E ω + ArtinGaloisJoinNs ω k) ^ 2) / 2 := rfl
  rw [hip, convex_measure_eq_lem_5852 coreArithmeticDef_2040, convex_measure_eq_lem_5852 h_step_hyp_25244, h_le_hyp_8184, h_step_hyp_7008]
  linarith

end AnalyticZeroFree
