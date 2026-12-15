module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308 (convex_measure_eq_lem_4490 convex_measure_le_lem_2418 convex_measure_le_lem_1530 convex_measure_eq_lem_7566 convex_measure_prop_lem_398 combinatorics_graph_eq_lem_6082)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_1712)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : towerBound → ZMod q} {Z : towerBound → Θ}

theorem convex_measure_eq_lem_6956 (hX : MatrixLinearNs1134 X) (hi : Indep X Z) (f : Θ → ℤ) :
    MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => f (Z ω)) ∧ Indep (mvpolyPolyDef_12 X fun ω => f (Z ω)) Z :=
  hi.wittSubspaceDef_454 hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem convex_measure_eq_lem_260 (f : Θ → ℤ) : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 X fun ω => f (Z ω)) (mvpoly_poly_eq_lem_28 X Z) := fun ω ω' e => by
  simp only [mvpolyPolyDef_12, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem convex_measure_eq_lem_7102 {A : towerBound → Γ} : IsConvexMeasureEqPred184 A (mvpoly_poly_eq_lem_28 A Z) := fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 {A : towerBound → Γ} : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 A Z) := fun _ _ e => congrArg Prod.snd e
theorem core_arithmetic_eq_lem_17244 : IsConvexMeasureEqPred184 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F} {Θ : Type}
  {X : towerBound → ZMod q} {Z : towerBound → Θ}

theorem convex_measure_le_of_zmod_lem_134 (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {X' : towerBound → ZMod q}
    (hX' : MatrixLinearNs1134 X') (hi' : Indep X' (mvpoly_poly_eq_lem_28 X Z)) {g : convexMeasureDef_312} (mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g X = fun ω => X ω + X' ω)
    (h_step_hyp_542 : convex_measure_eq_lem_1760 g X' = X') (artinGaloisDef_372 : convex_measure_eq_lem_1760 g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) :
    dist (g • (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ y)))
      (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have submoduleDef_44 := (convex_measure_eq_lem_6956 hX hi f).1
  have artinGaloisDef_1418 := convex_measure_eq_lem_260 (X := X) (Z := Z) f
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g (mvpolyPolyDef_12 X fun ω => f (Z ω)) = fun ω => mvpolyPolyDef_12 X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [convex_measure_eq_lem_1760, Function.comp_apply, mvpolyPolyDef_12, show X (g.1.symm ω) = _ from
      congrFun mvpolyPolyDef_502 ω, show Z (g.1.symm ω) = _ from congrFun artinGaloisDef_372 ω, add_right_comm]
  have fb : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) (yo (mvpolyPolyDef_12 X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ submoduleDef_44, combinatorics_graph_eq_lem_6082 artinGaloisDef_1418 hg]
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) y := fun g' hg => hy g' (combinatorics_graph_eq_lem_6082 inj_eq_lem_156 hg)
  rw [(convex_measure_eq_lem_3186 hi' ((convex_measure_eq_lem_3042 hX'.1).smul _) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) _) fb polynomial_rings_eq_lem_7266).2, convex_measure_eq_lem_3814,
    convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g hX'.1, h_step_hyp_542, h.eqv g _ submoduleDef_44, mvpolyPolyDef_420, hy g artinGaloisDef_372]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero, convex_measure_eq_lem_5090 (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X'), convex_measure_eq_lem_5090 (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X')]
  exact h.up _ _ (convex_measure_iff_lem_102.2 ⟨submoduleDef_44, hX', (hi'.mono core_arithmetic_eq_lem_17244 artinGaloisDef_1418).symm⟩)

theorem convex_measure_prop_of_zmod_lem_178 (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) {L : ConvexMeasureNs832 W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u)
    (hs : CombinatoricsGraphNs2 L ν ϑ R τ D (mvpoly_poly_eq_lem_28 X Z) (fun i => yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (convexMeasureDef_912 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : towerBound → ZMod q, MatrixLinearNs1134 X' → convexMeasureDef_912 η lam * dist (IsMvpolyPolyIdealEqZeroPred12 W X') ((IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a) ≤ τ) :
    IsConvexMeasureLePred118 (δ + 2 * τ + D) (IsConvexMeasureIffPred24 X (absDef_484 X u)) fun X => convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X := by
  obtain ⟨X', h_step_hyp_35458, h_step_hyp_32772⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  have i₂ : Indep X (mvpoly_poly_eq_lem_28 X' Z) := (h_step_hyp_32772.convex_measure_eq_lem_18 hi).2
  obtain ⟨uS, matrixLinearDef_988⟩ := i₂.wittSubspaceDef_454 hX fun w => Equiv.addRight w.1
  obtain ⟨g, mvpolyPolyDef_502, IsAbelianHeightsLePred110⟩ := convex_measure_eq_lem_4490 hX uS i₂ matrixLinearDef_988
  have mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g X = fun ω => X ω + X' ω := mvpolyPolyDef_502
  have h_step_hyp_542 : convex_measure_eq_lem_1760 g X' = X' := funext fun ω => congrArg Prod.fst (congrFun IsAbelianHeightsLePred110 ω)
  have artinGaloisDef_372 : convex_measure_eq_lem_1760 g Z = Z := funext fun ω => congrArg Prod.snd (congrFun IsAbelianHeightsLePred110 ω)
  have sum_le_lem_288 : ConvexMeasureConeNs14 (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X') := (convex_measure_eq_lem_3042 h_step_hyp_35458.1).smul _
  have fa : ConvexMeasureConeNs2 X' (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X') := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_35458.1) _
  have sum_ne_zero_of_abs_lem : dist (convexMeasureDef_912 η lam • (IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a) (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X') ≤ τ := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]; exact clip X' h_step_hyp_35458
  have rc : ConvexMeasureExactNs (convexMeasureDef_912 η lam • (IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a) R := ((convex_measure_eq_lem_1712 a _).smul _).mono ha
  generalize convexMeasureDef_912 η lam • (IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a = c at sum_ne_zero_of_abs_lem rc
  have mv : ∀ z, dist (g • (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ z)) (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [convex_measure_le_lem_2070 g (c ⊞₂ z) (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using convex_measure_eq_lem_7224 c z (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.convexMeasureDef_278 c) g
    (δ + 2 * τ) h_step_hyp_35458 h_step_hyp_32772 (fun _ => ⟨sum_le_lem_288, fa, rc, sum_ne_zero_of_abs_lem⟩) sum_le_lem_288 fa
    ((L.convex_measure_iff_lem_138 0).1 (by rwa [L.convex_measure_eq_zero_lem_584])) (by simp [L.convex_measure_eq_zero_lem_368]) (by simp [L.convex_measure_eq_zero_lem_368])
    (fun _ => by rw [L.convex_measure_eq_zero_lem_584]; linarith) (by rw [L.convex_measure_eq_zero_lem_584]; linarith)
    fun i => mv _ (convex_measure_le_of_zmod_lem_134 h hX hi h_step_hyp_35458 h_step_hyp_32772 mvpolyPolyDef_502 h_step_hyp_542 artinGaloisDef_372 (f i) hy)
  have h_step_hyp_5890 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X' X) = mvpoly_poly_eq_lem_28 X' fun ω => X ω + X' ω := by
    show mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X') (convex_measure_eq_lem_1760 g X) = _; rw [h_step_hyp_542, mvpolyPolyDef_502]
  have f₁ : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 X' X) (mvpoly_poly_eq_lem_28 X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := convex_measure_le_lem_2418 (g := g) (Z := mvpoly_poly_eq_lem_28 X' X) (by rw [h_step_hyp_5890]; exact f₁)
    (by rw [h_step_hyp_5890]; exact fun _ _ e => by simp_all) (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ u)
  rw [convex_measure_eq_lem_5218 h_step_hyp_32772 convex_measure_eq_lem_7102 sum_le_lem_288 fa hu, convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g h_step_hyp_35458.1, h_step_hyp_542] at pm
  obtain ⟨eq, polyPrimeDef_4⟩ := convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X u)
  refine convex_measure_prop_lem_398 eq (fun g' E hE => by rw [smul_comm, convex_measure_eq_lem_5350 g' hE.1])
    (convex_measure_iff_lem_102.2 ⟨hX, h_step_hyp_35458, i₂.mono core_arithmetic_eq_lem_17244 convex_measure_eq_lem_7102⟩) ?_
  rw [← mvpolyPolyDef_502, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 X u), polyPrimeDef_4, convex_measure_eq_lem_5090 _ (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X'), convex_measure_eq_lem_5090 (absDef_484 X u)]
  exact pm.trans move

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
