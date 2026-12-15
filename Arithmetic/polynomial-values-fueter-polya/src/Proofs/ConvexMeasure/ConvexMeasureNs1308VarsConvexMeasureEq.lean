module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : towerBound → ZMod q} {Z : towerBound → Θ}

theorem convex_measure_eq_lem_6956 (hX : MatrixLinearNs1134 X) (hi : Indep X Z) (f : Θ → ℤ) :
    MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => f (Z ω)) ∧ Indep (mvpolyPolyDef_12 X fun ω => f (Z ω)) Z :=
  hi.wittSubspaceDef_454 hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem convex_measure_eq_lem_260 (f : Θ → ℤ) : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 X fun ω => f (Z ω)) (mvpoly_poly_eq_lem_28 X Z) := fun _ _ e => by
  simp only [mvpolyPolyDef_12, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem convex_measure_eq_lem_7102 {A : towerBound → Γ} : IsConvexMeasureEqPred184 A (mvpoly_poly_eq_lem_28 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem inj_eq_lem_156 {A : towerBound → Γ} : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem core_arithmetic_eq_lem_17244 : IsConvexMeasureEqPred184 Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F} {Θ : Type} {X : towerBound → ZMod q} {Z : towerBound → Θ}

theorem convex_measure_le_of_zmod_lem_134 (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {X' : towerBound → ZMod q} (hX' : MatrixLinearNs1134 X')
    (hi' : Indep X' (mvpoly_poly_eq_lem_28 X Z)) {g : convexMeasureDef_312} (mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g X = fun ω => X ω + X' ω) (h_step_hyp_542 : convex_measure_eq_lem_1760 g X' = X') (artinGaloisDef_372 : convex_measure_eq_lem_1760 g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) :
    dist (g • (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ y)))
      (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := convex_measure_eq_lem_6956 hX hi f
  have artin_galois_mem_lem_222 : ConvexMeasureConeNs2 X' (convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X') := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) _
  have IsSumEqZeroPred6 : convex_measure_eq_lem_1760 g (mvpolyPolyDef_12 X fun ω => f (Z ω)) = fun ω => (mvpolyPolyDef_12 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvpolyPolyDef_502 ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun artinGaloisDef_372 ω
    simp only [mvpolyPolyDef_12, Function.comp, e₁, e₂, add_right_comm]
  rw [(convex_measure_eq_lem_3186 hi' ((convex_measure_eq_lem_3042 hX'.1).smul _) artin_galois_mem_lem_222 ((h.eqv.polynomial_rings_exists_lem hV).mono (convex_measure_eq_lem_260 f)) (hy.mono inj_eq_lem_156)).2,
    convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, artin_galois_mem_lem_222 g h_step_hyp_542, hy g artinGaloisDef_372, h.eqv g _ hV, IsSumEqZeroPred6]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 _ (yo (mvpolyPolyDef_12 _ _))]
  exact h.up _ _ (convex_measure_iff_lem_102.2 ⟨hV, hX', (hi'.mono core_arithmetic_eq_lem_17244 (convex_measure_eq_lem_260 f)).symm⟩)

theorem convex_measure_prop_of_zmod_lem_178 (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) {L : ConvexMeasureNs832 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u) (hs : CombinatoricsGraphNs2 L ν ϑ R τ D (mvpoly_poly_eq_lem_28 X Z) (fun i => yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (convexMeasureDef_912 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : towerBound → ZMod q, MatrixLinearNs1134 X' → convexMeasureDef_912 η lam * dist (IsMvpolyPolyIdealEqZeroPred12 W X') ((IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a) ≤ τ) :
    IsConvexMeasureLePred118 (δ + 2 * τ + D) (IsConvexMeasureIffPred24 X (absDef_484 X u)) fun X => convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X := by
  obtain ⟨X', hX', hi'⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨g, mvpolyPolyDef_502, artinGaloisDef_372⟩ := combinatorics_graph_eq_lem_4516 hX (hi'.convex_measure_eq_lem_18 hi).2 fun c => Equiv.addRight c.1
  have h_step_hyp_542 : convex_measure_eq_lem_1760 g X' = X' := congrArg (Prod.fst ∘ ·) artinGaloisDef_372
  set x := convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X'
  set wittSubspaceDef_1026 := convexMeasureDef_912 η lam • (IsMvpolyPolyIdealEqZeroPred12 W X').convex_measure_le_lem_8 a
  have coreArithmeticDef_824 : ConvexMeasureConeNs14 x := (convex_measure_eq_lem_3042 hX'.1).smul _
  have fix : ConvexMeasureConeNs2 X' x := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) _
  have range : ConvexMeasureExactNs wittSubspaceDef_1026 R := ((convex_measure_eq_lem_1712 a _).smul _).mono ha
  have sum_ne_zero_of_abs_lem : dist wittSubspaceDef_1026 x ≤ τ := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]; exact clip X' hX'
  have IsSumEqZeroPred6 := hs X' (fun _ => x) (fun _ => wittSubspaceDef_1026) x (L.convexMeasureDef_278 wittSubspaceDef_1026) g (δ + 2 * τ) hX' hi' (fun _ => ⟨coreArithmeticDef_824, fix, range, sum_ne_zero_of_abs_lem⟩)
    coreArithmeticDef_824 fix ((L.convex_measure_iff_lem_138 0).1 (by rwa [L.convex_measure_eq_zero_lem_584])) (by simp [L.convex_measure_eq_zero_lem_368]) (by simp [L.convex_measure_eq_zero_lem_368])
    (fun _ => by rw [L.convex_measure_eq_zero_lem_584]; linarith) (by rw [L.convex_measure_eq_zero_lem_584]; linarith) fun i => by
      have h_eq_hyp_4466 := convex_measure_eq_lem_7224 wittSubspaceDef_1026 (yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at h_eq_hyp_4466
      linarith [convex_measure_le_lem_2070 g (wittSubspaceDef_1026 ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y)),
        convex_measure_le_of_zmod_lem_134 h hX hi hX' hi' mvpolyPolyDef_502 h_step_hyp_542 (congrArg (Prod.snd ∘ ·) artinGaloisDef_372) (f i) hy]
  have h_step_hyp_10400 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X' X) = mvpoly_poly_eq_lem_28 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun h_step_hyp_542 ω) (congrFun mvpolyPolyDef_502 ω)
  have proj := (convex_measure_le_lem_2418 (g := g) (Z := mvpoly_poly_eq_lem_28 X' X) (h_step_hyp_10400 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (h_step_hyp_10400 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans IsSumEqZeroPred6
  obtain ⟨eqv, self⟩ := convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X u)
  rw [convex_measure_eq_lem_5218 hi' convex_measure_eq_lem_7102 coreArithmeticDef_824 fix hu, convex_measure_eq_lem_3814, fix g h_step_hyp_542, ← self, eqv g X hX, mvpolyPolyDef_502, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 x] at proj
  exact convex_measure_prop_lem_398 eqv (fun g E hE => by rw [smul_comm, convex_measure_eq_lem_5350 g hE.1])
    (convex_measure_iff_lem_102.2 ⟨hX, hX', (hi'.mono core_arithmetic_eq_lem_17244 convex_measure_eq_lem_7102).symm⟩) proj

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
