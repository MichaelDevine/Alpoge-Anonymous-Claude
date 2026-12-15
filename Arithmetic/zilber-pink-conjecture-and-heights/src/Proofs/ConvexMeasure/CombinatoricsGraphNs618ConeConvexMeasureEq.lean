module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1050
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Abs344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureConeNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_eq_of_zmod_lem_44 {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem zmod_eq_lem_764 {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def zmodZmodDef_262 (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem core_arithmetic_eq_lem_11714 {q : ℕ} [NeZero q] {F₁ F₂ : towerBound → ZMod q} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F₁ F₂)) (c : ZMod q) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (convex_measure_eq_lem_4216 (zmodZmodDef_262 q c))


theorem zmod_eq_lem_936 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [zmod_eq_lem_764, zmod_eq_lem_764 x, zmod_eq_lem_764 y, map_add, map_mul, map_natCast]

theorem convex_measure_eq_lem_3734 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    CoreArithmeticNs118 fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem zmod_eq_lem_284 {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : towerBound → ZMod (p ^ (n + 1))} {R R' : towerBound → ρ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}
    (hu : MatrixLinearNs1134 fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = h_step_hyp_41600 o + v * h_zmod_hyp_8 o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = h_zmod_hyp_8 o) :
    MatrixLinearNs1134 fun o => ((h_step_hyp_41600 o, h_zmod_hyp_8 o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, core_arithmetic_prop_lem_2528, hr⟩, val_prod_le_lem_4, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := convex_measure_eq_of_zmod_lem_44 hA' core_arithmetic_prop_lem_2528
    have hb : b = b' := convex_measure_eq_of_zmod_lem_44 hB val_prod_le_lem_4
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (convex_measure_eq_lem_3734 e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem convex_measure_le_lem_4218 {Γ : Type} {L : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : IsConvexMeasureEqPred184 L (IsPrimeLePred116 I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem convex_measure_prop_lem_1564 {W : primeZmodDef_40 p} [W.IsDense] {I₀ : Finset CombinatoricsGraphNs16} {η δ : ℝ} {u u' : W.M.F}
    (hu : ConvexMeasureNs1050 I₀ η u) (h : dist u' u ≤ δ) : ConvexMeasureNs1050 I₀ (η + δ) u' := by
  have hc := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)
  have hC := hc.1.convex_measure_eq_of_closed_lem hc.2
  unfold ConvexMeasureNs1050 at *
  calc dist u' (absDef_484 (IsPrimeLePred116 I₀) u') ≤ dist u' (absDef_484 (IsPrimeLePred116 I₀) u) := convex_measure_le_lem_2912 hC _ (abelian_heights_mem_of_submodule_lem_2 hC u)
    _ ≤ dist u' u + dist u (absDef_484 (IsPrimeLePred116 I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem convex_measure_prop_lem_90 {W : primeZmodDef_40 p} [W.IsDense] {I₀ : Finset CombinatoricsGraphNs16} {Γ Δ : Type} {L : towerBound → Γ}
    {Z : towerBound → Δ} {δ : ℝ} (hL : IsConvexMeasureEqPred184 L (IsPrimeLePred116 I₀)) (h : dist (IsMvpolyPolyIdealEqZeroPred12 W L) (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ δ) : ConvexMeasureNs1050 I₀ δ (IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  have h0 : ConvexMeasureNs1050 I₀ 0 (IsMvpolyPolyIdealEqZeroPred12 W L) := convex_measure_eq_lem_2864 (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (convex_measure_le_lem_4218 hL)) hL)
  simpa using convex_measure_prop_lem_1564 h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

theorem abs_lt_lem_60 {n : ℕ} : ConvexMeasureNs1910 n (Cone.IsPrimeZmodLtPred4 n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.IsPrimeZmodLtPred4; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.IsPrimeZmodLtPred4; split_ifs <;> simp
  · unfold Cone.IsPrimeZmodLtPred4; split_ifs <;> first | omega | simp
  · unfold Cone.IsPrimeZmodLtPred4; simp [show ¬ m < n by omega]

open ConvexMeasureNs444 in
theorem convex_measure_eq_lem_5896 {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : ConvexMeasureNs1910 n ω) :
    wittSubspaceDef_610 ω n = ω + Cone.IsPrimeZmodLtPred4 n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [wittSubspaceDef_610, Cone.IsPrimeZmodLtPred4, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open ConvexMeasureNs444 in
theorem convex_measure_eq_of_zmod_lem_90 (hW : IsConvexMeasureIffPred8) {n : ℕ} {ρ' : Type} {A : towerBound → ZMod (p ^ (n + 1))} {submoduleAbsDef_18 : towerBound → ρ'}
    {SchemesCurvesNs64 F₂ : towerBound → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : ConvexMeasureNs1910 n ω)
    (h_step_hyp_26672 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = SchemesCurvesNs64 o) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleAbsDef_18 o)) (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 F₂)) :
    (primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A submoduleAbsDef_18) =
      (primeZmodDef_20 S n (wittSubspaceDef_610 ω n) SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleAbsDef_18 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : towerBound → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleAbsDef_18 o) with IsConvexMeasureExistsPred82
  have hL : MatrixLinearNs1134 SchemesCurvesNs64 := hU.computable_eq_lem_10
  have h_step_hyp_45158 : primeZmodDef_20 S n (Cone.IsPrimeZmodLtPred4 n 1) SchemesCurvesNs64 = IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 := by
    rw [Cone.convex_measure_eq_lem_1766 S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, zmodZmodDef]
  have h_mem_hyp_862 : Indep SchemesCurvesNs64 Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A submoduleAbsDef_18) = IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z := by
    have h1 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A submoduleAbsDef_18) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 Z) := by
      apply convex_measure_eq_lem_5488
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have h_step_hyp_48210 : A o = A o' := convex_measure_eq_of_zmod_lem_44 ((h_step_hyp_26672 o).trans (h1.trans (h_step_hyp_26672 o').symm)) h3
        show (A o, submoduleAbsDef_18 o) = (A o', submoduleAbsDef_18 o')
        rw [h_step_hyp_48210, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (SchemesCurvesNs64 o, (((((A o)).val / p ^ n : ℕ) : ZMod p), submoduleAbsDef_18 o)) = (SchemesCurvesNs64 o', (((((A o')).val / p ^ n : ℕ) : ZMod p), submoduleAbsDef_18 o'))
        rw [← h_step_hyp_26672 o, ← h_step_hyp_26672 o', h1, h2]
    rw [h1, (convex_measure_eq_zero_lem_1022 h_mem_hyp_862).1]
  have hB : primeZmodDef_20 S n (wittSubspaceDef_610 ω n) SchemesCurvesNs64 = primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 := by
    rw [convex_measure_eq_lem_5896 hω, Cone.convex_measure_eq_lem_6886 S hω abs_lt_lem_60 hL, h_step_hyp_45158]
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hfix, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (MatrixLinearNs1134.matrix_linear_exists_lem_356 hU)
  have hu : primeZmodDef_20 S n ω SchemesCurvesNs64 ∈ ℒ := hmem 0 _ (Cone.abs_mem_lem_258 S hω)
  have hw : primeZmodDef_20 S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.abs_mem_lem_258 S hω)
  have hf : IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ∈ ℒ := h_step_hyp_45158 ▸ hmem 0 _ (Cone.abs_mem_lem_258 S abs_lt_lem_60)
  have abelianHeightsDef_556 : IsConvexMeasureEqPred184 (fun o (α : Fin 2) => ![SchemesCurvesNs64, F₂] α o) (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_step_hyp_26190 : ∀ x ∈ ℒ, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 SchemesCurvesNs64 F₂) x := fun x hx => (hfix x hx).2.mono abelianHeightsDef_556
  have key := (convex_measure_eq_lem_3186 (W := W) hI (convex_measure_eq_lem_3042 hI.1) (convex_measure_eq_lem_6708 hI.1) (h_step_hyp_26190 _ hf)
    (h_step_hyp_26190 _ (h_step_hyp_57356.box _ hu _ hw))).2
  rw [hA, hB]
  calc (primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z)
      = (IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) ⊞₂ (primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂) := by
        rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) (IsMvpolyPolyIdealEqZeroPred12 W Z), convex_measure_eq_lem_5090]
    _ = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ (primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂)) := key.symm
    _ = (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64 ⊞₂ (primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n ω F₂)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z := convex_measure_eq_lem_5090 _ _
    _ = ((primeZmodDef_20 S n ω SchemesCurvesNs64 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) ⊞₂ primeZmodDef_20 S n ω F₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z := by
        rw [← h_step_hyp_57356.convex_measure_eq_lem_18 hf hu hw, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W SchemesCurvesNs64) (primeZmodDef_20 S n ω SchemesCurvesNs64)]



theorem convex_measure_prop_of_zmod_lem_214 (hW : IsConvexMeasureIffPred8) {n : ℕ} {ρ' : Type} {A B : towerBound → ZMod (p ^ (n + 1))} {submoduleAbsDef_18 : towerBound → ρ'}
    {SchemesCurvesNs64 F₂ : towerBound → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : ConvexMeasureNs1910 n a₀) (hc : ConvexMeasureNs1910 n c)
    (h_integral_hyp_50 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ = (a₀ + Cone.IsPrimeZmodLtPred4 (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (h_step_hyp_17014 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = SchemesCurvesNs64 o) (h_step_hyp_16108 : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) (hI : Indep submoduleAbsDef_18 (mvpoly_poly_eq_lem_28 A B)) :
    (primeZmodDef_20 S (n + 1) a A ⊞₂ primeZmodDef_20 S (n + 1) c B) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 =
      (primeZmodDef_20 S n a₀ SchemesCurvesNs64 ⊞₂ primeZmodDef_20 S n c F₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A submoduleAbsDef_18) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : MatrixLinearNs1134 A := hU.computable_eq_lem_10
  have hB : MatrixLinearNs1134 B := (hU.comp (convex_measure_eq_lem_4216 (Equiv.prodComm _ _))).computable_eq_lem_10
  have ha₀' : ConvexMeasureNs1910 (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : ConvexMeasureNs1910 (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have h_step_hyp_45158 : primeZmodDef_20 S (n + 1) (Cone.IsPrimeZmodLtPred4 (n + 1) 1) A = IsMvpolyPolyIdealEqZeroPred12 W A := by
    rw [Cone.convex_measure_eq_lem_1766 S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, zmodZmodDef]
  have hPa : primeZmodDef_20 S (n + 1) a A = primeZmodDef_20 S (n + 1) a₀ A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A := by
    rw [Cone.convex_measure_eq_lem_4094 S h_integral_hyp_50, Cone.convex_measure_eq_lem_6886 S ha₀' abs_lt_lem_60 hA, h_step_hyp_45158]
  have matrix_linear_mem_lem_2736 : primeZmodDef_20 S (n + 1) a₀ A = primeZmodDef_20 S n a₀ SchemesCurvesNs64 := by
    rw [(Cone.convex_measure_eq_lem_5850 S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, zmodZmodDef, h_step_hyp_17014]
  have matrix_eq_lem_588 : primeZmodDef_20 S (n + 1) c B = primeZmodDef_20 S n c F₂ := by
    rw [(Cone.convex_measure_eq_lem_5850 S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, zmodZmodDef, h_step_hyp_16108]
  have h_step_hyp_11562 : Indep A submoduleAbsDef_18 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A submoduleAbsDef_18) = IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 := (convex_measure_eq_zero_lem_1022 h_step_hyp_11562).1
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hfix, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (MatrixLinearNs1134.matrix_linear_exists_lem_356 hU)
  have hu : primeZmodDef_20 S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.abs_mem_lem_258 S ha₀')
  have hw : primeZmodDef_20 S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.abs_mem_lem_258 S hc')
  have hf : IsMvpolyPolyIdealEqZeroPred12 W A ∈ ℒ := h_step_hyp_45158 ▸ hmem 0 _ (Cone.abs_mem_lem_258 S abs_lt_lem_60)
  have abelianHeightsDef_556 : IsConvexMeasureEqPred184 (fun o (α : Fin 2) => ![A, B] α o) (mvpoly_poly_eq_lem_28 A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_step_hyp_26190 : ∀ x ∈ ℒ, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A B) x := fun x hx => (hfix x hx).2.mono abelianHeightsDef_556
  have key := (convex_measure_eq_lem_3186 (W := W) hI (convex_measure_eq_lem_3042 hI.1) (convex_measure_eq_lem_6708 hI.1) (h_step_hyp_26190 _ hf)
    (h_step_hyp_26190 _ (h_step_hyp_57356.box _ hu _ hw))).2
  rw [hPa, ← matrix_linear_mem_lem_2736, ← matrix_eq_lem_588, hF]
  set u := primeZmodDef_20 S (n + 1) a₀ A
  set w := primeZmodDef_20 S (n + 1) c B
  calc ((u ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A) ⊞₂ w) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 = (IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ (u ⊞₂ w)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 := by
        rw [convex_measure_eq_lem_5090 u (IsMvpolyPolyIdealEqZeroPred12 W A), h_step_hyp_57356.convex_measure_eq_lem_18 hf hu hw]
    _ = IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ (u ⊞₂ w)) := convex_measure_eq_lem_5090 _ _
    _ = (IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18) := by rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W submoduleAbsDef_18) (IsMvpolyPolyIdealEqZeroPred12 W A), convex_measure_eq_lem_5090]


end Cone

end AnalyticZeroFree.ConvexMeasureConeNs10
