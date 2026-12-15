module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

variable {K : Type} [Field K]
structure Below (W : ConvexMeasureNs210 K) where
  M : ConvexMeasureNs826.{0} K
  φ : M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  polynomial_rings_prop_lem_2038 : ConvexMeasureNs826.ConvexMeasureNs748 φ
  F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F
  map_F : ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (polynomial_rings_prop_lem_2038 Unit) (F x) = W.F x
  act : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace Below
variable {W : ConvexMeasureNs210 K} (b : Below W)
theorem inj_eq_lem_274 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem matrix_linear_eq_lem_104 : Function.Injective (ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit)) :=
  (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).injective
theorem mass_2 : b.M.mass_2 = 1 := b.polynomial_rings_prop_lem_2038.mass_2.symm.trans W.mass
theorem core_arithmetic_eq_lem_21950 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ) (h : x.CombinatoricsGraphNs34) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  ConvexMeasureNs826.ConvexMeasureNs748.inj_exists_lem b.polynomial_rings_prop_lem_2038 <| by
    rw [b.map_act, b.inj_eq_lem_274 h, W.core_arithmetic_eq_lem_21950 g x a h, b.inj_eq_lem_274 (convex_measure_eq_lem_7592.move h g.2)]
theorem core_arithmetic_prop_lem_2670 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) (a a' : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.inj_eq_lem_274 h, ← b.inj_eq_lem_274 h', ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, b.polynomial_rings_prop_lem_2038]
theorem log_card_sum_le_lem : ConvexMeasureNs454 ConvexMeasureNs406.CombinatoricsGraphNs34 b.F := fun I x x' hx hx' => by
  simpa only [b.core_arithmetic_prop_lem_2670 hx hx'] using W.chain I x x' hx hx'
theorem mvpoly_poly_abs_eq_lem (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) : ∃ p q r, ∀ a a',
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = IsAbsLePred114 p q r a a' := by
  simpa only [b.core_arithmetic_prop_lem_2670 h h'] using W.normal x x' h h'
theorem tensorLiouvilleDef_6 (ξ : ℝ≥0) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hξ : ξ ≠ 0) (h : x.CombinatoricsGraphNs34) :
    b.F (x.tensorLiouvilleDef_6 ξ) = ξ • b.F x := b.matrix_linear_eq_lem_104 <| by
  rw [b.map_F _ (convex_measure_eq_lem_7592.scale h (NNReal.coe_pos.2 hξ.bot_lt)), ConvexMeasureNs826.convex_measure_eq_zero_lem_1064,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.matrix_linear_eq_lem_104 <| by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ b.F x := b.matrix_linear_eq_lem_104 <| by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩, W.lift ϱ I x h]
theorem integral_eq_lem_438 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).dist_eq]
theorem convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I)
    (h' : x'.ConvexMeasureNs1992 I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.integral_eq_lem_438 ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.convex_measure_eq_lem_3520 ϱ I x x' h h',
    b.integral_eq_lem_438 ⟨I, h⟩ ⟨I, h'⟩]
theorem core_arithmetic_prop_of_matrix_lem_82 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ i, (y i).CombinatoricsGraphNs34) (a : κ → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((b.F (y i)).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.polynomial_rings_prop_lem_2038 ρ, b.polynomial_rings_prop_lem_2038.matrix_linear_eq_lem_13568]
  simp only [CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858, b.inj_eq_lem_274 (h _)]
theorem power_2 {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ) (h : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i)
        ((b.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))) :=
  (b.core_arithmetic_prop_of_matrix_lem_82 v (fun i => (c.convex_measure_eq_lem_7032 (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.core_arithmetic_prop_of_matrix_lem_82 v (fun i => (c.convex_measure_eq_lem_7032 (h i)).2) a).symm
def convexMeasureDef_26 : ConvexMeasureNs210 K where
  M := b.M
  mass := b.mass_2
  F := b.F
  act := b.act.toConvexMeasureNs1594
  prop_fld_1460 := b.act.matrixLinearDef_900
  core_arithmetic_eq_lem_21950 := b.core_arithmetic_eq_lem_21950
  chain := b.log_card_sum_le_lem
  normal := b.mvpoly_poly_abs_eq_lem
  scale := b.tensorLiouvilleDef_6
  add := b.add
  lift := b.lift
  convex_measure_eq_lem_3520 := b.convex_measure_eq_lem_3520
  power := b.power_2
theorem core_arithmetic_eq_lem_104 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : b.convexMeasureDef_26.M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit) (g • y) = g • ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit) y :=
  FilteredRingGrading.ext (funext fun a => b.map_act g Unit (y.step a))
theorem core_arithmetic_exists_lem_874 : ∀ U ∈ W.IsAbsExistsPred4, ∃ V ∈ b.convexMeasureDef_26.IsAbsExistsPred4, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.inj_eq_lem_274 hx a⟩
theorem core_arithmetic_eq_lem_3306 {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι) :
    b.convexMeasureDef_26.M.ConvexMeasureGenNs b.convexMeasureDef_26.IsAbsExistsPred4 ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := ConvexMeasureNs826.convex_measure_exists_lem_426 b.φ b.core_arithmetic_exists_lem_874 hB
    ⟨A', hA', (ConvexMeasureNs826.convex_measure_prop_lem_620 b.φ (b.polynomial_rings_prop_lem_2038 ι) A A').symm.trans_lt (e ▸ hd)⟩
end Below
theorem val_iff_lem_112 (W : ConvexMeasureNs210 K) :
    ∃ b : Below W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι := by
  classical
  have hF (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) :
      W.F x ∈ Set.range (ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.M.convexMeasureDef_748 W.IsAbsExistsPred4) (ConvexMeasureNs826.convex_measure_mem_lem_338 Unit)) := by
    rw [ConvexMeasureNs826.abs_mem_lem_402]; exact fun a => ConvexMeasureNs826.convex_measure_mem_lem_376 (CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := ConvexMeasureNs826.ConvexMeasureNs1594.prod_eq_zero_of_coeff_lem (𝒰 := W.IsAbsExistsPred4) (⟨W.act, W.prop_fld_1460⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 _ W.M)
    fun g U hU => ConvexMeasureNs826.convex_measure_mem_lem_376 (ConvexMeasureNs210.ConvexMeasureNs104.arithmeticAction (CoreArithmeticNs170.ConvexMeasureNs104.gen hU) g)
  exact ⟨⟨W.M.gen W.IsAbsExistsPred4, W.M.convexMeasureDef_748 W.IsAbsExistsPred4, ConvexMeasureNs826.convex_measure_mem_lem_338,
    fun x => if h : x.CombinatoricsGraphNs34 then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => ConvexMeasureNs826.convex_measure_exists_lem_136⟩
end PlacedTensorLiouville.MatrixLinearNs370
