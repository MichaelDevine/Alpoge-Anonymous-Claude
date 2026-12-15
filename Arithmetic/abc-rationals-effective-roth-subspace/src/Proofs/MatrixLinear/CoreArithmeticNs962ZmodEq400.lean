module

public import Proofs.CoreArithmetic.CoreArithmeticNs962PolynomialRingsLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart13

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : MatrixLinearNs806 p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_eq_lem_400 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : towerBound) :
    sum_eq_lem_32 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => artinGaloisDef_50 q (ι l) ω) a := rfl

theorem matrix_linear_eq_of_lin_indep_lem_4 {R : Type} [CommRing R] (g : MatrixLinearDigitsNs R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem matrix_exists_lem_84 {R : Type} [CommRing R] [Nontrivial R] {g g' : MatrixLinearDigitsNs R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (matrix_linear_eq_of_lin_indep_lem_4 g s)
  let b' := (Module.Basis.span (matrix_linear_eq_of_lin_indep_lem_4 g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem submodule_zmod_eq_lem_24 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (matrix_linear_exists_lem g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (IsSubmoduleIffPred42 p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_submodule_zmod_lem_12 {a : IsSubmoduleIffPred42 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s)) :
    IsConvexMeasureEqPred184 (sum_eq_lem_32 _ ι a) fun ω (l : s) => matrixLinearDef_1116 ι g l ω := fun ω ω' e => by
  rw [zmod_eq_lem_400, zmod_eq_lem_400]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem sum_zmod_eq_lem_24 {R : Type} [CommRing R] [Fintype R] {E : σ → towerBound → R} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E ω :=
  hE.comp (convex_measure_prop_of_surj_lem_8 M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem prime_integral_eq_lem {R : Type} [AddCommGroup R] [Fintype R] {E : σ → towerBound → R} (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure MatrixLinearNs2216 (x : ConvexMeasureNs1340 W (j + 1)) (m : ℝ) : Prop where
  convex_measure_eq_lem_1910 : ConvexMeasureStruct116 x
  flat : Le x x
  abs_eq_lem_1510 : Le x (IsMvpolyPolyIdealEqZeroPred12 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, MatrixLinearNs1134 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : ConvexMeasureNs1340 W (j + 1)) (g : MatrixLinearNs806 p j) (s : Finset ℕ) : W.M.F := core_arithmetic_prop_lem_1546 s fun l => x (matrixLinearDef_1116 ι g l)

variable {x y : ConvexMeasureNs1340 W (j + 1)} {m : ℝ}
theorem matrix_linear_eq_lem_10644 (hx : Eqv x) (g' : MatrixLinearNs806 p j) : rho _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun l _ => by rw [hx _ _ (core_arithmetic_eq_lem_2434 ι g l), disjoint_eq_lem_74]
theorem matrix_linear_eq_lem_11914 (hx : Eqv x) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (closed_disjoint_abs_exists_lem _).1.core_arithmetic_prop_lem_1546 fun l hl =>
    (hx.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 ι g l)).convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_zmod_lem_2 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem matrix_linear_prop_lem_978 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) :
    MatrixLinearNs2216 (G.up (j + 1)) (j * absDef_16 η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.zmod_lt_lem_36 h j.le_succ
  ⟨a, b, c, d, e⟩

theorem convex_measure_exists_lem_52 (hx : ConvexMeasureStruct116 x) {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y :=
  let ⟨one, ind⟩ := convex_measure_iff_lem_316.1 hE
  convex_measure_mem_lem_294 ind fun α => ⟨hx.coreArithmeticDef_824 _ (one α), hx.eqv.polynomial_rings_exists_lem (one α)⟩

theorem matrix_linear_eq_of_matrix_zmod_lem_40 (hx : MatrixLinearNs2216 x m) {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_exists_lem_52 hx.convex_measure_eq_lem_1910 (sum_zmod_eq_lem_24 hE unit)
    obtain ⟨h_step_hyp_57072, h_step_hyp_38676, mem', -⟩ := convex_measure_exists_lem_52 hx.convex_measure_eq_lem_1910 (sum_zmod_eq_lem_24 hE unit')
    have row : matrix_linear_prop_of_mvpoly_poly_lem_16 (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => matrix_linear_prop_of_mvpoly_poly_lem_16 (M a) E ω + n • matrix_linear_prop_of_mvpoly_poly_lem_16 (M b) E ω := by
      funext ω
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.convex_measure_eq_lem_4176 hab mem, h_step_hyp_38676.convex_measure_eq_lem_4176 hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.polynomial_rings_eq_zero_lem_4 hx.convex_measure_eq_lem_1910.eqv hx.convex_measure_eq_lem_1910.eqv n (prime_integral_eq_lem (sum_zmod_eq_lem_24 hE unit) hab)]
    refine congrArg _ (convex_measure_eq_lem_5068 fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (matrix_linear_prop_of_matrix_zmod_lem_10 ∅ P ⟨isUnit_one, convex_measure_eq_lem_5068 fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (convex_measure_eq_lem_5068 fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((convex_measure_iff_lem_316.1 (sum_zmod_eq_lem_24 hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem matrix_linear_mem_lem_1100 (hx : ConvexMeasureStruct116 x) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ l ∈ s, x (matrixLinearDef_1116 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y :=
  (convex_measure_exists_lem_52 hx (core_arithmetic_eq_lem_23982 ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem matrix_linear_eq_of_submodule_zmod_lem_18 (hx : MatrixLinearNs2216 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨polynomial_rings_le_lem_14 p j⟩
  obtain ⟨i, M, hM, row⟩ := matrix_exists_lem_84 e
  obtain ⟨𝒦, flat, mem, -⟩ := matrix_linear_mem_lem_1100 hx.convex_measure_eq_lem_1910 ι g s
  obtain ⟨h_step_hyp_57072, h_step_hyp_38676, mem', -⟩ := matrix_linear_mem_lem_1100 hx.convex_measure_eq_lem_1910 ι g' s'
  have left : V ι x g s = core_arithmetic_prop_lem_1546 Finset.univ fun α : s => x (matrixLinearDef_1116 ι g α) :=
    flat.core_arithmetic_eq_of_sum_lem_12 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => tensorLiouvilleDef_126 z (x (matrixLinearDef_1116 ι g l))).symm
  have right : V ι x g' s' = core_arithmetic_prop_lem_1546 Finset.univ fun α : s => x (matrixLinearDef_1116 ι g' (i α)) :=
    h_step_hyp_38676.core_arithmetic_eq_of_sum_lem_12 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => tensorLiouvilleDef_126 z (x (matrixLinearDef_1116 ι g' l))).symm.trans
        (i.sum_comp fun α => tensorLiouvilleDef_126 z (x (matrixLinearDef_1116 ι g' α))).symm
  rw [left, right, ← matrix_linear_eq_of_matrix_zmod_lem_40 hx (core_arithmetic_eq_lem_23982 ι g s) hM]
  refine convex_measure_eq_lem_5068 fun α _ => congrArg x (funext fun ω => ?_)
  rw [matrixLinearDef_1116, matrix_linear_exists_lem, row, zmod_eq_lem_400, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem matrix_linear_eq_lem_8062 (hx : MatrixLinearNs2216 x m) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  matrix_linear_eq_of_submodule_zmod_lem_18 hx (submodule_zmod_eq_lem_24 hg).symm

theorem matrix_linear_eq_lem_6704 (hx : ConvexMeasureStruct116 x) : ConvexMeasureConeNs14 (V ι x g s) :=
  let ⟨_, flat, mem, coreArithmeticDef_824⟩ := matrix_linear_mem_lem_1100 hx ι g s
  coreArithmeticDef_824 _ (flat.core_arithmetic_mem_lem_430 mem)
theorem matrix_linear_mem_lem_2768 (hx : Eqv x) : V ι x g s ∈ ArtinGaloisNs1492 W ι g :=
  core_arithmetic_eq_lem_9846.core_arithmetic_prop_lem_1546 fun l _ => core_arithmetic_mem_lem_656 (hx.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 ι g l))

theorem matrix_linear_eq_lem_12036 (hx : ConvexMeasureStruct116 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : ConvexMeasureConeNs2 (matrixLinearDef_1116 ι g i) u) :
    tensorLiouvilleDef_126 (V ι x g s) u = tensorLiouvilleDef_126 (x (matrixLinearDef_1116 ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := matrix_linear_mem_lem_1100 hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (matrixLinearDef_1116 ι g i) := by
    rw [convex_measure_eq_lem_5090, V, V, ← convex_measure_eq_lem_5106 (u := fun l => x (matrixLinearDef_1116 ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => matrixLinearDef_1116 ι g l ω) (matrixLinearDef_1116 ι g i) :=
    (core_arithmetic_eq_of_disjoint_lem_18 ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : ConvexMeasureConeNs2 (fun ω (l : s.erase i) => matrixLinearDef_1116 ι g l ω) (V ι x g (s.erase i)) :=
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun l hl => (hx.eqv.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (convex_measure_eq_lem_7626 ind (x' := 0) (matrix_linear_eq_lem_6704 hx) (fun _ _ => (convex_measure_eq_zero_lem_578 _).le) (by simpa using matrix_linear_eq_lem_6704 hx) fix
    (closed_abs_eq_lem_2 _).1.zero (hx.eqv.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 ι g i)) hu).2.1
  rw [split, ← convex_measure_eq_lem_2438 u, this, convex_measure_eq_zero_lem_128, zero_add, convex_measure_eq_lem_2438]

theorem matrix_linear_eq_of_supp_lem_4 (hx : MatrixLinearNs2216 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    tensorLiouvilleDef_126 (V ι x g s) (ConvexMeasureNs86 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(core_arithmetic_eq_lem_15524 ι g β).integral_eq_lem_164 _ (matrix_linear_mem_lem_2768 hx.convex_measure_eq_lem_1910.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(core_arithmetic_eq_lem_6690 ι g l).top, matrix_linear_eq_lem_12036 hx.convex_measure_eq_lem_1910 (hβ hl) (convex_measure_eq_lem_6708 (core_arithmetic_eq_lem_2434 ι g l).1), convex_measure_eq_lem_500,
    hx.mass _ (core_arithmetic_eq_lem_2434 ι g l)]

theorem sum_mem_lem_816 : ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (IsMvpolyPolyIdealEqZeroPred12 W) g s := by
  refine (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 (CombinatoricsGraphNs372.core_arithmetic_prop_lem_1546 core_arithmetic_eq_lem_9846 fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := core_arithmetic_eq_lem_15524 (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [sum_mem_lem_1868, one_smul] at this

theorem matrix_linear_eq_of_zmod_lem_40 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) {A B : ℕ → towerBound → ZMod (p ^ (j + 1))}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (core_arithmetic_prop_lem_1546 s fun l => x (A l)) ⊞₂ (core_arithmetic_prop_lem_1546 s fun l => y (B l)) = core_arithmetic_prop_lem_1546 s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : MatrixLinearNs1134 fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (convex_measure_eq_lem_4216 (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := convex_measure_iff_lem_316.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_mem_lem_294 ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.coreArithmeticDef_824 _ (one (.inl l)), hx.eqv.polynomial_rings_exists_lem (one (.inl l))⟩, ⟨hy.coreArithmeticDef_824 _ (one (.inr l)), hy.eqv.polynomial_rings_exists_lem (one (.inr l))⟩])
  exact (flat.convex_measure_eq_lem_5844 (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem matrix_linear_eq_lem_10944 (hx : MatrixLinearNs2216 x m) {τ : convexMeasureDef_312} (hτ : CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V convexMeasureDef_470 x 1 (Finset.range d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) =
      V convexMeasureDef_400 x 1 (Finset.range d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  have one : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, matrixLinearDef_1116 ι (1 : MatrixLinearNs806 p j) l = artinGaloisDef_50 _ (ι l) := matrix_linear_eq_lem_716
  have h_eq_hyp_4756 := core_arithmetic_eq_lem_4472 (core_arithmetic_eq_lem_3092 (polynomial_rings_le_lem_14 p j) (Finset.range d))
  have IsSumEqZeroPred6 : τ • V convexMeasureDef_470 x 1 (Finset.range d) =
      core_arithmetic_prop_lem_1546 (Finset.range d) fun l => x fun ω => artinGaloisDef_50 _ (convexMeasureDef_400 l) ω + artinGaloisDef_50 _ (convexMeasureDef_470 l) ω := by
    rw [V, abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 fun l hl => ?_
    rw [hx.convex_measure_eq_lem_1910.eqv _ _ (core_arithmetic_eq_lem_2434 convexMeasureDef_470 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [IsSumEqZeroPred6, ← (sum_mem_lem_1650 one).1, sum_mem_lem_816, V, V]
  simp only [co]
  rw [matrix_linear_eq_of_zmod_lem_40 (A := fun l => artinGaloisDef_50 _ (convexMeasureDef_400 l)) hx.convex_measure_eq_lem_1910 convex_measure_eq_lem_1964 h_eq_hyp_4756,
    matrix_linear_eq_of_zmod_lem_40 (A := fun l ω => artinGaloisDef_50 _ (convexMeasureDef_400 l) ω + artinGaloisDef_50 _ (convexMeasureDef_470 l) ω) hx.convex_measure_eq_lem_1910 convex_measure_eq_lem_1964 (core_arithmetic_eq_lem_11714 h_eq_hyp_4756)]
  refine convex_measure_eq_lem_5068 fun l _ => hx.abs_eq_lem_1510 _ _ ?_
  exact prime_integral_eq_lem (convex_measure_eq_lem_5760 (polynomial_rings_le_lem_14 p j) ⟨![convexMeasureDef_400 l, convexMeasureDef_470 l], by simp [Function.Injective, Fin.forall_fin_two,
                                                                                  core_arithmetic_iff_lem_1036, (core_arithmetic_iff_lem_1036 l l).symm]⟩) (zero_ne_one' (Fin 2))

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
