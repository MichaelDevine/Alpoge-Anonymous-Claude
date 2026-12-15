module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (ConvexMeasureStruct130 disjoint_card_exists_lem_2 convex_measure_prop_lem_664 card_eq_lem_652 convex_measure_prop_lem_56 convex_measure_eq_of_disjoint_lem_2)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_iff_lem_158 core_arithmetic_eq_lem_17486 convex_measure_prop_lem_172 convex_measure_eq_lem_6298 convex_measure_prop_of_card_lem_18 convex_measure_eq_lem_7358)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (witt_subspace_eq_lem_1874)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Loc (mvpoly_poly_eq_lem_28)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsPolynomialRingsExistsPred102 surj_zmod_exists_lem discr_measurable_eq_lem matrix_linear_eq_of_lin_indep_zmod_lem_12 matrix_linear_prop_of_zmod_lem_22 convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

private theorem bij_zmod_eq_lem_6 (x : ZMod (p ^ (j + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem matrix_linear_eq_of_zmod_lem_70 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) :
    zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a :=
  Finsupp.ext fun _ => zmod_le_lem_16 _ _

theorem prime_zmod_le_lem_6 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b :=
  Finsupp.ext fun _ => zmod_eq_lem_190 _ _

theorem matrix_linear_exists_of_zmod_lem_8 (s : ZMod p) (a : IsSubmoduleIffPred42 p j) :
    zmodZmodDef_66 ((s.val : ZMod (p ^ (j + 1))) • a) = s • zmodZmodDef_66 a := by
  rw [matrix_linear_eq_of_zmod_lem_70, bij_zmod_eq_lem_6, map_natCast, ZMod.natCast_zmod_val]

theorem zmod_eq_lem_800 (i : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j) = Finsupp.single i 1 := by
  ext m; simp [zmodZmodDef_66, convexMeasureDef_40, Finsupp.single_apply, bij_zmod_eq_lem_6]

private theorem matrix_linear_prop_lem_2106 (g : MatrixLinearNs806 p j) (l : ℕ) :
    ((surj_zmod_exists_lem (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = zmodZmodDef_66 (matrix_linear_exists_lem g l) := by
  rw [← zmod_eq_lem_800]; exact (surj_zmod_exists_lem (p := p) (n := j)).choose_spec.2.1 g _

private theorem matrix_linear_ne_zero_lem_550 (g : MatrixLinearNs806 p j) (l : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g l) ≠ 0 := by
  rw [← matrix_linear_prop_lem_2106]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((surj_zmod_exists_lem (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) : LinearIndependent (ZMod p) ![zmodZmodDef_66 (matrix_linear_exists_lem g 0), zmodZmodDef_66 (matrix_linear_exists_lem g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((surj_zmod_exists_lem (p := p) (n := j)).choose g).1.toLinearMap
    ((surj_zmod_exists_lem (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (matrix_linear_prop_lem_2106 g _).symm

def zmodZmodDef_6 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem lin_indep_zmod_ne_lem (s : OnePoint (ZMod p)) : s ≠ zmodZmodDef_6 s := by
  induction s using OnePoint.rec <;> simp [zmodZmodDef_6]

theorem lin_indep_zmod_prop_lem_2 {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![absZmodDef_44 p d d' s, absZmodDef_44 p d d' (zmodZmodDef_6 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [absZmodDef_44, zmodZmodDef_6] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem matrix_linear_ne_zero_of_lin_indep_zmod_lem {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    absZmodDef_44 p d d' s ≠ 0 :=
  (lin_indep_zmod_prop_lem_2 h s).ne_zero 0

structure ArtinGaloisNs1328 (g g' : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : Prop where
  line : artinGaloisDef_1418 (matrix_linear_exists_lem g' 0) = absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s
  prop_fld_490 : artinGaloisDef_1418 (matrix_linear_exists_lem g' 1) = absZmodDef_26 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s
  prop_fld_2072 : zmodZmodDef_66 (matrix_linear_exists_lem g' 0) = absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) s
  prop_fld_2012 : zmodZmodDef_66 (matrix_linear_exists_lem g' 1) = absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (zmodZmodDef_6 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' ({0, 1} : Finset ℕ))

theorem matrix_linear_exists_of_zmod_lem_2 (g : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : ∃ g', ArtinGaloisNs1328 g g' s := by
  have h := lin_indep_zmod_eq_lem_8 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := zmod_eq_of_lin_indep_lem_2 ![matrix_linear_exists_lem g 1, matrix_linear_exists_lem g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : matrix_linear_exists_lem g' 0 = matrix_linear_exists_lem g 1 := hg 0
    have e₁ : matrix_linear_exists_lem g' 1 = matrix_linear_exists_lem g 0 := hg 1
    refine ⟨g', congrArg artinGaloisDef_1418 e₀, congrArg artinGaloisDef_1418 e₁, congrArg zmodZmodDef_66 e₀, by simp [e₁, absZmodDef_44, zmodZmodDef_6], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have IsPolynomialRingsExistsPred102 : zmodZmodDef_66 (matrix_linear_exists_lem g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • matrix_linear_exists_lem g 1) =
        zmodZmodDef_66 (matrix_linear_exists_lem g 0) + s • zmodZmodDef_66 (matrix_linear_exists_lem g 1) := by
      rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8]
    obtain ⟨g', hg⟩ := zmod_eq_of_lin_indep_lem_2 ![matrix_linear_exists_lem g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • matrix_linear_exists_lem g 1, matrix_linear_exists_lem g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact IsPolynomialRingsExistsPred102
        · rfl)
      Fin.valEmbedding
    have e₀ : matrix_linear_exists_lem g' 0 = matrix_linear_exists_lem g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • matrix_linear_exists_lem g 1 := hg 0
    have e₁ : matrix_linear_exists_lem g' 1 = matrix_linear_exists_lem g 1 := hg 1
    refine ⟨g', ?_, congrArg artinGaloisDef_1418 e₁, (congrArg zmodZmodDef_66 e₀).trans IsPolynomialRingsExistsPred102, congrArg zmodZmodDef_66 e₁, ?_⟩
    · rw [e₀, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem matrix_linear_ne_zero_lem_858 (i : ℕ) : artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i) = artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i) :=
  matrix_linear_eq_lem_716 convexMeasureDef_470 i

theorem lin_indep_zmod_exists_lem (g : MatrixLinearNs806 p j) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (matrix_linear_eq_of_lin_indep_zmod_lem_12 convexMeasureDef_470 ![matrix_linear_exists_lem g 0, matrix_linear_exists_lem g 1] (by
    convert lin_indep_zmod_eq_lem_8 g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem matrix_linear_eq_lem_5208 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_lin_indep_zmod_lem_12 convexMeasureDef_470 (fun _ : Fin 1 => matrix_linear_exists_lem g i)
    (linearIndependent_unique_iff.2 (matrix_linear_ne_zero_lem_550 g i)))).1 0

theorem convex_measure_eq_lem_6604 {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ E₁ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) ∧ convex_measure_eq_lem_1760 σ E₂ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) :=
  CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 hE.1 (lin_indep_zmod_exists_lem 1).1
    (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hE (lin_indep_zmod_exists_lem 1))

private theorem zmod_exists_lem_40 (q l : ℕ) : DependsOn (artinGaloisDef_50 q l) ({val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) :=
  fun ω ω' h => by simp only [artinGaloisDef_50, h (val_iff_lem_8 q l) (by simp)]

theorem matrix_linear_eq_of_zmod_lem_86 {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) :
    ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ E₁ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) ∧ convex_measure_eq_lem_1760 σ E₂ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) ∧
      IsConvexMeasureExistsPred126 p j (convex_measure_eq_lem_1760 σ Z) := by
  have hq := prime_zmod_le_lem_6 p j
  obtain ⟨I₁, hI₁⟩ := IsConvexMeasureExistsPred82.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (val_iff_lem_8 (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (CombinatoricsGraphNs104.ConvexMeasureStruct130 (insert (val_iff_lem_8 (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [CombinatoricsGraphNs104.ConvexMeasureStruct130, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ ConvexMeasureTypeclass.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (val_iff_lem_8 (p ^ (j + 1) + 1) k) I₁ with matrix_eq_zero_lem_168
  set N := Fintype.card (CombinatoricsGraphNs104.ConvexMeasureStruct130 J) with h_step_hyp_12946
  have hn : val_iff_lem_8 N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (CombinatoricsGraphNs104.ConvexMeasureStruct130 {val_iff_lem_8 N k'}) = N :=
    CombinatoricsGraphNs104.disjoint_card_exists_lem_2 (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have h_eq_hyp_426 : (WittSubspaceNs122.core_arithmetic_le_lem_6 {val_iff_lem_8 N k'}).Is fun ω => e (IsPrimeLePred116 {val_iff_lem_8 N k'} ω) :=
    CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (by rw [← convex_measure_iff_lem_304 {val_iff_lem_8 N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have h_det_hyp_82 : MatrixLinearNs1134 fun ω => e (IsPrimeLePred116 {val_iff_lem_8 N k'} ω) := CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 h_eq_hyp_426 hcard
  obtain ⟨g, h_step_hyp_6388, -⟩ := CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_2 (Finset.disjoint_singleton_left.2 hn)
    h_eq_hyp_426 (CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (convex_measure_iff_lem_304 J)) h_det_hyp_82 (discr_measurable_eq_lem J)
  have h_lt_hyp_1028 : DependsOn (convex_measure_eq_lem_1760 g Z) ↑({val_iff_lem_8 N k'} : Finset CombinatoricsGraphNs16) := by
    refine CombinatoricsGraphNs104.convex_measure_prop_lem_664 (CombinatoricsGraphNs104.card_eq_lem_652 h_eq_hyp_426) ?_
    rw [← h_step_hyp_6388]
    have hJ' : DependsOn Z (J : Set CombinatoricsGraphNs16) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (IsPrimeLePred116 J)) ω ω' := e
      rw [convex_measure_iff_lem_304] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have h_lin_indep_not_hyp : ∀ l, DependsOn (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) l)) ↑({val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 l)} : Finset CombinatoricsGraphNs16) :=
    fun l => by rw [matrix_linear_ne_zero_lem_858]; exact zmod_exists_lem_40 _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have h_le_hyp_10418 : Indep (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1))) (convex_measure_eq_lem_1760 g Z) := by
    refine convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.convex_measure_prop_lem_56 (h_lin_indep_not_hyp 0) (h_lin_indep_not_hyp 1)) h_lt_hyp_1028
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j)
  obtain ⟨h, h_eq_hyp_1824, h_le_hyp_14702⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (Loc.mvpoly_poly_eq_lem_28 (MatrixLinearNs1134.convex_measure_eq_lem_1760 hE g).1 ⟨_, h_lt_hyp_1028⟩)
      (Loc.mvpoly_poly_eq_lem_28 hU.1 ⟨_, h_lt_hyp_1028⟩)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 (Indep.convex_measure_eq_lem_1760 IsConvexMeasureExistsPred82 g) h_le_hyp_10418
        (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (MatrixLinearNs1134.convex_measure_eq_lem_1760 hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{val_iff_lem_8 N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [CombinatoricsGraphNs104.witt_subspace_eq_lem_1874]; exact congrArg (fun F ω => (F ω).1) h_eq_hyp_1824
  · rw [CombinatoricsGraphNs104.witt_subspace_eq_lem_1874]; exact congrArg (fun F ω => (F ω).2) h_eq_hyp_1824
  · rw [CombinatoricsGraphNs104.witt_subspace_eq_lem_1874, h_le_hyp_14702]; exact h_lt_hyp_1028
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem zmod_eq_lem_660 (σ : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (σ • x) = norm_integral_eq_of_measurable_lem x :=
  (congrArg (dist _) (convex_measure_eq_zero_lem_972 σ).symm).trans (dist_smul σ x 0)

theorem matrix_linear_eq_of_zmod_lem_132 {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : convexMeasureDef_312) (s) : σ • convexMeasureDef_462 q y E₁ E₂ s = convexMeasureDef_462 q y (convex_measure_eq_lem_1760 σ E₁)
        (convex_measure_eq_lem_1760 σ E₂) s := by
  have hl := matrix_linear_prop_of_zmod_lem_22 hE s
  rw [convexMeasureDef_462, convexMeasureDef_462, convex_measure_eq_lem_3814, hq σ _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hl.1),
    hy σ _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem matrix_linear_prop_lem_2164 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) : (convexMeasureDef_594 convexMeasureDef_470 g 0).MatrixLinearNs2764 W
    (x (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) := by
  have hq := prime_zmod_le_lem_6 p j
  have core_arithmetic_eq_lem_15176 : convex_measure_eq_lem_1760 (rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹ (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) := by
    rw [← map_inv, artinGaloisDef_1418, zmod_le_lem_22 convexMeasureDef_470 hq]
    congr 1
    show (g⁻¹ * g).1 (convexMeasureDef_40 1) = convexMeasureDef_40 1
    rw [inv_mul_cancel]
    rfl
  change ConvexMeasureNs352 W {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 0)} ((rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹ • x (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)))
  rw [hx _ _ (matrix_linear_eq_lem_5208 g 1), core_arithmetic_eq_lem_15176]
  have hl : ConvexMeasureConeNs26 {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 1)} (x (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1))) :=
    ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (Eqv.polynomial_rings_exists_lem hx (matrix_linear_eq_lem_5208 1 1))
      (by rw [matrix_linear_ne_zero_lem_858]; exact zmod_exists_lem_40 _ _)
  refine ConvexMeasureConeNs26.IsTensorLiouvilleLtPred hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem MatrixLinearNs1824.IsTensorLiouvilleLtPred {y : W.M.F} (hy : MatrixLinearNs1824 p j y) (i : ℕ) : (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).MatrixLinearNs2764 W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change ConvexMeasureNs352 W {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)} ((rho (p ^ (j + 1)) convexMeasureDef_470 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred hI (Finset.disjoint_singleton_left.2 (hA _))

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
