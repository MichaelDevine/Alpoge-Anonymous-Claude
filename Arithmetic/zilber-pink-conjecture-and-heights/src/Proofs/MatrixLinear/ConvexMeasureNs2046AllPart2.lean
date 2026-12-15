module

public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90

public import Proofs.CoreArithmetic.ConvexMeasureNs2046CoreArithmeticEqPart2

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046 (core_arithmetic_eq_zero_lem_86)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsAbsZmodEqPred2 convex_measure_eq_lem_3964 convex_measure_prop_lem_556 IsMatrixLinearEventuallyPred18 matrixLinearDef_1534 inj_eq_lem_268)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (zmodDef_72)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

open CoreArithmeticNs3666

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def core_arithmetic_eq_lem_22754 (g : MatrixLinearNs2728 p) : convexMeasureDef_312 := rho p all g

theorem submodule_zmod_mem_lem_4 (g : MatrixLinearNs2728 p) (d : ArtinGaloisStruct14 p) : convex_measure_eq_lem_1760 (core_arithmetic_eq_lem_22754 g) (sum_eq_lem_32 p all d) = sum_eq_lem_32 p all (g.1 d) :=
  zmod_le_lem_22 all hp.out.two_le g d

theorem submodule_supp_zmod_mem_lem {d : ArtinGaloisStruct14 p} (h : IsSuppSubsetPred2 p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem submodule_supp_zmod_le_lem {g : MatrixLinearNs2728 p} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 (R := ZMod p) g i) {d : ArtinGaloisStruct14 p}
    (h : IsSuppSubsetPred2 p i d) : IsSuppSubsetPred2 p i (g.1 d) := by
  exact ConvexMeasureNs524.supp_eq_of_zmod_lem_2 hg h

structure CombinatoricsGraphNs26 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (CombinatoricsGraphNs26 i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def CombinatoricsGraphNs26.convexMeasureDef_662 (c : CombinatoricsGraphNs26 i u u') (p : ℕ) [Fact p.Prime] : MatrixLinearNs2728 p := IsMatrixLinearEventuallyPred18 c.σ c.fin

private theorem CombinatoricsGraphNs26.matrix_linear_eq_lem_4166 (c : CombinatoricsGraphNs26 i u u') (v : ArtinGaloisStruct14 p) :
    (c.convexMeasureDef_662 p).1 v = Finsupp.mapDomain c.σ v := by
  simp [CombinatoricsGraphNs26.convexMeasureDef_662, IsMatrixLinearEventuallyPred18, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_1206 (c : CombinatoricsGraphNs26 i u u') (n : ℕ) : (c.convexMeasureDef_662 p).1 (e p n) = e p (c.σ n) := by
  rw [c.matrix_linear_eq_lem_4166]
  exact Finsupp.mapDomain_single

theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_4036 (c : CombinatoricsGraphNs26 i u u') {d : ArtinGaloisStruct14 p} (h : IsSuppSubsetPred2 p i d) : (c.convexMeasureDef_662 p).1
    (zmodDef_72 u d) = zmodDef_72 u' d := by
  rw [c.matrix_linear_eq_lem_4166]
  simp only [zmodDef_72, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem matrix_linear_eq_zero_lem_808 (v : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) (m : ℕ) : matrixLinearDef_1534 v φ (e p (v m)) = φ (e p m) := by
  simpa [zmodDef_72, e] using inj_eq_lem_268 v φ (e p m)

theorem combinatorics_graph_eq_zero_lem_584 {φ : PolynomialRingsNs232 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    matrixLinearDef_1534 u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [matrix_linear_eq_zero_lem_808]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact core_arithmetic_eq_zero_lem_86 φ hr

theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_5102 (c : CombinatoricsGraphNs26 i u u') {φ : PolynomialRingsNs232 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    IsAbsZmodEqPred2 (c.convexMeasureDef_662 p) (matrixLinearDef_1534 u φ) = matrixLinearDef_1534 u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, IsAbsZmodEqPred2, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.convexMeasureDef_662 p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.combinatorics_graph_eq_lem_1206, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show matrixLinearDef_1534 u φ (e p (c.σ.symm n)) = matrixLinearDef_1534 u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, matrix_linear_eq_zero_lem_808, c.eq m hm, matrix_linear_eq_zero_lem_808]
  · push Not at hr
    rw [combinatorics_graph_eq_zero_lem_584 h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      combinatorics_graph_eq_zero_lem_584 h hr]

omit hp in
theorem inj_disjoint_eq_lem : Function.Injective (val_iff_lem_8 p) := by
  intro a b hab
  simpa [val_iff_lem_8] using congrArg Prod.snd hab

theorem combinatorics_graph_iff_lem_206 (S : Finset ℕ) (ω ω' : towerBound) :
    coreArithmeticDef_826 (S.image (val_iff_lem_8 p)) ω ω' ↔ ∀ l ∈ S, artinGaloisDef_50 p l ω = artinGaloisDef_50 p l ω' := by
  rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => ConvexMeasureNs524.combinatorics_graph_iff_lem_426.symm

private theorem CombinatoricsGraphNs26.matrix_linear_eq_lem_758 (c : CombinatoricsGraphNs26 i u u') (l : ℕ) (ω : towerBound) :
    artinGaloisDef_50 p l ((core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1.symm ω) = artinGaloisDef_50 p (c.σ l) ω := by
  have hf := congrFun (submodule_zmod_mem_lem_4 (c.convexMeasureDef_662 p) (e p l)) ω
  rw [c.combinatorics_graph_eq_lem_1206] at hf
  simpa [convex_measure_eq_lem_1760, e, matrix_linear_eq_lem_716] using hf

theorem CombinatoricsGraphNs26.convex_measure_eq_lem_6970 (c : CombinatoricsGraphNs26 i u u') (S : Finset ℕ) :
    (coreArithmeticDef_826 (S.image (val_iff_lem_8 p))).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = coreArithmeticDef_826 ((S.image c.σ).image (val_iff_lem_8 p)) := by
  ext ω ω'
  rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_206, combinatorics_graph_iff_lem_206, Finset.forall_mem_image]
  simp only [c.matrix_linear_eq_lem_758 (p := p)]

theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_1886 (c : CombinatoricsGraphNs26 i u u') (S : Finset ℕ) :
    (IsTensorLiouvilleLtPred (S.image (val_iff_lem_8 p))).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = IsTensorLiouvilleLtPred ((S.image c.σ).image (val_iff_lem_8 p)) := by
  obtain ⟨N, hN⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (c.convexMeasureDef_662 p)).exists
  have hT : ∀ (ω : towerBound) n, (∀ l ∈ Finset.range N, val_iff_lem_8 p l ≠ n) → (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 ((matrix_linear_eq_of_zmod_lem_96 all hp.out.two_le hN).1 ((core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1.symm ω)) n
        (by simp only [IsZmodLePred12, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [core_arithmetic_eq_lem_22754] using hx.symm
  ext ω ω'
  rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, val_iff_lem_8 p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.matrix_linear_eq_lem_758 (p := p) (c.σ.symm l) ω
    have e₂ := c.matrix_linear_eq_lem_758 (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← ConvexMeasureNs524.combinatorics_graph_iff_lem_426, ← e₁, ← e₂, ConvexMeasureNs524.combinatorics_graph_iff_lem_426]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, h_step_hyp_28484⟩ := Finset.mem_image.1 hm
    rwa [← inj_disjoint_eq_lem h_step_hyp_28484]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← ConvexMeasureNs524.combinatorics_graph_iff_lem_426, c.matrix_linear_eq_lem_758 (p := p), c.matrix_linear_eq_lem_758 (p := p), ConvexMeasureNs524.combinatorics_graph_iff_lem_426]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (inj_disjoint_eq_lem hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem CombinatoricsGraphNs26.move (c : CombinatoricsGraphNs26 i u u') : (coreArithmeticDef_826 (IsZmodLePred12 p u i)).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = coreArithmeticDef_826
    (IsZmodLePred12 p u' i) ∧
    (IsTensorLiouvilleLtPred (IsZmodLePred12 p u i)).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = IsTensorLiouvilleLtPred (IsZmodLePred12 p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, IsZmodLePred12 p v i = ((Finset.range i).image v).image (val_iff_lem_8 p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.convex_measure_eq_lem_6970 (p := p) _, c.combinatorics_graph_eq_lem_1886 (p := p) _⟩

omit hp in
theorem disjoint_eq_lem_44 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (IsZmodLePred12 p u i)
    (IsZmodLePred12 p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', inj_disjoint_eq_lem he⟩

theorem lin_indep_zmod_eq_lem_10 (ι : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs1134 (sum_eq_lem_32 p ι d) := by
  exact ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd

theorem combinatorics_graph_eq_lem_5976 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : DependsOn (IsZmodEqZeroPred6 ι i φ)
    (IsZmodLePred12 p ι i : Set CombinatoricsGraphNs16) := by
  intro ω ω' hw
  funext d
  show sum_eq_lem_32 p ι d.1 ω = sum_eq_lem_32 p ι d.1 ω'
  refine ConvexMeasureNs524.matrix_linear_eq_of_supp_lem_12 fun l hl => ?_
  rw [ConvexMeasureNs524.combinatorics_graph_iff_lem_426]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem combinatorics_graph_le_lem_2908 (I : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem combinatorics_graph_eq_lem_2346 {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {I : Finset CombinatoricsGraphNs16}
    (hY : ConvexMeasureNs106.ArtinGaloisNs2186 Y I) : Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let h_step_hyp_41136 : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => if n ∈ I then ω' n else ω n
  have h₁ : coreArithmeticDef_826 I h_step_hyp_41136 ω' := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by simp [h_step_hyp_41136, hn]
  have h₃ : (Y ⊓ IsTensorLiouvilleLtPred I) ω h_step_hyp_41136 := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => by simp [h_step_hyp_41136, hn]⟩
  exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I).iseqv.trans (le_sup_left (b := coreArithmeticDef_826 I) h₃)
      (le_sup_right (a := Y ⊓ IsTensorLiouvilleLtPred I) h₁)

private theorem matrix_linear_eq_lem_2214 {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {I : Finset CombinatoricsGraphNs16} (hY : ConvexMeasureNs106.ArtinGaloisNs2186 Y I) :
    ConvexMeasureNs406.lift ((1 : NNReal) : ℝ) I (ConvexMeasureNs406.ArtinGaloisNs2422 Y I) = ConvexMeasureNs406.F Y := by
  funext t
  simp only [ConvexMeasureNs406.lift, ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.ArtinGaloisNs2422, ConvexMeasureNs406.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, combinatorics_graph_le_lem_2908]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, combinatorics_graph_eq_lem_2346 hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem combinatorics_graph_eq_lem_3982 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {I : Finset CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) :
    W.F (.ArtinGaloisNs2422 Y I) = W.F (.F Y) ⊞₂ convexMeasureDef_424 W I := by
  have hx := ConvexMeasureNs406.convex_measure_eq_lem_4354 h
  have hl := W.lift 1 I _ hx
  rw [matrix_linear_eq_lem_2214 h, one_smul] at hl
  have hk : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) (W.F (ConvexMeasureNs406.ArtinGaloisNs2422 Y I)) := fun a =>
    convex_measure_prop_lem_556 (ConvexMeasureNs826.convex_measure_mem_lem_376 (CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (W.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I)))]
  exact ((disjoint_eq_lem_36 I).convex_measure_eq_lem_4070 hk).symm

variable {W : primeZmodDef_40 p} (D : ConvexMeasureNs90 W)

theorem convex_measure_eq_lem_380 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : (D.B all).F 1 d = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p all d) := by
  rw [D.link all 1 d ConvexMeasureNs524.convex_measure_eq_lem_5646 hd, D.one _ (ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 hd)]

theorem combinatorics_graph_eq_lem_4566 (g : MatrixLinearNs2728 p) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : core_arithmetic_eq_lem_22754 g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [convex_measure_eq_lem_380 D hd, convex_measure_eq_lem_380 D hgd, convex_measure_eq_lem_5350 _ (ConvexMeasureNs524.matrix_linear_eq_lem_1866 d), submodule_zmod_mem_lem_4]

private theorem matrix_linear_prop_of_zmod_lem_16 {g : MatrixLinearNs2728 p} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 (R := ZMod p) g i) {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p i d) :
    IsSuppSubsetPred2 p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : ArtinGaloisStruct14 p, v ∈ M ↔ IsSuppSubsetPred2 p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v core_arithmetic_eq_lem_15176 => (hM _).2 (submodule_supp_zmod_le_lem hg ((hM v).1 core_arithmetic_eq_lem_15176))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem combinatorics_graph_eq_lem_3568 (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    core_arithmetic_eq_lem_22754 g • (D.B all).H 1 φ = (D.B all).H 1 (IsAbsZmodEqPred2 g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g))
  have hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g i := (hi i le_rfl).2
  have h_eq_hyp_890 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have h_step_hyp_24750 : ∀ v, IsAbsZmodEqPred2 g φ v = φ (g.1.symm v) := fun _ => rfl
  have h_le_hyp_15054 : ∀ l, i ≤ l → IsAbsZmodEqPred2 g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [h_step_hyp_24750, he]; exact h_eq_hyp_890 l hl
  have sumDef_264 : ∀ (ω : towerBound) (d : ArtinGaloisStruct14 p), sum_eq_lem_32 p all d ((core_arithmetic_eq_lem_22754 g).1.symm ω) = sum_eq_lem_32 p all (g.1 d) ω :=
    fun ω d => congrFun (submodule_zmod_mem_lem_4 g d) ω
  rw [D.prop_fld_2194 all φ i h_eq_hyp_890 hφ.1, D.prop_fld_2194 all (IsAbsZmodEqPred2 g φ) i h_le_hyp_15054 (hφ.IsAbsZmodEqPred2 g).1, convex_measure_eq_lem_3814,
    ConvexMeasureNs524.matrix_linear_eq_lem_4152 (g := core_arithmetic_eq_lem_22754 g) (matrix_linear_eq_of_zmod_lem_96 all hp.out.two_le hg), convex_measure_eq_lem_5350 _
        ⟨_, combinatorics_graph_eq_lem_5976 all φ⟩]
  congr 1
  refine convex_measure_eq_lem_5488 (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : IsSuppSubsetPred2 p i (g.1 d) ∧ IsAbsZmodEqPred2 g φ (g.1 d) = 0 :=
      ⟨submodule_supp_zmod_le_lem hg d.2.1, by rw [h_step_hyp_24750, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show sum_eq_lem_32 p _ d.1 _ = sum_eq_lem_32 p _ d.1 _
    rw [sumDef_264, sumDef_264]
    exact congrFun hw ⟨_, hd⟩
  · have hd : IsSuppSubsetPred2 p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨matrix_linear_prop_of_zmod_lem_16 hg d.2.1, by rw [← h_step_hyp_24750]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, IsZmodEqZeroPred6, sumDef_264, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure MatrixLinearNs2468 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  coreArithmeticDef_2316 : ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (IsZmodLePred12 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : CombinatoricsGraphNs26 i u u'), core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p) • y u = y u'

theorem MatrixLinearNs2468.combinatorics_graph_eq_lem_2520 {y : (ℕ ↪ ℕ) → W.M.F} (h : MatrixLinearNs2468 i y) (u : ℕ ↪ ℕ) :
    ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (IsZmodLePred12 p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.coreArithmeticDef_2316
  obtain ⟨c⟩ := CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨ConvexMeasureNs406.move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 x, hx.move hf ho, ?_⟩
  rw [← convex_measure_eq_lem_3964 _ ⟨_, hx⟩, hxy, h.carry]

theorem supp_eventually_lem_12 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, MatrixLinearNs2468 i fun u => (D.B all).F 1
    (zmodDef_72 u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : IsSuppSubsetPred2 p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ u : ℕ ↪ ℕ, zmodDef_72 u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨ConvexMeasureNs406.F (Setoid.ker (sum_eq_lem_32 p all d)), ConvexMeasureNs406.convex_measure_eq_lem_6660 fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact ConvexMeasureNs524.matrix_linear_eq_of_supp_lem_12 fun l hl =>
      ConvexMeasureNs524.combinatorics_graph_iff_lem_426.2 (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show zmodDef_72 all d = d from Finsupp.mapDomain_id, convex_measure_eq_lem_380 D hd]; rfl
  · rw [combinatorics_graph_eq_lem_4566 D _ (mvpoly_poly_ideal_exists_lem_42 u), c.combinatorics_graph_eq_lem_4036 hdi]

theorem combinatorics_graph_eventually_lem_16 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : ∀ᶠ i in atTop, MatrixLinearNs2468 i fun u =>
    (D.B all).H 1 (matrixLinearDef_1534 u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have h_eq_hyp_890 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have h_mem_hyp_1824 : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker (IsZmodEqZeroPred6 all i φ)) (IsZmodLePred12 p all i) :=
    fun ω ω' hw => combinatorics_graph_eq_lem_5976 all φ fun n hn => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 hw n hn
  have coreArithmeticDef_2274 : matrixLinearDef_1534 all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact matrix_linear_eq_zero_lem_808 all φ n
  refine ⟨⟨ConvexMeasureNs406.ArtinGaloisNs2422 (Setoid.ker (IsZmodEqZeroPred6 all i φ)) (IsZmodLePred12 p all i), ConvexMeasureNs406.convex_measure_eq_lem_4354 h_mem_hyp_1824, ?_⟩,
      fun u u' c => ?_⟩
  · rw [coreArithmeticDef_2274, D.prop_fld_2194 all φ i h_eq_hyp_890 hφ.1]
    exact combinatorics_graph_eq_lem_3982 h_mem_hyp_1824
  · rw [combinatorics_graph_eq_lem_3568 D _ (hφ.matrixLinearDef_1534 u), c.combinatorics_graph_eq_lem_5102 h_eq_hyp_890]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
