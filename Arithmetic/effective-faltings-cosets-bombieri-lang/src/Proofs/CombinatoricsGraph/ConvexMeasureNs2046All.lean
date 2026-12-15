module

public import Proofs.ConvexMeasure.MatrixLinearNs370TwoConvexMeasureNs90
public import Proofs.CoreArithmetic.ConvexMeasureNs2046CoreArithmeticEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open CoreArithmeticNs3666
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def core_arithmetic_eq_lem_22754 (g : MatrixLinearNs2728 p) : convexMeasureDef_312 := rho p all g
theorem submodule_zmod_mem_lem_4 (g : MatrixLinearNs2728 p) (d : ArtinGaloisStruct14 p) : convex_measure_eq_lem_1760 (core_arithmetic_eq_lem_22754 g) (sum_eq_lem_32 p all d) = sum_eq_lem_32 p all (g.1 d) :=
  zmod_le_lem_22 all hp.out.two_le g d

theorem submodule_supp_zmod_mem_lem {d : ArtinGaloisStruct14 p} (h : IsSuppSubsetPred2 p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem submodule_supp_zmod_le_lem {g : MatrixLinearNs2728 p} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 (R := ZMod p) g i) {d : ArtinGaloisStruct14 p} (h : IsSuppSubsetPred2 p i d) : IsSuppSubsetPred2 p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (submodule_supp_zmod_mem_lem h)

structure CombinatoricsGraphNs26 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (CombinatoricsGraphNs26 i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (prime_eventually_lem_8 (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def CombinatoricsGraphNs26.convexMeasureDef_662 (c : CombinatoricsGraphNs26 i u u') (p : ℕ) [Fact p.Prime] : MatrixLinearNs2728 p := IsMatrixLinearEventuallyPred18 c.σ c.fin
theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_1206 (c : CombinatoricsGraphNs26 i u u') (n : ℕ) : (c.convexMeasureDef_662 p).1 (e p n) = e p (c.σ n) := matrix_linear_eq_lem_7648 _ _ n
theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_4036 (c : CombinatoricsGraphNs26 i u u') {d : ArtinGaloisStruct14 p} (h : IsSuppSubsetPred2 p i d) : (c.convexMeasureDef_662 p).1 (zmodDef_72 u d) = zmodDef_72 u' d :=
  LinearMap.eqOn_span' (f := (c.convexMeasureDef_662 p).1.toLinearMap ∘ₗ zmodDef_72 u) (g := zmodDef_72 u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.combinatorics_graph_eq_lem_1206, c.eq m hm]) (submodule_supp_zmod_mem_lem h)
theorem combinatorics_graph_eq_zero_lem_584 {φ : PolynomialRingsNs232 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    matrixLinearDef_1534 u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← matrix_linear_eq_lem_4856, inj_eq_lem_268, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact core_arithmetic_eq_zero_lem_86 φ h'
theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_5102 (c : CombinatoricsGraphNs26 i u u') {φ : PolynomialRingsNs232 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    IsAbsZmodEqPred2 (c.convexMeasureDef_662 p) (matrixLinearDef_1534 u φ) = matrixLinearDef_1534 u' φ := core_arithmetic_eq_of_zmod_lem_216 fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : IsAbsZmodEqPred2 (c.convexMeasureDef_662 p) (matrixLinearDef_1534 u φ) (e p (c.σ n)) = matrixLinearDef_1534 u φ (e p n) := by simp [← c.combinatorics_graph_eq_lem_1206]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← matrix_linear_eq_lem_4856, ← matrix_linear_eq_lem_4856, inj_eq_lem_268, inj_eq_lem_268]
  · rw [combinatorics_graph_eq_zero_lem_584 h (by simpa using hn), combinatorics_graph_eq_zero_lem_584 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem inj_disjoint_eq_lem : Function.Injective (val_iff_lem_8 p) := fun _ _ e => congrArg Prod.snd e
theorem combinatorics_graph_iff_lem_206 (S : Finset ℕ) (ω ω' : towerBound) :
    coreArithmeticDef_826 (S.image (val_iff_lem_8 p)) ω ω' ↔ ∀ l ∈ S, artinGaloisDef_50 p l ω = artinGaloisDef_50 p l ω' := by
  rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (artinGaloisDef_50 p l) = coreArithmeticDef_826 {val_iff_lem_8 p l} := convex_measure_lt_lem_230 hp.out.two_le l
  rw [← Setoid.ker_def, this, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488]
  simp
theorem CombinatoricsGraphNs26.convex_measure_eq_lem_6970 (c : CombinatoricsGraphNs26 i u u') (S : Finset ℕ) :
    (coreArithmeticDef_826 (S.image (val_iff_lem_8 p))).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = coreArithmeticDef_826 ((S.image c.σ).image (val_iff_lem_8 p)) := by
  have coord : ∀ l ω, artinGaloisDef_50 p l ((core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1.symm ω) = artinGaloisDef_50 p (c.σ l) ω := fun l ω => by
    have := congrFun (submodule_zmod_mem_lem_4 (c.convexMeasureDef_662 p) (e p l)) ω
    rwa [c.combinatorics_graph_eq_lem_1206, e, e, matrix_linear_eq_lem_716, matrix_linear_eq_lem_716] at this
  ext ω ω'
  simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_206, Finset.forall_mem_image, coord]
theorem CombinatoricsGraphNs26.combinatorics_graph_eq_lem_1886 (c : CombinatoricsGraphNs26 i u u') (S : Finset ℕ) :
    (IsTensorLiouvilleLtPred (S.image (val_iff_lem_8 p))).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = IsTensorLiouvilleLtPred ((S.image c.σ).image (val_iff_lem_8 p)) := by
  obtain ⟨n, hn, hS⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (R := ZMod p) (c.convexMeasureDef_662 p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have core_arithmetic_eq_lem_22754 : Renaming (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 ((Finset.range n).image (val_iff_lem_8 p)) := matrix_linear_eq_of_zmod_lem_96 all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.combinatorics_graph_eq_lem_1206] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, IsTensorLiouvilleLtPred (S.image (val_iff_lem_8 p)) =
      coreArithmeticDef_826 ((Finset.range n \ S).image (val_iff_lem_8 p)) ⊓ IsTensorLiouvilleLtPred ((Finset.range n).image (val_iff_lem_8 p)) := fun S hS => by
    rw [← convex_measure_mem_lem_118, ← Finset.image_sdiff _ _ inj_disjoint_eq_lem, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), ConvexMeasureNs106.convex_measure_eq_lem_182, core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.2, c.convex_measure_eq_lem_6970,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem CombinatoricsGraphNs26.move (c : CombinatoricsGraphNs26 i u u') : (coreArithmeticDef_826 (IsZmodLePred12 p u i)).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = coreArithmeticDef_826 (IsZmodLePred12 p u' i) ∧
    (IsTensorLiouvilleLtPred (IsZmodLePred12 p u i)).move (core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p)).1 = IsTensorLiouvilleLtPred (IsZmodLePred12 p u' i) := by
  have IsAbsExistsPred156 : ∀ u : ℕ ↪ ℕ, IsZmodLePred12 p u i = ((Finset.range i).image u).image (val_iff_lem_8 p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [IsAbsExistsPred156, IsAbsExistsPred156, ← this]
  exact ⟨c.convex_measure_eq_lem_6970 _, c.combinatorics_graph_eq_lem_1886 _⟩
omit hp in
theorem disjoint_eq_lem_44 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (IsZmodLePred12 p u i) (IsZmodLePred12 p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', inj_disjoint_eq_lem e⟩

theorem lin_indep_zmod_eq_lem_10 (ι : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs1134 (sum_eq_lem_32 p ι d) :=
  (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _))
theorem combinatorics_graph_eq_lem_5976 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : DependsOn (IsZmodEqZeroPred6 ι i φ) (IsZmodLePred12 p ι i : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun d => matrix_linear_prop_of_supp_zmod_lem_2 ι d.2.1 h

theorem combinatorics_graph_eq_lem_3982 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {I : Finset CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) :
    W.F (.ArtinGaloisNs2422 Y I) = W.F (.F Y) ⊞₂ convexMeasureDef_424 W I := by
  have on := ConvexMeasureNs406.convex_measure_eq_lem_4354 h
  have lift : (ConvexMeasureNs406.ArtinGaloisNs2422 Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [ConvexMeasureNs406.lift, ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.ArtinGaloisNs2422, ConvexMeasureNs406.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e.1 n hn, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have sum_ne_zero_of_abs_lem : coreArithmeticDef_826 I a fun n => if n ∈ I then a n else b n := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I).trans' (le_sup_right (a := Y ⊓ IsTensorLiouvilleLtPred I) sum_ne_zero_of_abs_lem) (le_sup_left (b := coreArithmeticDef_826 I)
        ⟨Y.trans' (Y.symm' (h sum_ne_zero_of_abs_lem)) e, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have polynomial_rings_prop_lem_2038 := W.convex_measure_prop_of_disjoint_lem on (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := ∅)) (Finset.disjoint_empty_right I)
  rw [ConvexMeasureNs406.convex_measure_eq_lem_310, (W.convex_measure_eq_lem_4324 I).polynomial_rings_iff_lem_330] at polynomial_rings_prop_lem_2038
  rw [← lift, W.lift 1 I _ on, one_smul, convex_measure_eq_lem_5090 (W.F (.F _))]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 (W.convex_measure_eq_lem_4324 I) polynomial_rings_prop_lem_2038).symm

variable {W : primeZmodDef_40 p} (D : ConvexMeasureNs90 W)
theorem convex_measure_eq_lem_380 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : (D.B all).F 1 d = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p all d) :=
  (D.link all 1 d (ConvexMeasureNs1140.const 1) hd).trans (D.one _ (lin_indep_zmod_eq_lem_10 all hd))
theorem combinatorics_graph_eq_lem_4566 (g : MatrixLinearNs2728 p) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : core_arithmetic_eq_lem_22754 g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [convex_measure_eq_lem_380 D hd, convex_measure_eq_lem_380 D (by simpa using hd), convex_measure_eq_lem_5350 _ (lin_indep_zmod_eq_lem_10 all hd).1, submodule_zmod_mem_lem_4]
theorem combinatorics_graph_eq_lem_3568 (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    core_arithmetic_eq_lem_22754 g • (D.B all).H 1 φ = (D.B all).H 1 (IsAbsZmodEqPred2 g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (R := ZMod p) g).and (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.IsAbsZmodEqPred2 g).2))).exists
  have core_arithmetic_eq_lem_22754 : Renaming (core_arithmetic_eq_lem_22754 g).1 (IsZmodLePred12 p all n) := matrix_linear_eq_of_zmod_lem_96 all hp.out.two_le hg
  have neg : ConvexMeasureNs2046.core_arithmetic_eq_lem_22754 g • convexMeasureDef_424 W (IsZmodLePred12 p all n) = convexMeasureDef_424 W (IsZmodLePred12 p all n) :=
    (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨_, _⟩) (B' := .core_arithmetic_le_lem_6 _) core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.2).trans (one_smul _ _)
  have val : ∀ ω d, convex_measure_eq_lem_1760 (ConvexMeasureNs2046.core_arithmetic_eq_lem_22754 g) (IsZmodEqZeroPred6 all n φ) ω d = sum_eq_lem_32 p all (g.1 d) ω := fun ω d =>
    congrFun (submodule_zmod_mem_lem_4 g d) ω
  rw [D.prop_fld_2194 all φ n h₁ hφ.1, D.prop_fld_2194 all _ n h₂ (hφ.IsAbsZmodEqPred2 g).1, convex_measure_eq_lem_3814, neg, convex_measure_eq_lem_5350 _ ⟨_, combinatorics_graph_eq_lem_5976 all φ⟩]
  refine congrArg (· ⊞₂ _) (convex_measure_eq_lem_5488 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, submodule_supp_zmod_le_lem hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, submodule_supp_zmod_le_lem hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure MatrixLinearNs2468 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  coreArithmeticDef_2316 : ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (IsZmodLePred12 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : CombinatoricsGraphNs26 i u u'), core_arithmetic_eq_lem_22754 (c.convexMeasureDef_662 p) • y u = y u'
theorem MatrixLinearNs2468.combinatorics_graph_eq_lem_2520 {y : (ℕ ↪ ℕ) → W.M.F} (h : MatrixLinearNs2468 i y) (u : ℕ ↪ ℕ) :
    ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (IsZmodLePred12 p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.coreArithmeticDef_2316
  obtain ⟨c⟩ := CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← convex_measure_eq_lem_3964 _ ⟨_, on⟩, hx, h.carry]⟩

theorem supp_eventually_lem_12 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, MatrixLinearNs2468 i fun u => (D.B all).F 1 (zmodDef_72 u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, ConvexMeasureNs406.convex_measure_eq_lem_6660 (convex_measure_iff_lem_274.1 (matrix_linear_prop_of_supp_zmod_lem_2 all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show zmodDef_72 all d = d from Finsupp.mapDomain_id, convex_measure_eq_lem_380 D hd, IsMvpolyPolyIdealEqZeroPred12]
  · rw [combinatorics_graph_eq_lem_4566 D _ (convex_measure_ne_zero_lem_124 hd), c.combinatorics_graph_eq_lem_4036 hi]
theorem combinatorics_graph_eventually_lem_16 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : ∀ᶠ i in atTop, MatrixLinearNs2468 i fun u => (D.B all).H 1 (matrixLinearDef_1534 u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, ConvexMeasureNs406.convex_measure_eq_lem_4354 (convex_measure_iff_lem_274.1 (combinatorics_graph_eq_lem_5976 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : matrixLinearDef_1534 all φ = φ := core_arithmetic_eq_of_zmod_lem_216 fun n => (congrArg _ (matrix_linear_eq_lem_4856 all n).symm).trans (inj_eq_lem_268 all φ _)
    rw [this, D.prop_fld_2194 all φ i hi hφ.1, combinatorics_graph_eq_lem_3982 (convex_measure_iff_lem_274.1 (combinatorics_graph_eq_lem_5976 all φ)), IsMvpolyPolyIdealEqZeroPred12]
  · rw [combinatorics_graph_eq_lem_3568 D _ (hφ.matrixLinearDef_1534 u), c.combinatorics_graph_eq_lem_5102 hi]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
