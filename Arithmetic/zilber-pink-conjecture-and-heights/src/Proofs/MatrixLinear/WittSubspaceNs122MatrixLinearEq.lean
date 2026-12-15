module

public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (closed_abs_eq_lem_18)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_6710 convex_measure_eq_lem_930)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26 (mono)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_2246 convex_measure_eq_lem_2336)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs580

theorem matrix_linear_eq_lem_12202 (g : MatrixLinearNs806 p j) (i : ℕ) :
    convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g)⁻¹ (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) = artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_930 (rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹ (artinGaloisDef_1418 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j))
  rw [inv_inv, zmod_le_lem_22 convexMeasureDef_470 prime_zmod_le_lem_6] at h
  exact h.trans (matrix_linear_eq_lem_716 convexMeasureDef_470 i)

theorem matrix_linear_eq_lem_5208 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) := MatrixLinearNs2036.matrix_linear_eq_lem_2208 g i

theorem matrix_linear_iff_lem_718 {g : MatrixLinearNs806 p j} {i : ℕ} {y : W.M.F} (hy : ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) y) :
    (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 y := by
  have h := hy.smul (rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹
  rw [matrix_linear_eq_lem_12202] at h
  exact h.convex_measure_prop_lem_1182 (I := {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)}) fun x y e => by
    simp only [artinGaloisDef_50]; rw [e _ (by simp)]

theorem inj_iff_lem_32 {q i : ℕ} {s : Finset ℕ} :
    val_iff_lem_8 q (convexMeasureDef_470 i) ∈ s.image (fun l => val_iff_lem_8 q (convexMeasureDef_470 l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← convexMeasureDef_470.injective (congrArg Prod.snd e : convexMeasureDef_470 l = convexMeasureDef_470 i)]

theorem core_arithmetic_iff_lem_872 {q n i : ℕ} : val_iff_lem_8 q (convexMeasureDef_470 i) ∈ IsZmodLePred12 q convexMeasureDef_470 n ↔ i < n := by
  rw [IsZmodLePred12, inj_iff_lem_32, Finset.mem_range]

theorem matrix_linear_prop_lem_1618 {g : MatrixLinearNs806 p j} {i n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) (hi : i < n) {y : W.M.F}
    (hy : (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 y) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) y := by
  have h := (ConvexMeasureConeNs26.mono hy (Finset.singleton_subset_iff.2 (core_arithmetic_iff_lem_872.2 hi))).renaming
    (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg)
  simpa only [convexMeasureDef_594, smul_inv_smul] using h

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I

variable [W.IsDense]

private theorem matrix_linear_eq_lem_8996 {q l : ℕ} (hq : 2 ≤ q) {ω ω' : towerBound} (h : artinGaloisDef_50 q l ω = artinGaloisDef_50 q l ω') :
    ω (val_iff_lem_8 q l) = ω' (val_iff_lem_8 q l) := by
  have hs : ConvexMeasureTypeclass.size (val_iff_lem_8 q l) = q := by simp [val_iff_lem_8, ConvexMeasureTypeclass.size]; omega
  have := congrArg ZMod.val h
  simp only [artinGaloisDef_50] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem matrix_linear_prop_lem_2164 {g : MatrixLinearNs806 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : ConvexMeasureConeNs2 (fun ω α => artinGaloisDef_1418 (matrix_linear_exists_lem g (ι α)) ω) y) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  classical
  refine ((hy.smul (rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹).convex_measure_prop_lem_1182
    (I := Finset.univ.image fun α => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 (ι α)))
    fun x x' e => funext fun α => ?_).IsTensorLiouvilleLtPred
    (Finset.disjoint_singleton_left.2 ?_)
  · show convex_measure_eq_lem_1760 _ (artinGaloisDef_1418 (matrix_linear_exists_lem g (ι α))) x = convex_measure_eq_lem_1760 _ (artinGaloisDef_1418 (matrix_linear_exists_lem g (ι α))) x'
    rw [matrix_linear_eq_lem_12202]; simp only [artinGaloisDef_50]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (convexMeasureDef_470.injective (congrArg Prod.snd e))

theorem matrix_linear_prop_lem_402 {g : MatrixLinearNs806 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) y) :
    (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y :=
  matrix_linear_prop_lem_2164 (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem matrix_linear_prop_lem_1592 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : ∀ l < i, matrix_linear_exists_lem g l = convexMeasureDef_40 l) {y : W.M.F}
    (hy : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i)) y) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  refine matrix_linear_prop_lem_2164 (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, matrix_linear_eq_lem_716 convexMeasureDef_470 l] at this
  exact matrix_linear_eq_lem_8996 prime_zmod_le_lem_6 this

theorem matrix_linear_prop_of_disjoint_lem {g : MatrixLinearNs806 p j} {i n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) (hi : i < n) {I : Finset CombinatoricsGraphNs16}
    (hI : Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) I) {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  have e : (rho (p ^ (j + 1)) convexMeasureDef_470 g)⁻¹ • y = y := hy _ _ (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg).core_arithmetic_eq_lem_90 hI.symm
  show ConvexMeasureNs352 W {val_iff_lem_8 _ _} ((rho _ convexMeasureDef_470 g)⁻¹ • y)
  rw [e]
  exact hy.IsTensorLiouvilleLtPred (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (core_arithmetic_iff_lem_872.2 hi)))

theorem convex_measure_eq_lem_5578 {B : WittSubspaceNs122} {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y)
    (hu : B.MatrixLinearNs2764 W u) : tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  have hK : ConvexMeasureConeNs22 (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (convex_measure_mem_lem_142 a b x).symm⟩⟩
  have := (convex_measure_eq_lem_2246 hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [convex_measure_eq_lem_1146]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (closed_abs_eq_lem_8 B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 x⟩ hy hu).2.1
  rwa [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at this

theorem convex_measure_exists_lem_52 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_hyp_13302, hx', -⟩ := convex_measure_mem_lem_294 (σ := s) (Z := fun α => artinGaloisDef_1418 (matrix_linear_exists_lem g α))
    (convex_measure_iff_lem_316.1 (matrix_linear_eq_lem_5946 g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, h_step_hyp_13302, fun l hl => hx' ⟨l, hl⟩⟩

theorem matrix_linear_eq_lem_2400 (g : MatrixLinearNs806 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (x l)) : core_arithmetic_prop_lem_1546 s x = x i ⊞₂ core_arithmetic_prop_lem_1546 (s.erase i) x := by
  classical
  obtain ⟨𝒦, h_step_hyp_13302, hK⟩ := convex_measure_exists_lem_52 g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact convex_measure_eq_lem_5106 h_step_hyp_13302 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem convex_measure_eq_lem_5068 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    core_arithmetic_prop_lem_1546 s x = core_arithmetic_prop_lem_1546 s y := MatrixLinearNs2036.convex_measure_eq_lem_5068 e

theorem disjoint_exists_lem_2 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
    {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) {n : ℕ} (hn : IsAbsZmodEqZeroPred p n φ) :
    ∃ I, Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) I ∧ ConvexMeasureConeNs26 I (IsMatrixLinearExistsPred62 D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := MatrixLinearNs2036.supp_iff_lem_28 (j := j) hφ
  refine ⟨t.image fun i => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (convex_measure_eq_zero_lem_294 h hG hφ).2 t fun m hm => not_not.1 fun coeff_ne_zero_of_val_lem => hm ((ht m).2 coeff_ne_zero_of_val_lem)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (inj_iff_lem_32.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)

include h hG

theorem convex_measure_le_lem_3974 : ConvexMeasureStruct116 (G.up (j + 1)) := (CoreArithmeticNs3170.zmod_lt_lem_36 h hG (Nat.le_succ j)).1

theorem matrix_linear_prop_lem_2292 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ConvexMeasureConeNs14 (G.up (j + 1) (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (G.up (j + 1) (artinGaloisDef_1418 a)) :=
  ⟨(convex_measure_le_lem_3974 h hG).coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 ha),
    fun g hg => ((convex_measure_le_lem_3974 h hG).eqv g _ (submodule_zmod_eq_lem_20 ha)).trans (by rw [hg])⟩

theorem matrix_linear_ne_zero_lem_28 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ConvexMeasureConeNs14 (convexMeasureDef_394 G (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (convexMeasureDef_394 G (artinGaloisDef_1418 a)) :=
  have d := MatrixLinearNs2036.supp_mem_of_zmod_lem h hG (submodule_zmod_eq_lem_20 ha); ⟨d.coreArithmeticDef_824, d.fix⟩

theorem matrix_linear_ne_zero_lem_406 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ConvexMeasureConeNs14 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 a)) :=
  MatrixLinearNs2036.zmod_eq_lem_932 h hG (submodule_zmod_eq_lem_20 ha)

theorem zmod_eq_zero_lem_18 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : norm_integral_eq_of_measurable_lem (G.up (j + 1) (artinGaloisDef_1418 a)) ^ 2 = j * absDef_16 η :=
  CoreArithmeticNs3170.finrank_abs_zmod_eq_lem h hG ((submodule_zmod_eq_lem_20 ha).comp (inj_zmod_eq_lem_18 (Nat.le_succ j)))

theorem matrix_linear_eventually_lem_6 (g : MatrixLinearNs806 p j) (i : ℕ) (s : Finset ℕ) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W (convexMeasureDef_164 G g (s.erase i)) :=
  (WittSubspaceNs122.closed_abs_eq_lem_18 _).1.core_arithmetic_prop_lem_1546 fun l hl =>
    matrix_linear_prop_lem_402 (Finset.ne_of_mem_erase hl) (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g l)).2

theorem matrix_linear_eventually_lem_68 (g : MatrixLinearNs806 p j) (i : ℕ) : ∀ᶠ n in atTop,
    convexMeasureDef_100 G n = G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ convexMeasureDef_164 G g ((Finset.range n).erase i) := by
  filter_upwards [matrix_linear_eventually_lem_128 h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, convexMeasureDef_164, convexMeasureDef_164, matrix_linear_eq_lem_2400 g (Finset.mem_range.2 hi) fun l => matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g l)]

theorem submodule_zmod_eventually_lem_6 (g : MatrixLinearNs806 p j) (i : ℕ) :
    ∀ᶠ n in atTop, zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) n =
      convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ convexMeasureDef_164 G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [matrix_linear_exists_lem_874 h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, submoduleZmodDef,
    matrix_linear_eq_lem_2400 g hi' fun l => by
      split_ifs
      exacts [matrix_linear_ne_zero_lem_28 h hG (matrix_linear_ne_zero_lem_426 g l), matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g l)], convexMeasureDef_164]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (convex_measure_eq_lem_5068 fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem submodule_zmod_eventually_lem_4 {g : MatrixLinearNs806 p j} {i : ℕ} {u : W.M.F} (hu : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W u) : ∀ᶠ n in atTop,
    tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) n) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ∧
    tensorLiouvilleDef_126 (convexMeasureDef_164 G g ((Finset.range n).erase i)) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u := by
  filter_upwards [matrix_linear_eventually_lem_68 h hG g i, submodule_zmod_eventually_lem_6 h hG g i] with n hV hz
  have hr := matrix_linear_eventually_lem_6 h hG g i (Finset.range n)
  have hG' := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have hf := matrix_linear_ne_zero_lem_28 h hG (matrix_linear_ne_zero_lem_426 g i)
  rw [hz, hV, convex_measure_eq_lem_5578 hG'.1 (matrix_linear_iff_lem_718 hG'.2) hr hu, convex_measure_eq_lem_5578 hf.1 (matrix_linear_iff_lem_718 hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem matrix_linear_eventually_lem_146 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (hle : Le x (IsMvpolyPolyIdealEqZeroPred12 W))
    (hip : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (x L) (G.up (j + 1) L) = j * absDef_16 η) :
    ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (x (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, rfl⟩ := matrix_linear_eq_lem_1358 ha
  have hU := matrix_linear_prop_lem_2054 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, matrix_linear_eventually_lem_78 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem matrix_linear_eventually_lem_40 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (convexMeasureDef_394 G (artinGaloisDef_1418 a)) = j * absDef_16 η :=
  matrix_linear_eventually_lem_146 h hG ha (CoreArithmeticNs3170.convex_measure_eq_lem_4822 h hG).eqv (CoreArithmeticNs3170.zmod_eq_lem_384 h hG) fun _ hL => (CoreArithmeticNs3170.convex_measure_prop_lem_636 h hG hL).1

theorem matrix_linear_eventually_lem_10 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 a)) = j * absDef_16 η :=
  matrix_linear_eventually_lem_146 h hG ha convex_measure_eq_zero_lem_496 convex_measure_eq_lem_2336 (CoreArithmeticNs3170.zmod_lt_lem_36 h hG (Nat.le_succ j)).2.2.2.2.1

theorem matrix_linear_eventually_lem_122 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← matrix_linear_le_lem_1788 h hG (d := n)]
  exact matrix_linear_eq_of_supp_lem_6 h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem submodule_zmod_le_lem_4 (n : ℕ) : tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (convexMeasureDef_100 G n) = n * (j * absDef_16 η) := by
  have := (finrank_submodule_log_eq_lem h hG (ComplexAnalyticNs18 := ⊥) (h_submodule_hyp_56 := ⊥) (d := n) bot_le bot_le).1
  rwa [matrix_linear_le_lem_1788 h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem matrix_linear_le_lem_306 {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {n : ℕ} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p n) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (zmodZmodDef_114 G ComplexAnalyticNs18 n) = n * (j * absDef_16 η) := by
  have := (finrank_submodule_log_eq_lem h hG (ComplexAnalyticNs18 := ⊥) (h_submodule_hyp_56 := ComplexAnalyticNs18) bot_le hB).1
  rwa [matrix_linear_le_lem_1788 h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem submodule_log_zmod_eq_lem {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n) :
    norm_integral_eq_of_measurable_lem (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * absDef_16 η) + Real.log p := by
  have e := (finrank_submodule_log_eq_lem h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, convex_measure_eq_zero_lem_266]

theorem submodule_zmod_eq_lem_18 (d : ArtinGaloisStruct14 p) : ConvexMeasureNs1540 (convexMeasureDef_100 G) (zmodZmodDef_114 G (Submodule.span (ZMod p) {d})) := by
  refine matrix_linear_eq_lem_4468 h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end MatrixLinearNs580

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
