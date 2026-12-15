module

public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs580

theorem matrix_linear_eq_lem_12202 (g : MatrixLinearNs806 p j) (i : ℕ) :
    convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g)⁻¹ (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) = artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i) := by
  rw [← map_inv, zmod_le_lem_22 convexMeasureDef_470 prime_zmod_le_lem_6, ← matrix_linear_eq_lem_716]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem matrix_linear_eq_lem_5208 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_426 g i)

theorem matrix_linear_iff_lem_718 {g : MatrixLinearNs806 p j} {i : ℕ} {y : W.M.F} (hy : ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) y) : (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 y :=
  hy.on (le_of_eq (matrix_linear_ne_zero_lem_40 g i).symm)

theorem inj_iff_lem_32 {q i : ℕ} {s : Finset ℕ} : val_iff_lem_8 q (convexMeasureDef_470 i) ∈ s.image (fun l => val_iff_lem_8 q (convexMeasureDef_470 l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => val_iff_lem_8 q (convexMeasureDef_470 l)) fun _ _ e => convexMeasureDef_470.injective (congrArg Prod.snd e)

theorem core_arithmetic_iff_lem_872 {q n i : ℕ} : val_iff_lem_8 q (convexMeasureDef_470 i) ∈ IsZmodLePred12 q convexMeasureDef_470 n ↔ i < n := inj_iff_lem_32.trans Finset.mem_range

theorem matrix_linear_prop_lem_1618 {g : MatrixLinearNs806 p j} {i n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) (hi : i < n) {y : W.M.F}
    (hy : (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 y) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) y := by
  have := (ConvexMeasureConeNs26.mono hy (Finset.singleton_subset_iff.2 (core_arithmetic_iff_lem_872.2 hi))).renaming (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg)
  rwa [convexMeasureDef_594, smul_inv_smul] at this

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem matrix_linear_prop_lem_2164 {g : MatrixLinearNs806 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : ConvexMeasureConeNs2 (fun ω α => artinGaloisDef_1418 (matrix_linear_exists_lem g (ι α)) ω) y) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  have dep : DependsOn (convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g)⁻¹ fun ω α => artinGaloisDef_1418 (matrix_linear_exists_lem g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 l) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (matrix_linear_eq_lem_12202 g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [artinGaloisDef_50, artinGaloisDef_50, e _ (Finset.mem_coe.2 (inj_iff_lem_32.2 (by simp)))]
  refine ((hy.smul _).convex_measure_prop_lem_1182 dep).IsTensorLiouvilleLtPred ?_
  rw [convexMeasureDef_594, Finset.disjoint_singleton_left, inj_iff_lem_32]
  simpa using hι

theorem matrix_linear_prop_lem_402 {g : MatrixLinearNs806 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) y) :
    (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y :=
  matrix_linear_prop_lem_2164 (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem matrix_linear_prop_lem_1592 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : ∀ l < i, matrix_linear_exists_lem g l = convexMeasureDef_40 l) {y : W.M.F}
    (hy : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i)) y) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  refine matrix_linear_prop_lem_2164 (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, artinGaloisDef_1418, matrix_linear_eq_lem_716] at this
  rw [matrix_linear_eq_lem_3212 convexMeasureDef_470 prime_zmod_le_lem_6 i] at this
  exact this

theorem matrix_linear_prop_of_disjoint_lem {g : MatrixLinearNs806 p j} {i n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) (hi : i < n) {I : Finset CombinatoricsGraphNs16}
    (hI : Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) I) {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W y := by
  have fix : (rho _ convexMeasureDef_470 g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg) hI.symm).symm
  rw [WittSubspaceNs122.MatrixLinearNs2764, convexMeasureDef_594, fix]
  exact hy.IsTensorLiouvilleLtPred (hI.mono_left (Finset.singleton_subset_iff.2 (core_arithmetic_iff_lem_872.2 hi)))

theorem convex_measure_eq_lem_5578 {B : WittSubspaceNs122} {x y u : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hu : B.MatrixLinearNs2764 W u) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u = tensorLiouvilleDef_126 y u := by
  have cone : ConvexMeasureConeNs22 (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (convex_measure_mem_lem_142 a b x).symm⟩⟩
  have := convex_measure_eq_lem_2246 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (closed_abs_eq_lem_8 B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem convex_measure_exists_lem_52 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 (matrix_linear_eq_lem_5946 g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem matrix_linear_eq_lem_2400 (g : MatrixLinearNs806 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, ConvexMeasureConeNs14 (x l) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (x l)) : core_arithmetic_prop_lem_1546 s x = x i ⊞₂ core_arithmetic_prop_lem_1546 (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := convex_measure_exists_lem_52 g s hx
  rw [← convex_measure_eq_lem_5106 h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem convex_measure_eq_lem_5068 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : core_arithmetic_prop_lem_1546 s x = core_arithmetic_prop_lem_1546 s y := by
  rw [core_arithmetic_prop_lem_1546, core_arithmetic_prop_lem_1546, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem disjoint_exists_lem_2 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {φ : PolynomialRingsNs232 p}
    (hφ : MatrixLinearNs2146 p φ) {n : ℕ} (hn : IsAbsZmodEqZeroPred p n φ) :
    ∃ I, Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) I ∧ ConvexMeasureConeNs26 I (IsMatrixLinearExistsPred62 D η l G φ) := by
  obtain ⟨m, hm⟩ := (MatrixLinearNs2146.matrix_linear_eventually_lem hφ).exists
  refine ⟨_, ?_, (convex_measure_eq_zero_lem_294 h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [core_arithmetic_iff_lem_872, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG

theorem convex_measure_le_lem_3974 : ConvexMeasureStruct116 (G.up (j + 1)) := (hG.zmod_lt_lem_36 h j.le_succ).1

theorem matrix_linear_prop_lem_2292 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    ConvexMeasureConeNs14 (G.up (j + 1) (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (G.up (j + 1) (artinGaloisDef_1418 a)) :=
  ⟨(convex_measure_le_lem_3974 h hG).coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 ha), (convex_measure_le_lem_3974 h hG).eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 ha)⟩

theorem matrix_linear_ne_zero_lem_28 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ConvexMeasureConeNs14 (convexMeasureDef_394 G (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (convexMeasureDef_394 G (artinGaloisDef_1418 a)) :=
  ⟨(hG.convex_measure_eq_lem_4822 h).coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 ha), (hG.convex_measure_eq_lem_4822 h).eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 ha)⟩

theorem matrix_linear_ne_zero_lem_406 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ConvexMeasureConeNs14 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 a)) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 a) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 a)) :=
  ⟨(hG.convex_measure_eq_lem_7404 h).coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 ha), (hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 ha)⟩

theorem zmod_eq_zero_lem_18 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : norm_integral_eq_of_measurable_lem (G.up (j + 1) (artinGaloisDef_1418 a)) ^ 2 = j * absDef_16 η :=
  hG.finrank_abs_zmod_eq_lem h ((submodule_zmod_eq_lem_20 ha).comp (inj_zmod_eq_lem_18 j.le_succ))

theorem matrix_linear_eventually_lem_6 (g : MatrixLinearNs806 p j) (i : ℕ) (s : Finset ℕ) : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W (convexMeasureDef_164 G g (s.erase i)) :=
  (convexMeasureDef_594 convexMeasureDef_470 g i).closed_abs_eq_lem_18.1.core_arithmetic_prop_lem_1546 fun k hk =>
    matrix_linear_prop_lem_402 (Finset.ne_of_mem_erase hk) (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g k)).2

theorem matrix_linear_eventually_lem_68 (g : MatrixLinearNs806 p j) (i : ℕ) : ∀ᶠ n in atTop,
    convexMeasureDef_100 G n = G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ convexMeasureDef_164 G g ((Finset.range n).erase i) := by
  filter_upwards [matrix_linear_eventually_lem_128 h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact matrix_linear_eq_lem_2400 g (Finset.mem_range.2 hi) fun k => matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g k)

theorem submodule_zmod_eventually_lem_6 (g : MatrixLinearNs806 p j) (i : ℕ) : ∀ᶠ n in atTop, zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) n =
    convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ convexMeasureDef_164 G g ((Finset.range n).erase i) := by
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i] with n hn hi
  rw [matrix_linear_exists_lem_874 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, submoduleZmodDef,
    matrix_linear_eq_lem_2400 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), convexMeasureDef_164]
  · exact congrArg _ (convex_measure_eq_lem_5068 fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [matrix_linear_ne_zero_lem_28 h hG (matrix_linear_ne_zero_lem_426 g k), matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g k)]

theorem submodule_zmod_eventually_lem_4 {g : MatrixLinearNs806 p j} {i : ℕ} {u : W.M.F} (hu : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W u) : ∀ᶠ n in atTop,
    tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) n) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ∧
    tensorLiouvilleDef_126 (convexMeasureDef_164 G g ((Finset.range n).erase i)) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u := by
  filter_upwards [matrix_linear_eventually_lem_68 h hG g i, submodule_zmod_eventually_lem_6 h hG g i] with n hV hz
  have hf := matrix_linear_ne_zero_lem_28 h hG (matrix_linear_ne_zero_lem_426 g i)
  have hG' := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  rw [hV, hz, convex_measure_eq_lem_5578 hf.1 (matrix_linear_iff_lem_718 hf.2) (matrix_linear_eventually_lem_6 h hG g i _) hu,
    convex_measure_eq_lem_5578 hG'.1 (matrix_linear_iff_lem_718 hG'.2) (matrix_linear_eventually_lem_6 h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem matrix_linear_eventually_lem_146 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (hle : Le x (IsMvpolyPolyIdealEqZeroPred12 W))
    (hip : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (x L) (G.up (j + 1) L) = j * absDef_16 η) : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (x (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, rfl⟩ := matrix_linear_eq_lem_1358 ha
  filter_upwards [matrix_linear_prop_lem_2054 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    matrix_linear_eventually_lem_78 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem matrix_linear_eventually_lem_40 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (convexMeasureDef_394 G (artinGaloisDef_1418 a)) = j * absDef_16 η :=
  matrix_linear_eventually_lem_146 h hG ha (hG.convex_measure_eq_lem_4822 h).eqv (hG.zmod_eq_lem_384 h) fun _ hL => (hG.convex_measure_prop_lem_636 h hL).1

theorem matrix_linear_eventually_lem_10 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 a)) = j * absDef_16 η :=
  matrix_linear_eventually_lem_146 h hG ha convex_measure_eq_zero_lem_496 convex_measure_eq_lem_2336 (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1

theorem matrix_linear_eventually_lem_122 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η :=
  (supp_eventually_lem_10 a).mono fun n hn => by rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_of_supp_lem_6 h hG bot_le ha hn]

theorem submodule_zmod_le_lem_4 (n : ℕ) : tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (convexMeasureDef_100 G n) = n * (j * absDef_16 η) := by
  rw [← matrix_linear_le_lem_1788 h hG, (finrank_submodule_log_eq_lem h hG bot_le bot_le).1]
  simp

theorem matrix_linear_le_lem_306 {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {n : ℕ} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p n) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (zmodZmodDef_114 G ComplexAnalyticNs18 n) = n * (j * absDef_16 η) := by
  rw [← matrix_linear_le_lem_1788 h hG, (finrank_submodule_log_eq_lem h hG bot_le hB).1]
  simp

theorem submodule_log_zmod_eq_lem {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n) :
    norm_integral_eq_of_measurable_lem (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * absDef_16 η) + Real.log p := by
  rw [← convex_measure_eq_zero_lem_266, (finrank_submodule_log_eq_lem h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem submodule_zmod_eq_lem_18 (d : ArtinGaloisStruct14 p) : ConvexMeasureNs1540 (convexMeasureDef_100 G) (zmodZmodDef_114 G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (submodule_zmod_eventually_lem d).exists
  matrix_linear_eq_lem_4468 h hG hn

end MatrixLinearNs580

end PlacedTensorLiouville.MatrixLinearNs370
